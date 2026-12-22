import HistoryPrimes

/-! A moving set of earlier inputs supplies a CRT barrier even when some
primes disappear. Only the factors common to the entire interval are used. -/
namespace HistoryWindow263
open Filter Finset Topology Joint263 Aggregate263 HistoryPrimes263 ReducedSeries263

def scale (i : ℕ) := 2^2^i
def power (K : ℕ) := 2^(K+1)*K

theorem grow {i j : ℕ} (le : i ≤ j) : scale i ≤ scale j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) le)

theorem shift (i j : ℕ) : scale (i+j) = scale i ^ (2^j) := by
  unfold scale
  rw [pow_add 2 i j,pow_mul]

def band (b : ℕ → ℕ) (N : ℕ) :=
  ∀ i ≥ N, scale i < 2*b i ∧ b i ≤ 2*scale i

theorem existsBand {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) : ∃ N, band b N := by
  apply eventually_atTop.1
  filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    lim.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with i hi lo
  have bp : (0:ℝ) < b i := by exact_mod_cast hb i
  have w : (b i:ℝ) ≤ 2*A i := by linarith [(lt_div_iff₀ bp).mp lo]
  unfold scale
  unfold A at w hi
  exact ⟨by exact_mod_cast (div_lt_iff₀ bp).mp hi,by exact_mod_cast w⟩

/-- Use the first dyadic scale strictly above the cost threshold. -/
theorem locate {b : ℕ → ℕ} {N D B m K : ℕ} (ok : band b N)
    (start : scale N ≤ B) (big : 2*D ≤ B) (space : B^(2^K) < scale m) :
    ∃ r, r+K ≤ m ∧ ∀ i < K, D < b (r+i) ∧ b (r+i) ≤ B^(2^(K+1)) := by
  have bp : 2 ≤ B := (show 2 ≤ scale N by
    unfold scale; exact Nat.le_self_pow (by positivity) _).trans start
  have ex : ∃ j, B < scale j := ⟨m,(Nat.le_self_pow (by positivity) B).trans_lt space⟩
  let r := Nat.find ex
  have top : B < scale r := Nat.find_spec ex
  have late : N < r := lt_of_not_ge fun bad => top.not_ge ((grow bad).trans start)
  have prev := Nat.find_min ex (show r-1 < r by omega)
  have end' : r+K ≤ m := by
    by_contra! no
    have le : m ≤ r-1+K := by omega
    have a := grow le
    rw [shift] at a
    exact space.not_ge (a.trans (Nat.pow_le_pow_left (le_of_not_gt prev) _))
  refine ⟨r,end',?_⟩
  intro i hi
  obtain ⟨l,u⟩ := ok (r+i) (by omega)
  have a := top.trans_le (grow (show r ≤ r+i by omega))
  have p := grow (show r+i ≤ r-1+K by omega)
  rw [shift (r-1) K] at p
  have t := p.trans (Nat.pow_le_pow_left (le_of_not_gt prev) _)
  have z : 2 ≤ B^(2^K) := bp.trans (Nat.le_self_pow (by positivity) _)
  refine ⟨by omega,u.trans ?_⟩
  rw [pow_succ 2 K,pow_mul,sq]
  exact Nat.mul_le_mul z t

def excess (u : ℕ → ℕ) (m n K : ℕ) := ∑ j ∈ Ico m n, (u (j+1) - (u j+K))

/-- The least number of whole periods covering the excess of each jump. -/
def skips (u : ℕ → ℕ) (m n K R : ℕ) :=
  ∑ j ∈ Ico m n, (u (j+1) - (u j+K)) ⌈/⌉ R

theorem skips_le {u : ℕ → ℕ} {m n K R : ℕ} (rp : 0 < R) :
    skips u m n K R ≤ excess u m n K :=
  sum_le_sum fun _ _ => (ceilDiv_le_iff_le_mul rp).mpr (Nat.le_mul_of_pos_left _ rp)

/-- Shift the CRT barrier by just enough full periods at each step. -/
theorem tight {u v : ℕ → ℕ} {m n K : ℕ} (mn : m ≤ n) (kp : 0 < K) (p : ℕ → ℕ)
    (cop : ∀ i, (u i).Coprime (v i))
    (data : ∀ i < K, (p i).Prime ∧ p i ∣ common v m n)
    (sep : ∀ i < K, ∀ j < K, i ≠ j → p i ≠ p j)
    : u n < u m + (∏ i ∈ range K, p i)*(1+skips u m n K (∏ i ∈ range K, p i)) := by
  let a := fun i => p i - (u m+i) % p i
  have nz : ∀ i ∈ range K, p i ≠ 0 := fun i hi => (data i (mem_range.mp hi)).1.ne_zero
  have cp : Set.Pairwise (↑(range K) : Set ℕ) (fun i j => (p i).Coprime (p j)) := by
    intro i hi j hj ne
    exact (Nat.coprime_primes (data _ (mem_range.mp hi)).1 (data _ (mem_range.mp hj)).1).mpr
      (sep _ (mem_range.mp hi) _ (mem_range.mp hj) ne)
  let r := Nat.chineseRemainderOfFinset a p (range K) nz cp
  let t := u m+r.val
  have top : t < u m + ∏ i ∈ range K, p i :=
    Nat.add_lt_add_left (Nat.chineseRemainderOfFinset_lt_prod a p nz cp) _
  let P := ∏ i ∈ range K, p i
  let T (j : ℕ) := t + P*skips u m j K P
  have pp : 0 < P := prod_pos fun i hi => (data _ (mem_range.mp hi)).1.pos
  have avoid (j : ℕ) (mj : m ≤ j) (jn : j ≤ n) (i : ℕ) (hi : i < K) : u j ≠ T j+i := by
    have z := (show u m+i ≡ (u m+i)%p i [MOD p i] by simp [Nat.ModEq]).add
      (r.property i (mem_range.mpr hi))
    unfold a at z
    rw [Nat.add_sub_of_le (Nat.mod_lt _ (data i hi).1.pos).le] at z
    intro eq
    have d : p i ∣ u j := by
      rw [eq,show T j+i = (u m+i+r.val) + P*skips u m j K P by unfold T t; omega]
      apply dvd_add _ (dvd_mul_of_dvd_left (show p i ∣ P from dvd_prod_of_mem p (mem_range.mpr hi)) _)
      exact Nat.modEq_zero_iff_dvd.mp (z.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have e := Nat.dvd_gcd d ((data i hi).2.trans (commonDvd mj jn))
    rw [(cop j).gcd_eq_one] at e
    exact (data i hi).1.not_dvd_one e
  have trapped (j : ℕ) (mj : m ≤ j) (jn : j ≤ n) : u j < T j := by
    induction j,mj using Nat.le_induction with
    | base =>
      have ne := avoid m le_rfl mn 0 kp
      have : u m ≤ T m := (Nat.le_add_right (u m) r.val).trans (Nat.le_add_right _ _)
      omega
    | succ j hj ih =>
      have prev := ih (by omega)
      have update : T (j+1) = T j + P*((u (j+1)-(u j+K)) ⌈/⌉ P) := by
        unfold T skips
        rw [sum_Ico_succ_top hj,mul_add,← add_assoc]
      have step : u (j+1)-(u j+K) ≤ P*((u (j+1)-(u j+K)) ⌈/⌉ P) :=
        (ceilDiv_le_iff_le_mul pp).mp le_rfl
      by_contra! no
      exact avoid (j+1) (by omega) jn (u (j+1)-T (j+1)) (by omega) (by omega)
  apply (trapped n mn le_rfl).trans_le
  unfold T
  rw [mul_add,mul_one,← add_assoc]
  exact Nat.add_le_add_right top.le _

theorem barrier {u v : ℕ → ℕ} {m n K : ℕ} (mn : m ≤ n) (kp : 0 < K) (p : ℕ → ℕ)
    (cop : ∀ i, (u i).Coprime (v i))
    (data : ∀ i < K, (p i).Prime ∧ p i ∣ common v m n)
    (sep : ∀ i < K, ∀ j < K, i ≠ j → p i ≠ p j)
    : u n < u m + (∏ i ∈ range K, p i)*(1+excess u m n K) := by
  have pp : 0 < ∏ i ∈ range K, p i := prod_pos fun i hi => (data _ (mem_range.mp hi)).1.pos
  exact (tight mn kp p cop data sep).trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (skips_le pp) _)) _)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem tradeoff (hb : ∀ i, 0 < b i) {N m n K B : ℕ} (ok : band b N)
    (mn : m ≤ n) (kp : 0 < K) (start : scale N ≤ B) (big : 2*charge v g m n ≤ B)
    (space : B^(2^K) < scale m) :
    u n < u m + B^power K*(1+excess u m n K) := by
  obtain ⟨r,lt,bd⟩ := locate ok start big space
  obtain ⟨p,hp,sep⟩ := supply h mn hb K r _ lt bd
  have gain := barrier mn kp p (fun i => (h.data i).1)
    (fun i hi => ⟨(hp i hi).1,(hp i hi).2.2⟩) sep
  have sz : (∏ i ∈ range K, p i) ≤ ∏ _i ∈ range K, B^(2^(K+1)) :=
    prod_le_prod' fun i hi => (hp i (mem_range.mp hi)).2.1
  rw [prod_const,card_range,← pow_mul] at sz
  exact gain.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) _)

theorem budget (hb : ∀ i, 0 < b i) {N m n K B : ℕ} (ok : band b N)
    (mn : m ≤ n) (kp : 0 < K) (start : scale N ≤ B) (big : 2*charge v g m n ≤ B)
    (space : B^(2^K) < scale m) (slow : ∀ j ≥ m, j < n → u (j+1) ≤ u j + K) :
    u n < u m + B^power K := by
  have z : excess u m n K = 0 := sum_eq_zero fun j hj =>
    Nat.sub_eq_zero_of_le (slow j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
  simpa only [z,add_zero,mul_one] using tradeoff h hb ok mn kp start big space

#print axioms tradeoff
#print axioms grow
#print axioms shift
#print axioms existsBand
#print axioms locate
#print axioms barrier
#print axioms budget
end HistoryWindow263
