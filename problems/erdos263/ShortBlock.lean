import OddCrossing

/-! A K-step crossing needs only K-1 active primes. Prescribe the
remaining residue so the endpoints of a full jump share a divisor. -/
namespace ShortBlock263
open Filter Topology Finset Budget263 Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

def Guard (P R K J : ℕ) : Prop :=
  ∀ t : ℕ, P ∣ t+R → ∀ x y : ℕ, x ≤ t → t+K ≤ y → y ≤ x+J → ¬ x.Coprime y

omit h in
theorem basic {P K : ℕ} (big : 1 < P) (dv : P ∣ K) : Guard P 0 K K := by
  intro t d x y l r le cop
  rw [add_zero] at d
  have left : P ∣ x := by rwa [show x = t by omega]
  have right : P ∣ y := by rw [show y = t+K by omega]; exact dvd_add d dv
  have bad : P ∣ 1 := cop ▸ Nat.dvd_gcd left right
  exact big.ne (Nat.eq_one_of_dvd_one bad).symm

omit h in
theorem six : Guard 30 20 5 6 := by
  intro t d x y l r le cop
  by_cases a : x=t
  · by_cases b : y=t+5
    · have bad : 5 ∣ 1 := cop ▸ Nat.dvd_gcd (by omega : 5 ∣ x) (by omega : 5 ∣ y)
      omega
    · have bad : 2 ∣ 1 := cop ▸ Nat.dvd_gcd (by omega : 2 ∣ x) (by omega : 2 ∣ y)
      omega
  · have bad : 3 ∣ 1 := cop ▸ Nat.dvd_gcd (by omega : 3 ∣ x) (by omega : 3 ∣ y)
    omega

theorem guardedHit (p : ℕ → ℕ) {m n K J R : ℕ} (mn : m ≤ n) (kp : 0 < K)
    (pos : ∀ i < K, 1 < p i) (guarded : Guard (p 0) R K J)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (gain : u m + (∏ i ∈ range K, p i) ≤ u n)
    (slow : ∀ j ≥ m, j < n → u (j+1) ≤ u j + J) :
    ∃ j ∈ Icc m n, ∃ i < K, 0 < i ∧ p i ∣ u j := by
  by_contra! no
  let shift (i : ℕ) := if i=0 then R else i
  let a := fun i => p i - (u m + shift i) % p i
  have nz : ∀ i ∈ range K, p i ≠ 0 :=
    fun i hi => (Nat.zero_lt_of_lt (pos i (mem_range.mp hi))).ne'
  have cp : Set.Pairwise (↑(range K) : Set ℕ) (fun i j => (p i).Coprime (p j)) :=
    fun i hi j hj => pair i (mem_range.mp hi) j (mem_range.mp hj)
  let r := Nat.chineseRemainderOfFinset a p (range K) nz cp
  have bound : r.val < ∏ i ∈ range K, p i :=
    Nat.chineseRemainderOfFinset_lt_prod a p nz cp
  let t := u m + r.val
  have div (i : ℕ) (hi : i < K) : p i ∣ t+shift i := by
    have eq := (r.property i (mem_range.mpr hi)).add
      (show u m+shift i ≡ (u m+shift i)%p i [MOD p i] by simp [Nat.ModEq])
    change r.val + _ ≡ p i - _ + _ [MOD p i] at eq
    rw [Nat.sub_add_cancel (Nat.mod_lt _ (Nat.zero_lt_of_lt (pos i hi))).le,
      show r.val + (u m+shift i) = t+shift i by unfold t; omega] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have trapped : ∀ j ≥ m, j ≤ n → u j ≤ t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => unfold t; omega
    | succ j hj ih =>
      intro up
      have step := slow j hj (by omega)
      have prev := ih (by omega)
      by_contra! cross
      have l : u (j+1) < t+K := by
        by_contra! passed
        exact guarded t (by simpa [shift] using div 0 kp) (u j) (u (j+1)) prev passed
          step (OddCrossing263.adjacent h j)
      have e := div (u (j+1)-t) (by omega)
      rw [show shift (u (j+1)-t) = u (j+1)-t from if_neg (by omega),
        Nat.add_sub_of_le cross.le] at e
      exact no (j+1) (mem_Icc.mpr ⟨by omega,up⟩) _ (by omega) (by omega) e
  have := trapped n mn le_rfl
  unfold t at this
  omega

theorem hit (p : ℕ → ℕ) {m n K : ℕ} (mn : m ≤ n) (kp : 0 < K)
    (pos : ∀ i < K, 1 < p i) (dv : p 0 ∣ K)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (gain : u m + (∏ i ∈ range K, p i) ≤ u n)
    (slow : ∀ j ≥ m, j < n → u (j+1) ≤ u j + K) :
    ∃ j ∈ Icc m n, ∃ i < K, 0 < i ∧ p i ∣ u j :=
  guardedHit h p mn kp pos (basic (pos 0 kp) dv) pair gain slow

theorem guardedDeadline (hb : ∀ i, 0 < b i) (p : ℕ → ℕ) {m K D J R : ℕ} (kp : 0 < K)
    (low : ∀ j ≥ m, D ≤ u j) (rates : ∀ i ≥ m, rate b i < 2)
    (pos : 1 < p 0) (pr : ∀ i < K, 0 < i → (p i).Prime) (guarded : Guard (p 0) R K J)
    (init : ∀ i < K, 0 < i → p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (slow : ∀ j ≥ m, u (j+1) ≤ u j + J) :
    ∃ i < K, 0 < i ∧ p i^2*D < 2*(u m + ∏ s ∈ range K, p s) := by
  classical
  let S := u m + ∏ s ∈ range K, p s
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop S))
    exact ⟨max m n,le_max_left _ _,hn _ (le_max_right _ _)⟩
  obtain ⟨mn,gain⟩ := Nat.find_spec reached
  obtain ⟨j,hj,i,hi,ip,d⟩ := guardedHit h p mn kp
    (fun s t => by
      by_cases z : s = 0
      · rwa [z]
      exact (pr s t (by omega)).one_lt) guarded
    pair gain (fun s t _ => slow s t)
  have no : ¬ p i ∣ v j := fun e => (pr i hi ip).not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd d e)
  obtain ⟨l,hl,_,e⟩ := Persistence263.interval h hb (pr i hi ip) (mem_Icc.mp hj).1
    (show p i^1 ∣ v m by simpa using init i hi ip) (by simpa)
  obtain ⟨ml,lj⟩ := mem_Ico.mp hl
  have below : u l < S := lt_of_not_ge fun ge =>
    Nat.find_min reached (lj.trans_le (mem_Icc.mp hj).2) ⟨ml,ge⟩
  have a : (g l:ℝ)*u (l+1) < 2*(S:ℝ) := by
    rw [h.ru]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rates l ml).le (by positivity))
      (mul_lt_mul_of_pos_left (by exact_mod_cast below) (by norm_num))
  exact ⟨i,hi,ip,lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_dvd (h.move l).1 e) (low (l+1) (by omega)))
    (by exact_mod_cast a : g l*u (l+1) < 2*S)⟩

theorem floorDeadline (hb : ∀ i, 0 < b i) (p : ℕ → ℕ) {m K D : ℕ} (kp : 0 < K)
    (low : ∀ j ≥ m, D ≤ u j) (rates : ∀ i ≥ m, rate b i < 2)
    (pr : ∀ i < K, (p i).Prime) (dv : p 0 ∣ K)
    (init : ∀ i < K, 0 < i → p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (slow : ∀ j ≥ m, u (j+1) ≤ u j + K) :
    ∃ i < K, 0 < i ∧ p i^2*D < 2*(u m + ∏ s ∈ range K, p s) :=
  guardedDeadline h hb p kp low rates (pr 0 kp).one_lt (fun i l _ => pr i l)
    (basic (pr 0 kp).one_lt dv) init pair slow

theorem deadline (hb : ∀ i, 0 < b i) (p : ℕ → ℕ) {m K : ℕ} (kp : 0 < K)
    (low : Low u m) (rates : ∀ i ≥ m, rate b i < 2)
    (pr : ∀ i < K, (p i).Prime) (dv : p 0 ∣ K)
    (init : ∀ i < K, 0 < i → p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (slow : ∀ j ≥ m, u (j+1) ≤ u j + K) :
    ∃ i < K, 0 < i ∧ p i^2*u m < 2*(u m + ∏ s ∈ range K, p s) :=
  floorDeadline h hb p kp low rates pr dv init pair slow

theorem pairBound (hb : ∀ i, 0 < b i) (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) :
    ∀ᶠ m in atTop, ∀ D : ℕ, (∀ j ≥ m, D ≤ u j) →
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 3 → q ≠ 3 → p < q →
      p ∣ v m → q ∣ v m → p^2*D < 2*(u m+3*p*q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cap.and
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro D low p q hp hq pn qn lt pd qd
  let f (i : ℕ) := if i=0 then 3 else if i=1 then p else q
  have pr : ∀ i < 3, (f i).Prime := by
    intro i hi
    interval_cases i
    · exact Nat.prime_three
    · exact hp
    · exact hq
  have pair : ∀ i < 3, ∀ j < 3, i ≠ j → (f i).Coprime (f j) := by
    intro i hi j hj ne
    apply (Nat.coprime_primes (pr i hi) (pr j hj)).mpr
    unfold f
    split_ifs <;> omega
  have init : ∀ i < 3, 0 < i → f i ∣ v m := by
    intro i hi ip
    interval_cases i
    · exact pd
    · exact qd
  obtain ⟨i,hi,ip,w⟩ := floorDeadline h hb f (K := 3) (by decide) low
    (fun j hj => (hN j (hm.trans hj)).2) pr (dvd_refl 3) init pair
    (fun j hj => (hN j (hm.trans hj)).1)
  have l : p ≤ f i := by unfold f; split_ifs <;> omega
  have t := (Nat.mul_le_mul_right D (Nat.pow_le_pow_left l 2)).trans_lt w
  simpa [prod_range_succ,f] using t

theorem three (hb : ∀ i, 0 < b i) (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) :
    ∀ᶠ m in atTop, Low u m → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 3 → q ≠ 3 → p < q →
      p ∣ v m → q ∣ v m → p*u m < 12*q := by
  filter_upwards [pairBound h hb cap] with m calcPair
  intro low p q hp hq pn qn lt pd qd
  have a := calcPair (u m) low p q hp hq pn qn lt pd qd
  have b : 4*u m ≤ p^2*u m :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le 2)
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  rw [← mul_assoc,← sq]
  nlinarith

#print axioms basic
#print axioms six
#print axioms guardedHit
#print axioms guardedDeadline
#print axioms floorDeadline
#print axioms pairBound
#print axioms three
#print axioms hit
#print axioms deadline
end ShortBlock263
