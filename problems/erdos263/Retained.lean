import RadicalLookahead

/-! A retained gain is the increase of the minimum of the entire remaining
tail. An overshoot that is later undone is charged only at its retained size. -/
namespace Retained263
open Filter Finset Joint263 RecordSeries263 Density263 Budget263

noncomputable def low (U : ℕ → ℕ) (i : ℕ) :=
  sInf {y | ∃ j ≥ i, U j = y}

lemma attains (U : ℕ → ℕ) (i : ℕ) : ∃ j ≥ i, U j = low U i :=
  Nat.sInf_mem (show {y | ∃ j ≥ i, U j = y}.Nonempty from ⟨_,i,le_rfl,rfl⟩)

lemma below (U : ℕ → ℕ) {i j : ℕ} (ij : i ≤ j) : low U i ≤ U j :=
  Nat.sInf_le (show U j ∈ {y | ∃ j ≥ i, U j = y} from ⟨j,ij,rfl⟩)

lemma mono (U : ℕ → ℕ) : Monotone (low U) := by
  intro i j ij
  obtain ⟨l,jl,e⟩ := attains U j
  rw [← e]
  exact below U (ij.trans jl)

lemma atLow {U : ℕ → ℕ} {n : ℕ} (l : Low U n) : low U n = U n := by
  obtain ⟨j,nj,e⟩ := attains U n
  exact le_antisymm (below U le_rfl) (e ▸ l _ nj)

noncomputable def kept (U : ℕ → ℕ) (K i : ℕ) :=
  if low U i + K < low U (i+1) then low U (i+1) - low U i else 0

def hit (b U p : ℕ → ℕ) (K i : ℕ) :=
  if ∃ j ∈ range K, p j ∣ shared b i ∧ p j ∣ U i ∧ ¬ p j ∣ U (i+1) then 1 else 0

structure Group (b p : ℕ → ℕ) (K N : ℕ) : Prop where
  prime : ∀ i < K, (p i).Prime
  large : ∀ i < K, K < p i
  sep : ∀ i < K, ∀ j < K, i ≠ j → p i ≠ p j
  old : ∀ i < K, p i ∣ lcmB b N

variable {b u v g U p : ℕ → ℕ} {K N : ℕ}

lemma block (h : Group b p K N) (s : ℕ) :
    ∃ t ≥ s, t < s + ∏ i ∈ range K, p i ∧ ∀ j < K, p j ∣ t+j := by
  let a := fun i => p i - (s+i) % p i
  have nz : ∀ i ∈ range K, p i ≠ 0 := fun i hi => (h.prime i (mem_range.mp hi)).ne_zero
  have cp : Set.Pairwise (↑(range K) : Set ℕ) (fun i j => (p i).Coprime (p j)) := by
    intro i hi j hj ne
    exact (Nat.coprime_primes (h.prime _ (mem_range.mp hi)) (h.prime _ (mem_range.mp hj))).mpr
      (h.sep _ (mem_range.mp hi) _ (mem_range.mp hj) ne)
  let r := Nat.chineseRemainderOfFinset a p (range K) nz cp
  refine ⟨s+r.val,Nat.le_add_right _ _,Nat.add_lt_add_left
    (Nat.chineseRemainderOfFinset_lt_prod a p nz cp) _,?_⟩
  intro j hj
  rw [Nat.add_right_comm]
  have z := (show s+j ≡ (s+j)%p j [MOD p j] by simp [Nat.ModEq]).add
    (r.property j (mem_range.mpr hj))
  unfold a at z
  rw [Nat.add_sub_of_le (Nat.mod_lt _ (h.prime j hj).pos).le] at z
  exact Nat.modEq_zero_iff_dvd.mp (z.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

variable (o : Orbit b u v g U)
include o

lemma relation (i : ℕ) :
    ∃ q, 0 < q ∧ U i*v i = q*lcmB b i*u i ∧
      shared b i * U (i+1) + q*lcmB b i = b i * U i := by
  obtain ⟨q,qp,scale⟩ := o.scale
  have rel (j : ℕ) : U j * v j = q*lcmB b j*u j := by
    exact_mod_cast (show (U j:ℝ)*v j = q*(lcmB b j:ℝ)*u j by
      rw [scale,(o.data j).2.2]; ring)
  have link : shared b i * U (i+1) + q*lcmB b i = b i * U i := by
    apply Nat.eq_of_mul_eq_mul_right (o.data i).2.1
    rw [add_mul,mul_assoc (b i),rel,mul_left_comm (b i),(o.move i).2.1,
      mul_add,add_comm]
    have eq := NearDouble263.scaled o i
    have e : shared b i * U (i+1)*u i = g i*u (i+1)*U i := by
      exact_mod_cast (show (shared b i:ℝ)*U (i+1)*u i = (g i:ℝ)*u (i+1)*U i by
        rw [eq,o.ru]; ring)
    rw [add_left_cancel_iff]
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_mul_pos_right (show 0 < u i*U i from o.flow.hp i))
    linear_combination (norm := ring) v i * e + g i * u (i+1) * rel i
  exact ⟨q,qp,rel i,link⟩

lemma carry {i d : ℕ} (old : d ∣ lcmB b i) (dv : d ∣ U i) :
    d ∣ shared b i * U (i+1) := by
  obtain ⟨q,_,_,link⟩ := relation o i
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right old q)).mp
    (by rw [link]; exact dvd_mul_of_dvd_right dv _)

lemma lost (h : Group b p K N) {i j l : ℕ} (ni : N ≤ i) (ij : i ≤ j)
    (lk : l < K) (start : p l ∣ U i) (gone : ¬ p l ∣ U j) :
    ∃ a ∈ Ico i j, p l ∣ shared b a ∧ p l ∣ U a ∧ ¬ p l ∣ U (a+1) := by
  induction j,ij using Nat.le_induction with
  | base => exact (gone start).elim
  | succ j ij ih =>
    by_cases hold : p l ∣ U j
    · have old : p l ∣ lcmB b j := (h.old l lk).trans (Finset.lcm_dvd fun x hx =>
        dvd_lcm (f := b) (mem_range.mpr ((mem_range.mp hx).trans_le (ni.trans ij))))
      exact ⟨j,mem_Ico.mpr ⟨ij,by omega⟩,
        ((h.prime _ lk).dvd_mul.mp (carry o old hold)).resolve_right gone,hold,gone⟩
    obtain ⟨a,ha,r⟩ := ih hold
    exact ⟨a,mem_Ico.mpr (by have := mem_Ico.mp ha; omega),r⟩

theorem cross (kp : 0 < K) (h : Group b p K N) {a n : ℕ} (na : N ≤ a) (an : a ≤ n)
    (last : Low U n) (gain : U a + ((∏ i ∈ range K, p i)+K) < U n) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ n ∧ low U i = U i ∧ low U (i+1) = U j ∧
      U i ≤ U a + ((∏ l ∈ range K, p l)+K) ∧ U i < U j ∧
      (U i+K < U j ∨ U j ≤ U i+K ∧ ∃ l < K, ∃ t ∈ Ico i j,
        p l ∣ shared b t ∧ p l ∣ U t ∧ ¬ p l ∣ U (t+1)) := by
  obtain ⟨s,sa,sz,bar⟩ := block h (U a)
  let S := (Icc a n).filter fun t => U t < s+K
  have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,an⟩,by omega⟩⟩
  let i := S.max' ne
  have e := mem_filter.mp (S.max'_mem ne)
  change i ∈ Icc a n ∧ U i < s+K at e
  obtain ⟨ai,le⟩ := mem_Icc.mp e.1
  have ie : i < n := by
    have tt := e.2
    by_contra! no
    have : i = n := by omega
    rw [this] at tt; omega
  have future (r : ℕ) (ir : i < r) : s+K ≤ U r := by
    by_cases rn : r ≤ n
    · by_contra! no
      have := S.le_max' r (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,rn⟩,no⟩)
      omega
    exact le_trans (by omega) (last _ (by omega))
  obtain ⟨j,ij,t⟩ := attains U (i+1)
  have select : ∃ j, i < j ∧ j ≤ n ∧ U j = low U (i+1) := by
    by_cases jn : j ≤ n
    · exact ⟨j,ij,jn,t⟩
    exact ⟨n,ie,le_rfl,le_antisymm ((last j (by omega)).trans_eq t) (below U ie)⟩
  obtain ⟨j,ij,jn,d⟩ := select
  have hi := e.2
  have hj := future j ij
  refine ⟨i,j,ai,ij,jn,atLow ?_,d.symm,by omega,by omega,?_⟩
  · intro r ir
    rcases ir.eq_or_lt with rfl | lt
    · exact le_rfl
    exact hi.le.trans (future _ lt)
  by_cases big : U i+K < U j
  · exact Or.inl big
  have lk : U i-s < K := by omega
  have start := bar (U i-s) lk
  rw [Nat.add_sub_of_le (by omega)] at start
  have gone : ¬ p (U i-s) ∣ U j := by
    intro bad
    have := Nat.le_of_dvd (show 0 < U j-U i by omega) (Nat.dvd_sub bad start)
    have := h.large _ lk
    omega
  exact Or.inr ⟨le_of_not_gt big,_,lk,lost o h (na.trans ai) ij.le lk start gone⟩

def width (p : ℕ → ℕ) (K : ℕ) := (∏ i ∈ range K, p i)+K

noncomputable def fee (b U p : ℕ → ℕ) (K i : ℕ) :=
  kept U K i + (width p K + K)*hit b U p K i

/-- Each reuse is counted at most once, even if it involves many selected primes. -/
theorem account (kp : 0 < K) (h : Group b p K N) {a n : ℕ} (na : N ≤ a)
    (an : a ≤ n) (last : Low U n) :
    U n ≤ U a + width p K + (width p K + 1) * ∑ i ∈ Ico a n, fee b U p K i := by
  suffices ∀ d : ℕ, ∀ x ≥ N, x ≤ n → n ≤ x+d →
      U n ≤ U x + width p K + (width p K + 1) * ∑ i ∈ Ico x n, fee b U p K i from
    this n a na an (by omega)
  intro d
  induction d with
  | zero =>
    intro x _ le r
    rw [show x = n by omega]
    omega
  | succ d ih =>
    intro x nx xn dist
    by_cases sm : U n ≤ U x+width p K
    · exact sm.trans (Nat.le_add_right _ _)
    obtain ⟨i,j,xi,ij,jn,li,lj,bd,lt,c⟩ := cross o kp h nx xn last (lt_of_not_ge sm)
    change U i ≤ U x + width p K at bd
    have pay : U j ≤ U x + (width p K+1)*∑ t ∈ Ico x j, fee b U p K t := by
      have one (t : ℕ) (xt : x ≤ t) (tj : t < j) : fee b U p K t ≤
          ∑ l ∈ Ico x j, fee b U p K l :=
        single_le_sum (f := fee b U p K) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨xt,tj⟩)
      rcases c with big | ⟨cap,l,lk,t,ht,dv⟩
      · have val := one i xi ij
        conv_lhs at val => unfold fee kept
        rw [li,lj,if_pos big] at val
        have aux : 1 ≤ ∑ t ∈ Ico x j, fee b U p K t := by omega
        have z := Nat.mul_le_mul_left (width p K) aux
        rw [add_mul,one_mul]
        omega
      obtain ⟨it,tj⟩ := mem_Ico.mp ht
      have val := one t (xi.trans it) tj
      conv_lhs at val => unfold fee hit
      rw [if_pos (show ∃ r ∈ range K, p r ∣ shared b t ∧ p r ∣ U t ∧ ¬ p r ∣ U (t+1) from ⟨l,mem_range.mpr lk,dv⟩),mul_one] at val
      rw [add_mul,one_mul]
      omega
    rw [← sum_Ico_consecutive (f := fee b U p K) (show x ≤ j by omega) jn,mul_add]
    have := ih j (by omega) jn (by omega)
    omega

#print axioms carry
#print axioms lost
#print axioms cross
#print axioms account
end Retained263
