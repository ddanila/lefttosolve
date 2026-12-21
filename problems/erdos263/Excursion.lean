import EntryBudget

/-! Restart the record bound after each step with an arrival. -/
namespace Excursion263
open Filter Finset Joint263 Density263 Budget263 Retained263 Frequency263 EntryBudget263
variable {b u v g U p : ℕ → ℕ} {K N m n : ℕ}

def raw (U : ℕ → ℕ) (B i : ℕ) := U (i+1) - U i - B

variable (o : Orbit b u v g U) (hb : ∀ i, 0 < b i)
include o hb

theorem drop (h : Group b p K N) {i : ℕ} (ni : N ≤ i) (mi : m ≤ i)
    (l : Low U m) (cap : rate b i < 4/3) (a : 0 < arrivals U p K i) :
    2 * U m * arrivals U p K i + 4*U (i+1) ≤ 4*U i := by
  have f := (arrivals U p K i).lt_two_pow_self.trans_le (power o hb h ni)
  have e : 3 * shared b i * U (i+1) ≤ 4*U i := by
    have r : 3 * (shared b i:ℝ) * U (i+1) ≤ 4 * U i := by
      rw [mul_assoc,NearDouble263.scaled o]
      linarith [mul_le_mul_of_nonneg_right cap.le (Nat.cast_nonneg (α := ℝ) (U i))]
    exact_mod_cast r
  apply le_trans _ e
  have t := Nat.mul_le_mul_right (U (i+1))
    (show 2*arrivals U p K i + 4 ≤ 3*shared b i by omega)
  nlinarith [Nat.mul_le_mul_right (arrivals U p K i) (l (i+1) (by omega))]

theorem restart (h : Group b p K N) (B : ℕ) :
    ∃ P, ∀ᶠ m in atTop, Low U m → ∀ n ≥ m,
      U m*total U p K m n + 4*U n ≤
        4*(U m + P + B + P * ∑ i ∈ Ico m n, raw U B i) := by
  obtain ⟨M,P,r⟩ := o.record B
  obtain ⟨a,ha⟩ := eventually_atTop.1 (o.limit.eventually
    (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num)))
  have piece (x : ℕ) (mx : M ≤ x) (y : ℕ) (xy : x ≤ y) :
      U y ≤ U x + P + B + P * ∑ i ∈ Ico x y, raw U B i := by
    apply (r x mx y xy).trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro i hi
    have xi := (mem_Ico.mp hi).1
    unfold Records263.credit raw
    simp only [max_eq_right xi,max_eq_right (show x ≤ i+1 by omega)]
    exact min_le_right _ _
  refine ⟨P,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,eventually_ge_atTop a,
    o.escU.eventually (eventually_ge_atTop (4*(P+B)))] with m mm nm am big l n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro mn
    let S := (Ico m n).filter (fun i => 0 < arrivals U p K i)
    by_cases w : S.Nonempty
    · let i := S.max' w
      obtain ⟨hi,pos⟩ := mem_filter.mp (S.max'_mem w)
      obtain ⟨mi,lt⟩ := mem_Ico.mp hi
      have tail : total U p K (i+1) n = 0 := by
        apply sum_eq_zero
        intro j hj
        obtain ⟨ij,jn⟩ := mem_Ico.mp hj
        by_contra! ne
        have ji : j ≤ i := le_max' S j (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨by omega,jn⟩,Nat.pos_of_ne_zero ne⟩)
        omega
      have d := drop o hb h (nm.trans mi) mi l (ha i (am.trans mi)) pos
      have prev := ih i lt mi
      have last := piece (i+1) (by omega) n lt
      have z : total U p K m n = total U p K m i + arrivals U p K i := by
        unfold total at tail ⊢
        rw [← sum_Ico_consecutive (f := arrivals U p K) (show m ≤ i+1 by omega) (show i+1 ≤ n from lt),
          tail,add_zero,sum_Ico_succ_top mi]
      rw [z,mul_add,← sum_Ico_consecutive (f := raw U B) (show m ≤ i+1 by omega) (show i+1 ≤ n from lt),
        sum_Ico_succ_top mi,mul_add P,mul_add P]
      have := Nat.le_mul_of_pos_right (U m) pos
      rw [mul_assoc] at d
      dsimp [i] at prev last ⊢
      omega
    have z : total U p K m n = 0 := by
      apply sum_eq_zero
      intro i hi
      exact Nat.eq_zero_of_not_pos fun pos => w ⟨i,mem_filter.mpr ⟨hi,pos⟩⟩
    rw [z,mul_zero]
    have := piece m mm n mn
    omega

theorem quadratic (kp : 0 < K) (h : Group b p K N)
    (bd : ∀ᶠ i in atTop, low U (i+1) ≤ low U i + K) (B : ℕ) :
    ∃ P, ∀ᶠ s in atTop, ∃ m n, Levels263.edge U s m ∧ Levels263.edge U (2*s) n ∧
      s^2 ≤ 32*C p K*P * ∑ i ∈ Ico m n, raw U B i := by
  obtain ⟨P,r⟩ := restart o hb h B
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and (bd.and r))
  refine ⟨P,?_⟩
  filter_upwards [doubling o hb kp (extend h (ha a le_rfl).1),
    eventually_ge_atTop (4*(P+B+K))] with s hs big
  obtain ⟨m,n,am,mn,x,y,l,lo,z⟩ := hs
  have e : excess U K m n = 0 := sum_eq_zero fun i hi =>
    if_neg (not_lt.mpr (ha i (am.trans (mem_Ico.mp hi).1)).2.1)
  rw [e,zero_add] at z
  have t := (ha m am).2.2 l n mn.le
  have bnd : U m * total U p K m n ≤ 4*(P * ∑ i ∈ Ico m n, raw U B i) := by
    have := x.1
    have := l n mn.le
    have cap : s+P+B ≤ U n := by
      by_contra! no
      have := (ha n (am.trans mn.le)).2.1
      have a1 : low U n ≤ U n := below U le_rfl
      obtain ⟨j,hj,hj'⟩ := attains U (n+1)
      have := y.2 j hj
      omega
    omega
  refine ⟨m,n,x,y,?_⟩
  rw [pow_two]
  apply (Nat.mul_le_mul (show s ≤ 2*U m by omega) z).trans
  calc
    _ = 8*C p K*(U m*total U p K m n) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (8*C p K) bnd).trans (by ring_nf; exact le_rfl)

#print axioms drop
#print axioms restart
#print axioms quadratic
end Excursion263
