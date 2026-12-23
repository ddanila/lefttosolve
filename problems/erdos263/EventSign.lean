import GenusReduction

/-! Signed rigidity and exclusion of bounded geometric determinant tails. -/
namespace EventSign263
open Filter Topology EventRank263

def shift (r : ℤ) (x : ℕ → ℤ) (i : ℕ) := x (i+3)-r*x i

theorem signed {x : ℕ → ℤ} (r : ℤ) {L : ℕ}
    (nz : ∀ i ≤ L+1, M x (i+1) ≠ 0)
    (const : ∀ i ≤ L, d x (i+1) = r*d x i) :
    ∀ i ≤ L+2, M x 1*shift r x i =
      (shift r x 0*x 3 - shift r x 1*x 2)*x (i+1)+(x 1*shift r x 1 - x 2*shift r x 0)*x (i+2) := by
  let a := shift r x 0*x 3 - shift r x 1*x 2
  let b := x 1*shift r x 1 - x 2*shift r x 0
  let c := M x 1
  let R (i : ℕ) := c*shift r x i = a*x (i+1)+b*x (i+2)
  have both (i : ℕ) (hi : i ≤ L+1) : R i ∧ R (i+1) := by
    induction i with
    | zero => constructor <;> unfold R a b c M <;> ring
    | succ i ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      refine ⟨v,?_⟩
      apply mul_left_cancel₀ (nz i (by omega))
      have w := const i (by omega)
      unfold R shift at u v
      unfold d at w
      unfold M shift
      linear_combination c*w - (x (i+2)*x (i+4)-x (i+3)^2)*u -
        (x (i+2)*x (i+3)-x (i+1)*x (i+4))*v
  rintro (_|i) l
  · exact (both 0 (by omega)).1
  exact (both i (by omega)).2

lemma cycle {x : ℕ → ℝ} (pos : ∀ i, 0 < x i)
    (esc : Tendsto x atTop atTop)
    (ratio : Tendsto (fun i => x (i+1)/x i) atTop (𝓝 1))
    (a b c : ℝ) (nz : c ≠ 0)
    (rec : ∀ i, c*(x (i+3)+x i) = a*x (i+1)+b*x (i+2)) :
    ∀ i, x (i+2)-x i = x 2-x 0 := by
  have two := (ratio.comp (tendsto_add_atTop_nat 1)).mul ratio
  have three := (ratio.comp (tendsto_add_atTop_nat 2)).mul two
  have eq : c*(1*(1*1)+1) = a*1+b*(1*1) := by
    apply tendsto_nhds_unique ((three.add_const 1).const_mul c)
    refine ((ratio.const_mul a).add (two.const_mul b)).congr' ?_
    filter_upwards with i
    simp only [Function.comp_apply]
    have := (pos i).ne'
    have := (pos (i+1)).ne'
    have := (pos (i+2)).ne'
    field_simp
    linear_combination -rec i
  have ab : a = 2*c-b := by linarith
  let D := c*x 2+(c-b)*x 1-c*x 0
  have fixed (i : ℕ) : c*x (i+2)+(c-b)*x (i+1)-c*x i = D := by
    induction i with
    | zero => rfl
    | succ i ih => linear_combination rec i + ih + x (i+1)*ab
  have q : c*(1*1)+(c-b)*1-c = 0 := by
    apply tendsto_nhds_unique (((two.const_mul c).add
      (ratio.const_mul (c-b))).sub_const c)
    refine (tendsto_const_nhds.div_atTop esc (a := D)).congr' ?_
    filter_upwards with i
    simp only [Function.comp_apply]
    rw [← fixed i]
    have := (pos i).ne'
    have := (pos (i+1)).ne'
    field_simp
  intro i
  apply mul_left_cancel₀ nz
  unfold D at fixed
  linear_combination fixed i - (x (i+1)-x 1)*q

theorem classify (f : ℕ → ℤ) (K : ℕ)
    (bd : ∀ᶠ i in atTop, (f i).natAbs ≤ K)
    (geo : ∀ᶠ i in atTop, f i*f (i+2) = f (i+1)^2) :
    (∀ᶠ i in atTop, f (i+1) = f i) ∨ (∀ᶠ i in atTop, f (i+1) = -f i) := by
  classical
  have ex : ∃ k : ℕ, ∀ᶠ i in atTop, (f i).natAbs ≤ k := ⟨K,bd⟩
  let k := Nat.find ex
  obtain ⟨n,h⟩ := eventually_atTop.1 ((Nat.find_spec ex).and geo)
  by_cases z : k = 0
  · left
    filter_upwards [eventually_ge_atTop n] with i hi
    have a : (f i).natAbs ≤ k := (h i hi).1
    have b : (f (i+1)).natAbs ≤ k := (h _ (by omega : n ≤ i+1)).1
    omega
  obtain ⟨i,hi⟩ : ∃ i, (f (i+1)).natAbs = k ∧ n ≤ i := by
    by_contra! no
    apply Nat.find_min ex (show k-1 < k by omega)
    filter_upwards [eventually_ge_atTop (n+1)] with j hj
    have a : (f j).natAbs ≤ k := (h j (by omega)).1
    have ne : (f j).natAbs ≠ k := fun e => by
      have := no (j-1) (by rwa [Nat.sub_add_cancel (by omega)])
      omega
    change (f j).natAbs ≤ k-1
    omega
  have a : (f i).natAbs ≤ k := (h i hi.2).1
  have b : (f (i+2)).natAbs ≤ k := (h _ (by omega : n ≤ i+2)).1
  have e := congrArg Int.natAbs (h i hi.2).2
  rw [Int.natAbs_mul,Int.natAbs_pow,hi.1] at e
  have eq : (f i).natAbs = k := by
    by_contra ne
    have lt := Nat.mul_lt_mul_of_pos_right (show (f i).natAbs < k by omega) (show 0 < k by omega)
    rw [sq] at e
    exact (ne_of_lt ((Nat.mul_le_mul_left _ b).trans_lt lt)) e
  have start : f (i+1) = f i ∨ f (i+1) = -f i := by omega
  have go (r : ℤ) (unit : r ≠ 0) (first : f (i+1) = r*f i) :
      ∀ᶠ j in atTop, f (j+1) = r*f j := by
    filter_upwards [eventually_ge_atTop i] with j hj
    suffices f j ≠ 0 ∧ f (j+1) = r*f j from this.2
    induction j, hj using Nat.le_induction with
    | base => exact ⟨by omega,first⟩
    | succ j hj ih =>
      refine ⟨by rw [ih.2]; exact mul_ne_zero unit ih.1,?_⟩
      apply mul_left_cancel₀ ih.1
      rw [(h j (by omega)).2,ih.2]
      ring
  rcases start with s|s
  · left; simpa using go 1 one_ne_zero (by simpa using s)
  · right; simpa using go (-1) (by decide) (by simpa using s)

theorem alternate {x : ℕ → ℤ} (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ i, M x (i+1) ≠ 0)
    (alt : ∀ i, d x (i+1) = -d x i) :
    ∀ i, x (i+3)-x (i+2) = x (i+1)-x i := by
  let a := shift (-1) x 0*x 3 - shift (-1) x 1*x 2
  let b := x 1*shift (-1) x 1 - x 2*shift (-1) x 0
  have r (i : ℕ) : (M x 1:ℝ)*((x (i+3):ℝ)+x i) = (a:ℝ)*x (i+1)+(b:ℝ)*x (i+2) := by
    unfold a b
    have e := signed (-1) (L := i) (fun j _ => nz j)
      (fun j _ => by simpa using alt j) i (by omega)
    simp only [shift,neg_one_mul,sub_neg_eq_add] at e
    unfold shift
    simp only [neg_one_mul,sub_neg_eq_add]
    exact_mod_cast e
  have diff (i : ℕ) : x (i+2)-x i = x 2-x 0 := by
    exact_mod_cast cycle (x := fun j => (x j:ℝ)) (fun j => by exact_mod_cast pos j)
      esc ratio _ _ _ (by exact_mod_cast nz 0) r i
  intro i
  linear_combination diff (i+1) - diff i

theorem defects {x : ℕ → ℤ} (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ᶠ i in atTop, M x i ≠ 0)
    (jump : ∀ t : ℤ, ∃ᶠ i in atTop, t < x (i+1)-x i)
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*x (n+i) = A*i^2+B*i+C)
    (K : ℕ) (bd : ∀ᶠ i in atTop, (d x i).natAbs ≤ K) :
    ∃ᶠ i in atTop, d x i*d x (i+2) ≠ d x (i+1)^2 := by
  intro no
  simp only [not_not] at no
  rcases classify _ K bd no with same|alt
  · exact GenusReduction263.changes pos esc ratio nz ban (by simpa using same)
  obtain ⟨n,ok⟩ := eventually_atTop.1 (nz.and alt)
  let y (i : ℕ) := x (n+i)
  have st : Tendsto (fun i : ℕ => n+i) atTop atTop := by
    simpa only [add_comm n] using tendsto_add_atTop_nat n
  have per := alternate (x := y) (fun i => pos _) (esc.comp st)
    (by simpa only [y,Function.comp_def,add_assoc] using ratio.comp st)
    (fun i => by simpa only [M,y,add_assoc] using (ok (n+(i+1)) (by omega)).1)
    (fun i => by simpa only [d,y,add_assoc] using (ok (n+i) (by omega)).2)
  let t := max (y 1-y 0) (y 2-y 1)
  have bound (i : ℕ) : y (i+1)-y i ≤ t := by
    induction i using Nat.twoStepInduction with
    | zero => exact le_max_left _ _
    | one => exact le_max_right _ _
    | more i ih _ => exact (per i).le.trans ih
  apply jump t
  filter_upwards [eventually_ge_atTop n] with j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact not_lt.mpr (bound i)

#print axioms signed
#print axioms cycle
#print axioms classify
#print axioms alternate
#print axioms defects
end EventSign263
