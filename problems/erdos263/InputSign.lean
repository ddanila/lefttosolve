import Plateau

/-! Recover the local defect sign from four consecutive denominators. -/
namespace InputSign263
open Seed263 Radical263 ReducedSeries263 DefectLimit263 CurveInput263 Curvature263

def form (a b c : ℝ) := 2*b*c-5*b*b+4*a*b-a*a
noncomputable def test (b : ℕ → ℕ) (i : ℕ) :=
  form (quotient b i) (quotient b (i+1)) (quotient b (i+2))

lemma lipschitz {a b c u v w t : ℝ}
    (x : 0 ≤ a ∧ a ≤ 2 ∧ a ≤ u ∧ u ≤ 2 ∧ u-a ≤ t)
    (y : 0 ≤ b ∧ b ≤ 2 ∧ b ≤ v ∧ v ≤ 2 ∧ v-b ≤ t)
    (z : 0 ≤ c ∧ c ≤ 2 ∧ c ≤ w ∧ w ≤ 2 ∧ w-c ≤ t) :
    |form u v w-form a b c| ≤ 48*t := by
  obtain ⟨_,_,_,_,_⟩ := x
  obtain ⟨_,_,_,_,_⟩ := y
  obtain ⟨_,_,_,_,_⟩ := z
  have P (i j k l : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : k ≤ 2) (hl : l ≤ 2)
      (ik : i ≤ k) (jl : j ≤ l) (d : k-i ≤ t) (e : l-j ≤ t) :
      0 ≤ k*l-i*j ∧ k*l-i*j ≤ 4*t := by
    constructor
    · exact sub_nonneg.mpr (mul_le_mul ik jl hj (hi.trans ik))
    · nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ik),
        mul_le_mul_of_nonneg_right (ik.trans hk) (sub_nonneg.mpr jl)]
  have p := P b c v w (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)
  have q := P b b v v (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)
  have r := P a b u v (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)
  have s := P a a u u (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)
  unfold form
  rw [abs_le]
  constructor <;> linarith

variable {b X : ℕ → ℕ} {n i : ℕ} (p : path b X n)
include p

theorem estimate (l : n ≤ i) (a : 2 ≤ i) {j : ℕ} (ij : i ≤ j) :
    0 ≤ rise X j ∧ rise X j ≤ 2 ∧ rise X j ≤ quotient b j ∧ quotient b j ≤ 2 ∧
    quotient b j-rise X j ≤ 4/A i := by
  have h := data p (i := j) (by omega) (by omega)
  have k := data p (i := j+1) (by omega) (by omega)
  have x := h.xp
  have y := k.xp
  have z := (data p (i := j+2) (by omega) (by omega)).xp
  have q := h.edge
  have t := h.band
  have w := k.band
  rw [square] at w
  have g := h.big
  have B : 8 ≤ (b j:ℝ) := by linarith
  have C : 0 < (b (j+1):ℝ) := by nlinarith
  have r : rise X j ≤ 9/8 := (div_le_div_iff₀ x (by norm_num)).mpr (by linarith [h.slow.2])
  have e : quotient b j-rise X j =
      ((b j:ℝ)*X (j+1)-X (j+2))/((b (j+1):ℝ)*X j) := by
    unfold quotient rise
    field_simp
    linarith
  have non : 0 ≤ quotient b j-rise X j := by
    rw [e]
    exact div_nonneg (by nlinarith [k.slow.2]) (by positivity)
  have bound : quotient b j-rise X j ≤ 4/A j := by
    rw [e,div_le_div_iff₀ (by positivity) (ap _)]
    have u : (b j:ℝ)*A j ≤ 2*b (j+1) := by nlinarith
    have d : (X (j+1):ℝ) ≤ 2*X j := by linarith [h.slow.2]
    linarith [mul_le_mul u d y.le (by positivity),mul_pos z (ap j)]
  have sm : 4/A j ≤ 1/2 := (div_le_div_iff₀ (ap _) (by norm_num)).mpr (by linarith)
  refine ⟨div_nonneg y.le x.le,by linarith,by linarith,by linarith,bound.trans ?_⟩
  apply div_le_div_of_nonneg_left (by norm_num) (ap i)
  unfold A
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ij)

theorem scale (l : n ≤ i) (a : 6 ≤ i) :
    192*((X i:ℝ)^2*(X (i+1):ℝ)^2) < A i := by
  have cap : X i ≤ 2^i := by
    clear * - p l
    induction i,l using Nat.le_induction with
    | base => exact (p 0).2.1
    | succ i ni ih =>
      have t := ((p i).2.2.2 i ni (by omega)).2.2
      rw [pow_succ]
      omega
  have t := ((p i).2.2.2 i l (by omega)).2.2
  have ex : 10+4*i < 2^i := by
    clear * - a
    induction i,a using Nat.le_induction with
    | base => decide
    | succ i a ih => rw [pow_succ]; omega
  have e := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) ex
  rw [pow_add,mul_comm 4 i,pow_mul] at e
  have u := Nat.pow_le_pow_left (show X (i+1) ≤ 2*X i by omega) 2
  have v := Nat.pow_le_pow_left cap 4
  unfold A
  exact_mod_cast (show 192*(X i^2*X (i+1)^2) < (2:ℕ)^2^i by
    nlinarith [Nat.mul_le_mul_left (X i^2) u])

theorem errorBound (l : n ≤ i) (a : 6 ≤ i) :
    |(X i:ℝ)^2*(X (i+1):ℝ)^2*test b i-(F X i:ℝ)| < 1 := by
  have h := lipschitz (estimate p l (by omega) le_rfl) (estimate p l (by omega) (Nat.le_succ i))
    (estimate p l (by omega) (show i ≤ i+2 by omega))
  have eq : form (rise X i) (rise X (i+1)) (rise X (i+2)) = charge X i := by
    unfold form charge delta
    ring
  rw [eq] at h
  let M := (X i:ℝ)^2*(X (i+1):ℝ)^2
  have q := (p (i+1)).1.2 i l (by omega)
  have x := q.1
  have y := q.2.1
  have mp : 0 < M := by unfold M; positivity
  have e : (F X i:ℝ) = M*charge X i := identity X i x y q.2.2.2.1
  change |M*test b i-(F X i:ℝ)| < 1
  rw [e,← mul_sub,abs_mul,abs_of_pos mp]
  refine (mul_le_mul_of_nonneg_left h mp.le).trans_lt ?_
  have v : 192*M < A i := scale p l a
  have := ap i
  field_simp
  linarith

theorem recover (l : n ≤ i) (a : 6 ≤ i) :
    (0 < test b i ↔ 0 < F X i) ∧ (test b i < 0 ↔ F X i < 0) := by
  let M := (X i:ℝ)^2*(X (i+1):ℝ)^2
  have q := (p (i+1)).1.2 i l (by omega)
  have x := q.1
  have y := q.2.1
  have mp : 0 < M := by unfold M; positivity
  have u : |M*test b i-(F X i:ℝ)| < 1 := errorBound p l a
  rw [abs_lt] at u
  have ne : test b i < 0 ↔ M*test b i < 0 := by
    suffices M*test b i < M*0 ↔ test b i < 0 by simpa using this.symm
    exact mul_lt_mul_iff_right₀ mp
  rw [← mul_pos_iff_of_pos_left mp,ne]
  rcases lt_or_gt_of_ne (nonzero p l (by omega)) with f|f
  · have g : (F X i:ℝ) ≤ -1 := by exact_mod_cast (show F X i ≤ -1 by omega)
    simp [f,not_lt.mpr f.le,show M*test b i < 0 by linarith,show ¬ 0 < M*test b i by linarith]
  · have g : 1 ≤ (F X i:ℝ) := by exact_mod_cast (show 1 ≤ F X i by omega)
    simp [f,not_lt.mpr f.le,show 0 < M*test b i by linarith,show ¬ M*test b i < 0 by linarith]

open Filter Topology
omit p in
theorem necessary (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (t : Tendsto (fun i => A i / c i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ) / c i)) :
    (∃ᶠ i in atTop, 0 < test c i) ∧
    ((∃ᶠ i in atTop, test c i < 0) ∨
      ∀ᶠ i in atTop, 0 < test c i ∧ 1 < normB c (i+1) ∧ normB c (i+1) < normB c i) := by
  obtain ⟨Y,m,h,f,w⟩ := CurveInput263.necessary c hc t rat
  have bnd := (eventually_ge_atTop m).and (eventually_ge_atTop 6)
  refine ⟨(f.and_eventually bnd).mono fun j a => (recover h a.2.1 a.2.2).1.mpr a.1,?_⟩
  rcases w with r|⟨d,a,_⟩
  · exact Or.inl ((r.and_eventually bnd).mono fun j z => (recover h z.2.1 z.2.2).2.mpr z.1)
  · right
    filter_upwards [d,a,bnd] with j v z q
    exact ⟨(recover h q.1 q.2).1.mpr z.1,v⟩

#print axioms lipschitz
#print axioms estimate
#print axioms scale
#print axioms errorBound
#print axioms recover
#print axioms necessary
end InputSign263
