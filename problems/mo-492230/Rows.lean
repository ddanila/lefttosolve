import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MO492230

open Finset

private noncomputable def ray (a : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ))

private theorem norm_ray (a : ℝ) : ‖ray a‖ = 1 := by
  simp [ray, Complex.norm_exp, Complex.mul_re]

private theorem norm_ray_sub_le (a b : ℝ) : ‖ray a - ray b‖ ≤ |a - b| := by
  have he : ray a - ray b = ray b * (ray (a - b) - 1) := by
    rw [mul_sub, mul_one]
    have hm : ray b * ray (a - b) = ray a := by
      unfold ray
      rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
      rw [show b + (a - b) = a by ring]
    rw [hm]
  rw [he, norm_mul, norm_ray, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem sq_sqrt_diff_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  by_cases h : x ≤ y
  · have hs := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)]
  · have hs := Real.sqrt_le_sqrt (le_of_not_ge h)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hs)]

noncomputable def polarRow {I : Type*} [Fintype I] (p a : I → ℝ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => (Real.sqrt (p i) : ℂ) * ray (a i))

theorem norm_polarRow {I : Type*} [Fintype I] (p a : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : ‖polarRow p a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hterm (i : I) : ‖polarRow p a i‖ ^ 2 = p i := by
    change ‖(Real.sqrt (p i) : ℂ) * ray (a i)‖ ^ 2 = p i
    rw [norm_mul, norm_ray, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp i)]
  simp_rw [hterm]
  rw [hs, Real.sqrt_one]

/-- Changing the masses by at most η and the angles by at most ε perturbs
a normalized row by at most √(card I · η) + ε. -/
theorem norm_polarRow_sub_le {I : Type*} [Fintype I] (p q a b : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {η ε : ℝ} (hε : 0 ≤ ε) (hm : ∀ i, |p i - q i| ≤ η)
    (ha : ∀ i, |a i - b i| ≤ ε) :
    ‖polarRow p a - polarRow q b‖ ≤ Real.sqrt (Fintype.card I * η) + ε := by
  have h₁ : ‖polarRow p a - polarRow q a‖ ≤ Real.sqrt (Fintype.card I * η) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : I, η := by
        apply sum_le_sum
        intro i _
        change ‖(Real.sqrt (p i) : ℂ) * ray (a i) - (Real.sqrt (q i) : ℂ) * ray (a i)‖ ^ 2 ≤ η
        rw [← sub_mul, norm_mul, norm_ray, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        exact (sq_sqrt_diff_le (hp i) (hq i)).trans (hm i)
      _ = _ := by simp
  have h₂ : ‖polarRow q a - polarRow q b‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε).mp
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ i, q i * ε^2 := by
        apply sum_le_sum
        intro i _
        change ‖(Real.sqrt (q i) : ℂ) * ray (a i) - (Real.sqrt (q i) : ℂ) * ray (b i)‖ ^ 2 ≤ _
        rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq i)]
        exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) hε).mpr ((norm_ray_sub_le _ _).trans (ha i))) (hq i)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (polarRow q a) _).trans (add_le_add h₁ h₂)

theorem sorted_real_mergeSort (xs : List ℝ) : xs.mergeSort.Pairwise (· ≤ ·) := by
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (a b : ℝ) => decide (a ≤ b))
    (fun a b c => by simp only [decide_eq_true_eq]; exact le_trans)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) xs

/-- A monotone rounding map commutes with sorting, including ties. -/
theorem mergeSort_map_monotone (f : ℝ → ℝ) (hf : Monotone f) (xs : List ℝ) :
    (xs.mergeSort.map f) = (xs.map f).mergeSort := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ hab hba => le_antisymm hab hba) ?_ (sorted_real_mergeSort _) ?_
  · rw [List.pairwise_map]
    exact (sorted_real_mergeSort xs).imp (fun h => hf h)
  · exact ((List.mergeSort_perm xs _).map f).trans (List.mergeSort_perm (xs.map f) _).symm

/-- Adjacent differences of cuts indexed from 0 to d. -/
def spacing {d : ℕ} (c : Fin (d+1) → ℝ) (i : Fin d) : ℝ :=
  c i.succ - c i.castSucc

theorem sum_spacing {d : ℕ} (c : Fin (d+1) → ℝ) :
    ∑ i, spacing c i = c (Fin.last d) - c 0 := by
  let v : ℕ → ℝ := fun i => if h : i < d+1 then c ⟨i, h⟩ else 0
  calc
    _ = ∑ i : Fin d, (v (i.val+1) - v i.val) := by
      apply sum_congr rfl
      intro i _
      have h₀ : i.val < d+1 := Nat.lt_succ_of_lt i.isLt
      have h₁ : i.val + 1 < d+1 := Nat.succ_lt_succ i.isLt
      simp only [spacing, v, dif_pos h₀, dif_pos h₁]
      rfl
    _ = v d - v 0 := by rw [Fin.sum_univ_eq_sum_range (fun i => v (i+1) - v i), sum_range_sub]
    _ = _ := by simp [v, Fin.last]

/-- Simultaneous perturbation of all cuts changes any one gap by at most twice
the maximum perturbation of a cut. -/
theorem abs_spacing_sub_le {d : ℕ} (c c' : Fin (d+1) → ℝ) {η : ℝ}
    (h : ∀ i, |c i - c' i| ≤ η) (i : Fin d) :
    |spacing c i - spacing c' i| ≤ 2 * η := by
  rw [show spacing c i - spacing c' i =
      (c i.succ - c' i.succ) + -(c i.castSucc - c' i.castSucc) by unfold spacing; ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg, two_mul]; exact add_le_add (h _) (h _))

/-- For sorted cuts with fixed endpoints, binwise rounding preserves the
unit row norm and gives the prescribed Euclidean row error. -/
theorem norm_rounded_row_sub_le {d J : ℕ} (hJ : 0 < J)
    (c c' : Fin (d+1) → ℝ) (a b : Fin d → ℝ)
    (hc : Monotone c) (hc' : Monotone c')
    (h₀' : c' 0 = 0) (h₁' : c' (Fin.last d) = 1)
    (hcuts : ∀ i, |c i - c' i| ≤ 1 / (2 * J))
    (hangles : ∀ i, |a i - b i| ≤ Real.pi / J) :
    ‖polarRow (spacing c) a - polarRow (spacing c') b‖ ≤
      Real.sqrt ((d : ℝ) / J) + Real.pi / J := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hnonneg (v : Fin (d+1) → ℝ) (hv : Monotone v) (i : Fin d) : 0 ≤ spacing v i :=
    sub_nonneg.mpr (hv (by change i.val ≤ i.val + 1; omega))
  have hsum : ∑ i, spacing c' i = 1 := by rw [sum_spacing, h₀', h₁', sub_zero]
  have hgap (i : Fin d) : |spacing c i - spacing c' i| ≤ 1 / (J : ℝ) := by
    convert abs_spacing_sub_le c c' hcuts i using 1
    field_simp
  simpa only [Fintype.card_fin, mul_one_div] using
    norm_polarRow_sub_le _ _ _ _ (hnonneg c hc) (hnonneg c' hc') hsum
      (div_nonneg Real.pi_pos.le hj.le) hgap hangles

/-- Midpoint of the bin containing x. The extension to the real line is used
only for the monotonicity needed to commute the map with sorting. -/
noncomputable def midpointRound (J : ℕ) (x : ℝ) : ℝ :=
  ((⌊(J : ℝ) * x⌋₊ : ℝ) + 1 / 2) / J

theorem midpointRound_monotone (J : ℕ) : Monotone (midpointRound J) := by
  intro x y hxy
  unfold midpointRound
  have hf := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg J))
  have hreal : (⌊(J : ℝ) * x⌋₊ : ℝ) ≤ (⌊(J : ℝ) * y⌋₊ : ℝ) := by exact_mod_cast hf
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg J)

theorem midpointRound_bin {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ⌊(J : ℝ) * x⌋₊ < J := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  apply (Nat.floor_lt (mul_nonneg hj.le hx.1)).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hj

theorem abs_sub_midpointRound_le {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 0 ≤ x) :
    |x - midpointRound J x| ≤ 1 / (2 * J) := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  let k := ⌊(J : ℝ) * x⌋₊
  have hl : (k : ℝ) ≤ J * x := Nat.floor_le (mul_nonneg hj.le hx)
  have hu : (J : ℝ) * x < k + 1 := Nat.lt_floor_add_one _
  have he : x - midpointRound J x = ((J : ℝ) * x - (k + 1 / 2)) / J := by
    change x - ((k : ℝ) + 1 / 2) / J = _
    field_simp
  rw [he, abs_div, abs_of_nonneg hj.le, show 1 / (2 * (J : ℝ)) = (1 / 2) / J by ring]
  apply div_le_div_of_nonneg_right _ hj.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_angle_sub_midpointRound_le {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 0 ≤ x) :
    |2 * Real.pi * x - 2 * Real.pi * midpointRound J x| ≤ Real.pi / J := by
  have hp := Real.pi_pos
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ 2 * Real.pi * (1 / (2 * J)) :=
      mul_le_mul_of_nonneg_left (abs_sub_midpointRound_le hJ hx) (by positivity)
    _ = _ := by field_simp

end MO492230
