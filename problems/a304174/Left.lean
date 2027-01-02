import Weights

namespace LongPath

abbrev K : ℕ := 4194304

/-- Two high odd values separated by k odd departures and b halvings. -/
structure Link (k b x y : ℕ) : Prop where
  lower : (3:ℚ)^k*x < (2:ℚ)^b*y
  upper : (2:ℚ)^b*y ≤ 5001/5000 * (3:ℚ)^k*x

/-- The later departure is a minimum. -/
theorem Link.left {k b x y : ℕ} (a : Link k b x y) (le : k ≤ 2093) (hy : K ≤ y) (h : y ≤ x) :
    (4194304:ℚ)/x ≤ L k := by
  have yp : (0:ℚ) < y := by exact_mod_cast (show 0<y by unfold K at hy; omega)
  have xp : (0:ℚ) < x := by exact_mod_cast (show 0<x by unfold K at hy; omega)
  have small : (3:ℚ)^k < 2^b := by
    apply lt_of_mul_lt_mul_right _ yp.le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)).trans_lt a.lower
  have m : (3:ℕ)^k < 2^b := by exact_mod_cast small
  have bo : down k < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((control powers_ok le).1.trans_lt m)
  have be : (2:ℚ)^(down k+1) ≤ 2^b :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ (left_ge k)
  rw [div_le_div_iff₀ xp (by positivity), mul_comm (4194304:ℚ)]
  have ka : (4194304:ℚ) ≤ y := by unfold K at hy; exact_mod_cast hy
  exact (mul_le_mul be ka (by norm_num) (by positivity)).trans a.upper

/-- The earlier departure is a minimum. -/
theorem Link.right {k b x y : ℕ} (a : Link k b x y) (le : k ≤ 2093) (hx : K ≤ x) (h : x ≤ y) :
    (4194304:ℚ)/y ≤ R k := by
  have yp : (0:ℚ) < y := by exact_mod_cast (show 0<y by unfold K at hx; omega)
  have xp : (0:ℚ) < x := by exact_mod_cast (show 0<x by unfold K at hx; omega)
  have small : (2:ℚ)^b ≤ 5001/5000 * 3^k := by
    apply le_of_mul_le_mul_right _ xp
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)).trans a.upper
  have m : (2:ℕ)^b * 5000 ≤ 3^k * 5001 := by
    have e : (2:ℚ)^b * 5000 ≤ 3^k * 5001 := by linarith
    exact_mod_cast e
  have bo : b ≤ up k := by
    have e : (2:ℕ)^b < 2^(up k + 1) :=
      lt_of_mul_lt_mul_right (m.trans_lt (control powers_ok le).2) (by decide)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e)
  apply le_trans _ (right_ge k)
  rw [div_le_div_iff₀ yp (by positivity), mul_comm (4194304:ℚ)]
  have ka : (4194304:ℚ) ≤ x := by unfold K at hx; exact_mod_cast hx
  have e := (mul_le_mul_of_nonneg_left ka (by positivity : 0 ≤ (3:ℚ)^k)).trans a.lower.le
  exact e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) bo) yp.le)


open Finset

def Cost (p : ℕ → ℕ) (l : ℕ) : ℚ := ∑ i ∈ range l, (4194304:ℚ) / p i

theorem total_cost {p : ℕ → ℕ} {l : ℕ} (u : l ≤ 2091)
    (hi : ∀ i < l, K ≤ p i)
    (jump : ∀ i j : ℕ, i < j → j < l → ∃ b, Link (j-i) b (p i) (p j)) :
    Cost p l ≤ 15101/10 := by
  by_cases e : l = 0
  · norm_num [Cost,e]
  obtain ⟨m, hm, least⟩ := Finset.exists_min_image (range l) p (nonempty_range_iff.mpr e)
  rw [mem_range] at hm
  let r := l-(m+1)
  have size : m+1+r = l := by unfold r; omega
  have mid : (4194304:ℚ)/p m ≤ 1 := by
    have mp : (4194304:ℚ) ≤ p m := by exact_mod_cast hi m hm
    exact (div_le_one (by linarith)).mpr mp
  have left : (∑ i ∈ range m, (4194304:ℚ)/p i) ≤ ∑ j ∈ range m, L (j+1) := by
    rw [← sum_range_reflect]
    apply sum_le_sum
    intro i hi'
    rw [mem_range] at hi'
    obtain ⟨b, hb⟩ := jump (m-1-i) m (by omega) hm
    have v := hb.left (by omega) (hi m hm) (least _ (mem_range.mpr (by omega)))
    rwa [show m-(m-1-i)=i+1 by omega] at v
  have right : (∑ i ∈ range r, (4194304:ℚ)/p (m+1+i)) ≤ ∑ j ∈ range r, R (j+1) := by
    apply sum_le_sum
    intro i hi'
    rw [mem_range] at hi'
    obtain ⟨b, hb⟩ := jump m (m+1+i) (by omega) (by omega)
    have v := hb.right (by omega) (hi m hm) (least _ (mem_range.mpr (by omega)))
    rwa [show m+1+i-m=i+1 by omega] at v
  unfold Cost
  rw [← size, sum_range_add, sum_range_succ, add_comm _ ((4194304:ℚ)/p m)]
  exact (add_le_add (add_le_add mid left) right).trans (total m r (by omega))

end LongPath
