import Mathlib

namespace A331625

private theorem quotient_injective_on_hits {a m d : ℕ} (hd : 0 < d)
    (hcop : d.Coprime m) {x y : ℕ} (hx : d ∣ a + m * x) (hy : d ∣ a + m * y)
    (hq : x / d = y / d) : x = y := by
  wlog hxy : x ≤ y
  · exact (this hd hcop hy hx hq.symm (by omega)).symm
  have hdvd : d ∣ m * (y - x) := by
    have h := Nat.dvd_sub hy hx
    rwa [Nat.add_sub_add_left, ← Nat.mul_sub] at h
  have hdvd' : d ∣ y - x := hcop.dvd_of_dvd_mul_left hdvd
  have hremx := Nat.mod_add_div x d
  have hremy := Nat.mod_add_div y d
  rw [← hq] at hremy
  have hlt : y - x < d := by
    have := Nat.mod_lt y hd
    omega
  have hz := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
  omega

/-- A modulus coprime to the step hits at most one position per full
interval of its length. -/
theorem progression_hits_le (a m d length : ℕ) (hd : 0 < d) (hcop : d.Coprime m) :
    ((Finset.range length).filter (fun x => d ∣ a + m * x)).card ≤ length / d + 1 := by
  rw [← Finset.card_range (length / d + 1)]
  refine Finset.card_le_card_of_injOn (fun x : ℕ => x / d) ?_ ?_
  · intro x hx
    have hxl := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxl.le))
  · intro x hx y hy hq
    exact quotient_injective_on_hits hd hcop (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 hq

/-- There is a common position where the total number of hits over all
offsets and moduli is at most the sum of their individual average bounds. -/
theorem exists_low_progression_hits (a m length offsets : ℕ) {ι : Type*} (D : Finset ι) (modulus : ι → ℕ)
    (hlen : 0 < length) (hD : ∀ d ∈ D, 0 < modulus d ∧ (modulus d).Coprime m) :
    ∃ x < length,
      length * (∑ t ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + t + m * x).card)) ≤
        offsets * ∑ d ∈ D, (length / modulus d + 1) := by
  let hits (x : ℕ) := ∑ t ∈ Finset.range offsets,
    (D.filter fun d => modulus d ∣ a + t + m * x).card
  let bound := offsets * ∑ d ∈ D, (length / modulus d + 1)
  have ht : ∑ x ∈ Finset.range length, hits x ≤ bound := by
    calc
      _ = ∑ x ∈ Finset.range length, ∑ t ∈ Finset.range offsets,
          ∑ d ∈ D, if modulus d ∣ a + t + m * x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        unfold hits
        apply Finset.sum_congr rfl
        intro t _
        exact (Finset.sum_boole (R := ℕ) (fun d => modulus d ∣ a + t + m * x) D).symm
      _ = ∑ t ∈ Finset.range offsets, ∑ d ∈ D,
          ((Finset.range length).filter (fun x => modulus d ∣ a + t + m * x)).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        exact Finset.sum_boole (R := ℕ) (fun x => modulus d ∣ a + t + m * x) _
      _ ≤ bound := by
        have hconst : (∑ _t ∈ Finset.range offsets, ∑ d ∈ D, (length / modulus d + 1)) = bound := by
          simp [bound]
        rw [← hconst]
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro d hd
        exact progression_hits_le (a + t) m (modulus d) length (hD d hd).1 (hD d hd).2
  have ht' : ∑ x ∈ Finset.range length, length * hits x ≤
      ∑ _x ∈ Finset.range length, bound := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ ht
  obtain ⟨x, hx, hb⟩ := Finset.exists_le_of_sum_le
    ⟨0, Finset.mem_range.mpr hlen⟩ ht'
  exact ⟨x, Finset.mem_range.mp hx, hb⟩

/-- The expected hit count is bounded by the reciprocal sum plus the total
rounding error. The same choice of position works for the combined offsets. -/
theorem exists_low_progression_hits_real (a m length offsets : ℕ) {ι : Type*} (D : Finset ι) (modulus : ι → ℕ)
    (hlen : 0 < length) (hD : ∀ d ∈ D, 0 < modulus d ∧ (modulus d).Coprime m) :
    ∃ x < length,
      (↑(∑ t ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + t + m * x).card)) : ℝ) ≤
        offsets * ((∑ d ∈ D, (modulus d : ℝ)⁻¹) + D.card / (length : ℝ)) := by
  obtain ⟨x, hx, ht⟩ := exists_low_progression_hits a m length offsets D modulus hlen hD
  refine ⟨x, hx, ?_⟩
  have hh : (length : ℝ) *
      (↑(∑ t ∈ Finset.range offsets, ((D.filter fun d => modulus d ∣ a + t + m * x).card)) : ℝ) ≤
        offsets * ∑ d ∈ D, (((length / modulus d : ℕ) : ℝ) + 1) := by
    exact_mod_cast ht
  have hs : (∑ d ∈ D, (((length / modulus d : ℕ) : ℝ) + 1)) ≤
      (length : ℝ) * (∑ d ∈ D, (modulus d : ℝ)⁻¹) + D.card := by
    calc
      _ ≤ ∑ d ∈ D, ((length : ℝ) * (modulus d : ℝ)⁻¹ + 1) := by
        apply Finset.sum_le_sum
        intro d _
        rw [← div_eq_mul_inv]
        exact add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  have hb : (0 : ℝ) < length := by exact_mod_cast hlen
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ offsets * ∑ d ∈ D, (((length / modulus d : ℕ) : ℝ) + 1) := hh
    _ ≤ offsets * ((length : ℝ) * (∑ d ∈ D, (modulus d : ℝ)⁻¹) + D.card) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [mul_left_comm (length : ℝ) (offsets : ℝ), mul_add (length : ℝ),
        mul_div_cancel₀ _ (ne_of_gt hb)]

end A331625
