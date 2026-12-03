import Mathlib

open scoped BigOperators
namespace A335319

theorem prime_tail_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^81 ≤ 1/x^80 - 1/(x+1)^80 := by
  have hp : 0 < x+1 := by positivity
  have hpow : x^79 ≤ (x+1)^79 := by gcongr; linarith
  have hmul := mul_le_mul_of_nonneg_left hpow hx.le
  have hgoal : x^80 ≤ (x+1)^80 - (x+1)^79 := by
    calc
      x^80 = x * x^79 := by ring
      _ ≤ x * (x+1)^79 := hmul
      _ = (x+1)^80 - (x+1)^79 := by ring
  have hd : (x+1)^79 ≤ (x+1)^80 - x^80 := by linarith
  calc
    1/(x+1)^81 = (x+1)^79 / ((x+1)^80 * (x+1)^80) := by
      field_simp
    _ ≤ ((x+1)^80 - x^80) / (x^80 * (x+1)^80) := by
      have hden : x^80 * (x+1)^80 ≤ (x+1)^80 * (x+1)^80 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le (by linarith) 80) (by positivity)
      exact div_le_div₀ ((pow_nonneg hp.le 79).trans hd) hd (by positivity) hden
    _ = 1/x^80 - 1/(x+1)^80 := by field_simp

theorem prime_tail_range (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / ((128 + k : ℕ) : ℝ)^81) ≤ 1/(127 : ℝ)^80 := by
  have hle : (∑ k ∈ Finset.range n, 1 / ((128 + k : ℕ) : ℝ)^81) +
      1 / ((127 + n : ℕ) : ℝ)^80 ≤ 1/(127 : ℝ)^80 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := prime_tail_step (x := ((127 + n : ℕ) : ℝ)) (by positivity)
      have h1 : (↑(128 + n) : ℝ) = ↑(127 + n) + 1 := by push_cast; ring
      have h2 : (↑(127 + (n+1)) : ℝ) = ↑(127 + n) + 1 := by push_cast; ring
      rw [h1, h2]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans hle

theorem prime_tail_sum (s : Finset ℕ) (hs : ∀ p ∈ s, 128 ≤ p) :
    (∑ p ∈ s, 24 * (4/(p : ℝ))^81) ≤ (1 : ℝ)/10^118 := by
  let t := s.image (fun p => p - 128)
  have ht : t ⊆ Finset.range (s.sup id + 1) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have hmax : p ≤ s.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ p ∈ s, 1/(p : ℝ)^81) ≤ 1/(127 : ℝ)^80 := by
    calc
      (∑ p ∈ s, 1/(p : ℝ)^81) = ∑ k ∈ t, 1/((128+k : ℕ) : ℝ)^81 := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro p hp
          rw [Nat.add_comm, Nat.sub_add_cancel (hs p hp)]
        · intro a ha b hb hab
          have ha' := hs a ha
          have hb' := hs b hb
          change a - 128 = b - 128 at hab
          omega
      _ ≤ ∑ k ∈ Finset.range (s.sup id + 1), 1/((128+k : ℕ) : ℝ)^81 :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
      _ ≤ _ := prime_tail_range _
  calc
    (∑ p ∈ s, 24 * (4/(p : ℝ))^81) = (24 * 4^81) * ∑ p ∈ s, 1/(p : ℝ)^81 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [div_pow]
      simp [div_eq_mul_inv, mul_assoc]
    _ ≤ (24 * 4^81) * (1/(127 : ℝ)^80) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by norm_num

end A335319
