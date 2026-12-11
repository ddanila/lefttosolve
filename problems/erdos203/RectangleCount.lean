import Mathlib

open Finset
open scoped BigOperators

namespace Erdos203Bounds

private theorem residue_count_le {A a r : ℕ} (ha : 0 < a) (hd : a ∣ A) :
    ((range A).filter (fun x => x ≡ r [MOD a])).card ≤ A/a := by
  convert card_le_card_of_injOn (fun x : ℕ => x/a)
    (s := (range A).filter (fun x => x ≡ r [MOD a])) (t := range (A/a)) ?_ ?_ using 1
  · simp
  · intro x hx
    have hlt := mem_range.mp (mem_filter.mp hx).1
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul ha).mpr (by rwa [Nat.div_mul_cancel hd])
  · intro x hx y hy he
    have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    change x%a = y%a at hxy
    change x/a = y/a at he
    exact (Nat.mod_add_div x a).symm.trans (by rw [hxy, he, Nat.mod_add_div])

/-- A rectangle covering by single residue pairs requires a total
cardinality budget at least the area of a common period box. -/
theorem covering_area_le {ι : Type} (s : Finset ι) (A B : ℕ)
    (a b α β : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i ∧ a i ∣ A)
    (hb : ∀ i ∈ s, 0 < b i ∧ b i ∣ B)
    (hcover : ∀ x < A, ∀ y < B, ∃ i ∈ s, x ≡ α i [MOD a i] ∧ y ≡ β i [MOD b i]) :
    A*B ≤ ∑ i ∈ s, (A/a i)*(B/b i) := by
  classical
  let R (i : ι) := ((range A).filter (fun x => x ≡ α i [MOD a i])) ×ˢ
    ((range B).filter (fun y => y ≡ β i [MOD b i]))
  have hsub : range A ×ˢ range B ⊆ s.biUnion R := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨i, hi, hxi, hyi⟩ := hcover x (mem_range.mp hx) y (mem_range.mp hy)
    exact mem_biUnion.mpr ⟨i, hi, mem_product.mpr ⟨mem_filter.mpr ⟨hx, hxi⟩,
      mem_filter.mpr ⟨hy, hyi⟩⟩⟩
  calc
    A*B = (range A ×ˢ range B).card := by simp
    _ ≤ (s.biUnion R).card := card_le_card hsub
    _ ≤ ∑ i ∈ s, (R i).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      dsimp only [R]
      rw [card_product]
      exact Nat.mul_le_mul (residue_count_le (ha i hi).1 (ha i hi).2)
        (residue_count_le (hb i hi).1 (hb i hi).2)

/-- A period supplied by a covering certificate must be a multiple
of the multiplicative order of its nonzero base. -/
theorem order_divides_period {F : Type} [Field F] {x : F} (hx : x ≠ 0)
    {r a : ℕ} (h : x^(r+a) = x^r) : orderOf x ∣ a := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply mul_left_cancel₀ (pow_ne_zero r hx)
  simpa only [pow_add, mul_one] using h

#print axioms covering_area_le
#print axioms order_divides_period

end Erdos203Bounds
