import Mathlib

/-!
OEIS A129759, the sharp bound conjectured by Massias, Nicolas and Robin.
Source: https://oeis.org/A129759
Credit: @max-otc
-/

namespace OMA.S_oeis_a129759_c2

/-- Landau's function: the largest lcm of the parts of a partition of n. -/
def landau (n : ℕ) : ℕ := Finset.univ.sup (fun p : Nat.Partition n => p.parts.lcm)

/-- Largest prime factor of Landau's function (with value 1 when g(n) = 1). -/
def a (n : ℕ) : ℕ :=
  if landau n = 1 then 1 else (Nat.primeFactors (landau n)).sup id

/-! Theorem 5.1 is an explicit hypothesis below. The proof here checks
the translation between the two definitions of Landau's function. -/

open Finset

lemma remove_ones {n : ℕ} (p : Nat.Partition n) :
    (p.parts.filter (fun v => 2 ≤ v)).lcm = p.parts.lcm := by
  apply Nat.dvd_antisymm
  · exact Multiset.lcm_dvd.mpr fun _ hv =>
      Multiset.dvd_lcm (Multiset.mem_filter.mp hv).1
  · refine Multiset.lcm_dvd.mpr fun v hv => ?_
    have hp : 0 < v := p.parts_pos hv
    by_cases h : 2 ≤ v
    · exact Multiset.dvd_lcm (Multiset.mem_filter.mpr ⟨hv, h⟩)
    · have h1 : v = 1 := by omega
      exact h1.symm ▸ one_dvd _

noncomputable def maxOrder (α : Type) [Fintype α] [DecidableEq α] : ℕ :=
  univ.sup (fun σ : Equiv.Perm α => orderOf σ)

theorem identification (α : Type) [Fintype α] [DecidableEq α] :
    landau (Fintype.card α) = maxOrder α := by
  unfold landau maxOrder
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    let m := p.parts.filter (fun v => 2 ≤ v)
    have hm : m.sum ≤ Fintype.card α := by
      have h := Multiset.filter_le (fun v : ℕ => 2 ≤ v) p.parts
      obtain ⟨t, ht⟩ := exists_add_of_le h
      have ht' : p.parts = m + t := ht
      have he := p.parts_sum
      rw [ht', Multiset.sum_add] at he
      omega
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff α).mpr
      (show m.sum ≤ Fintype.card α ∧ ∀ x ∈ m, 2 ≤ x from
        ⟨hm, fun _ hx => (Multiset.mem_filter.mp hx).2⟩)
    have he : orderOf σ = p.parts.lcm := by
      rw [← Equiv.Perm.lcm_cycleType, hσ]
      exact remove_ones p
    rw [← he]
    exact le_sup (f := fun τ : Equiv.Perm α => orderOf τ) (mem_univ σ)
  · refine Finset.sup_le fun σ _ => ?_
    have he : σ.partition.parts.lcm = orderOf σ := by
      rw [← remove_ones σ.partition, Equiv.Perm.filter_parts_partition_eq_cycleType,
        Equiv.Perm.lcm_cycleType]
    rw [← he]
    exact le_sup (f := fun p : Nat.Partition _ => p.parts.lcm) (mem_univ σ.partition)

theorem max_order_fin (n : ℕ) : landau n = maxOrder (Fin n) := by
  simpa only [Fintype.card_fin] using identification (Fin n)

lemma nontrivial {n : ℕ} (hn : 2 ≤ n) : 1 < landau n := by
  have hm : ({2} : Multiset ℕ).sum ≤ Fintype.card (Fin n) ∧
      ∀ x ∈ ({2} : Multiset ℕ), 2 ≤ x := by simp [hn]
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr hm
  have he : orderOf σ = 2 := by rw [← Equiv.Perm.lcm_cycleType, hσ]; simp
  rw [max_order_fin]
  have h : orderOf σ ≤ maxOrder (Fin n) :=
    le_sup (f := fun τ : Equiv.Perm (Fin n) => orderOf τ) (mem_univ σ)
  omega

/-- The normalized estimate (5.1) and the stated largest prime at 215. -/
def Published : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (((maxOrder (Fin n)).primeFactors.sup id : ℕ) : ℝ) /
      Real.sqrt ((n : ℝ) * Real.log n) ≤
    (43 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)

theorem from_paper (h : Published) :
    ∀ n : ℕ, 4 < n → (a n : ℝ) ≤
      ((43 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)) *
        Real.sqrt ((n : ℝ) * Real.log n) := by
  intro n hn
  have hpos : 0 < Real.sqrt ((n : ℝ) * Real.log n) := by
    have hu : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos hu))
  rw [a, if_neg (nontrivial (n := n) (by omega)).ne', max_order_fin]
  exact (div_le_iff₀ hpos).mp (h n hn.le)

#print axioms remove_ones
#print axioms identification
#print axioms max_order_fin
#print axioms nontrivial
#print axioms from_paper
end OMA.S_oeis_a129759_c2
