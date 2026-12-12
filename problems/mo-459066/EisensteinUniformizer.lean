import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring

open Polynomial

namespace MO459066

/-- A binomial whose constant parameter has discrete valuation one is
irreducible over the valued field, for every positive exponent. -/
theorem irreducible_binomial_of_uniformizer {F : Type*} [Field F]
    (w : Valuation F (WithZero (Multiplicative ℤ))) {a : F}
    (ha : w a = WithZero.exp (-1 : ℤ)) {n : ℕ} (hn : 0 < n) :
    Irreducible (X ^ n - C a : F[X]) := by
  let R := w.valuationSubring
  have ha₁ : w a < 1 := by rw [ha, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
  let u : R := ⟨a, ha₁.le⟩
  let P := IsLocalRing.maximalIdeal R
  let : IsFractionRing R F := (Valuation.valuationSubring.integers w).isFractionRing
  let : IsIntegrallyClosed R := (Valuation.valuationSubring.integers w).isIntegrallyClosed
  have hu : u ∈ P := (w.mem_maximalIdeal_iff).mpr ha₁
  have hP : P = Ideal.span {u} := by
    apply (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
    · have hle : Ideal.span {u} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu)
      exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle
    · intro x hx
      rw [Ideal.mem_span_singleton]
      have hx' : w (x : F) < 1 := (w.mem_maximalIdeal_iff).mp hx
      have hxa : w (x : F) ≤ w a := by
        by_cases hz : w (x : F) = 0
        · simp [hz]
        · rw [← WithZero.exp_log hz, ha, WithZero.exp_le_exp]
          rw [← WithZero.exp_log hz, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx'
          omega
      have hdiv : w ((x : F) / a) ≤ 1 := by
        rw [map_div₀, div_le_one₀]
        · exact hxa
        · simp [ha]
      have hne : a ≠ 0 := by
        intro he
        rw [he, map_zero] at ha
        exact (show 0 < WithZero.exp (-1 : ℤ) from WithZero.exp_pos).ne' ha.symm
      exact ⟨⟨(x : F) / a, hdiv⟩, Subtype.ext (by
        change (x : F) = a * ((x : F) / a)
        rw [mul_comm, div_mul_cancel₀ _ hne])⟩
  have hu₂ : u ∉ P ^ 2 := by
    rw [hP, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨b, hb⟩
    have hh := congrArg (fun z : R => w (z : F)) hb
    change w a = w (a ^ 2 * (b : F)) at hh
    rw [map_mul, map_pow, ha] at hh
    have hle : w (b : F) ≤ 1 := b.property
    have hh' : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-1 : ℤ) ^ 2 := by
      calc
        _ = WithZero.exp (-1 : ℤ) ^ 2 * w (b : F) := hh
        _ ≤ _ := mul_le_of_le_one_right zero_le hle
    rw [pow_two, ← WithZero.exp_add, WithZero.exp_le_exp] at hh'
    omega
  let p : R[X] := X ^ n - C u
  have hp : p.Monic := monic_X_pow_sub_C u hn.ne'
  have hdeg : p.natDegree = n := natDegree_X_pow_sub_C
  have hirr : Irreducible p := by
    apply irreducible_of_eisenstein_criterion (P := P) (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    · rw [hp.leadingCoeff]
      exact Ideal.one_notMem _
    · intro i hi
      have hni : i < n := by
        rw [← hdeg]
        exact Polynomial.coe_lt_degree.mp hi
      by_cases h : i = 0
      · subst i
        simpa [p, coeff_X_pow, hn.ne', Nat.ne_of_lt hn] using P.neg_mem hu
      · simp [p, coeff_X_pow, hni.ne, coeff_C, h]
    · exact natDegree_pos_iff_degree_pos.mp (hdeg ▸ hn)
    · simpa [p, coeff_X_pow, hn.ne', Nat.ne_of_lt hn] using hu₂
    · exact hp.isPrimitive
  have hm := (hp.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
  simpa [p, u] using hm

end MO459066
