import Mathlib

open scoped BigOperators

namespace Erdos891Bounds

private theorem next_multiple (n M : ℕ) (hM : 0 < M) :
    ∃ j < M, M ∣ n+j := by
  by_cases h : n % M = 0
  · exact ⟨0, hM, by simpa using Nat.dvd_of_mod_eq_zero h⟩
  have hr := Nat.mod_lt n hM
  refine ⟨M-n%M, by omega, n/M+1, ?_⟩
  rw [Nat.mul_add, mul_one]
  have hdiv := Nat.mod_add_div n M
  omega


/-- An interval failing the required prime count contains a smooth
multiple of the product of the primes below K. -/
theorem smooth_multiple_of_failure (n K : ℕ) (hn : 0 < n)
    (hbad : ∀ j < K.primesBelow.prod id,
      (n+j).primeFactors.card ≤ K.primesBelow.card) :
    ∃ j < K.primesBelow.prod id, n+j ∈ Nat.smoothNumbers K := by
  let M := K.primesBelow.prod id
  have hM : 0 < M := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow hp).pos
  obtain ⟨j, hj, hd⟩ := next_multiple n M hM
  have hsubset : K.primesBelow ⊆ (n+j).primeFactors := by
    intro p hp
    have hpd : p ∣ M := Finset.dvd_prod_of_mem id hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primesBelow hp, hpd.trans hd, by omega⟩
  have heq := Finset.eq_of_subset_of_card_le hsubset (hbad j hj)
  refine ⟨j, hj, Nat.mem_smoothNumbers_iff_primeFactors_subset.mpr ⟨by omega, ?_⟩⟩
  exact heq.symm.subset

private theorem window_count_from_pairs (bad smooth : Finset ℕ) (M : ℕ)
    (hs : bad ⊆ (smooth ×ˢ Finset.range M).image (fun (m,j) => m-j)) :
    bad.card ≤ M * smooth.card := by
  calc
    bad.card ≤ ((smooth ×ˢ Finset.range M).image (fun (m,j) => m-j)).card :=
      Finset.card_le_card hs
    _ ≤ (smooth ×ˢ Finset.range M).card :=
      Finset.card_image_le (s := smooth ×ˢ Finset.range M) (f := fun (m,j) => m-j)
    _ = M * smooth.card := by rw [Finset.card_product, Finset.card_range, Nat.mul_comm]

/-- At most O(sqrt X) starts below X fail for a fixed primorial. -/
theorem exceptional_count_bound (X K : ℕ) (bad : Finset ℕ)
    (hbad : ∀ n ∈ bad, 0 < n ∧ n < X ∧
      ∀ j < K.primesBelow.prod id, (n+j).primeFactors.card ≤ K.primesBelow.card) :
    bad.card ≤ (K.primesBelow.prod id) * 2^K.primesBelow.card *
      (X+K.primesBelow.prod id).sqrt := by
  classical
  let M := K.primesBelow.prod id
  let pairs := Nat.smoothNumbersUpTo (X+M) K ×ˢ Finset.range M
  have hs : bad ⊆ pairs.image (fun (m,j) => m-j) := by
    intro n hn
    obtain ⟨hnpos, hnlt, hnfail⟩ := hbad n hn
    obtain ⟨j, hj, hsm⟩ := smooth_multiple_of_failure n K hnpos hnfail
    have hjM : j < M := hj
    refine Finset.mem_image.mpr ⟨(n+j,j), Finset.mem_product.mpr ⟨?_, ?_⟩, by simp⟩
    · exact Nat.mem_smoothNumbersUpTo.mpr ⟨by omega, hsm⟩
    · exact Finset.mem_range.mpr hjM
  have hc := window_count_from_pairs bad (Nat.smoothNumbersUpTo (X+M) K) M hs
  have hb := hc.trans
    (Nat.mul_le_mul_left M (Nat.smoothNumbersUpTo_card_le (X+M) K))
  rw [← Nat.mul_assoc] at hb
  exact hb

#print axioms exceptional_count_bound

end Erdos891Bounds
