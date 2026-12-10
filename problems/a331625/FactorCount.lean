import Mathlib

namespace A331625

private theorem pow_countP_le_prod (M : ℕ) (w : List ℕ) (hw : ∀ p ∈ w, 0 < p) :
    M ^ w.countP (fun p => decide (M < p)) ≤ w.prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hp := hw p (by simp)
    have ht := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    by_cases h : M < p
    · simp only [List.countP_cons, h, decide_true, if_true, List.prod_cons]
      rw [pow_succ, Nat.mul_comm p]
      exact Nat.mul_le_mul ht h.le
    · simp only [List.countP_cons, h, decide_false, Bool.false_eq_true, if_false, List.prod_cons]
      exact ht.trans (by
        conv_lhs => rw [← one_mul w.prod]
        exact Nat.mul_le_mul_right _ hp)

theorem large_factors_lt {n M b : ℕ} (hn : 0 < n) (hM : 0 < M) (hsize : n < M ^ b) :
    n.primeFactorsList.countP (fun p => decide (M < p)) < b := by
  have hp := pow_countP_le_prod M n.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList hn.ne'] at hp
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hM h).trans hp)) hsize

/-- Each occurrence of a prime in P is counted once by the corresponding
exponent of a dividing prime power. -/
theorem sum_factorization_eq_hits (n E : ℕ) (P : Finset ℕ) (hn : 0 < n)
    (hsize : n < 2 ^ E) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, n.factorization p) =
      ((P ×ˢ Finset.Ico 1 E).filter fun pk => pk.1 ^ pk.2 ∣ n).card := by
  calc
    _ = ∑ pk ∈ P ×ˢ Finset.Ico 1 E, if pk.1 ^ pk.2 ∣ n then 1 else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro p hp
      rw [show (∑ k ∈ Finset.Ico 1 E, if p ^ k ∣ n then 1 else 0) = _ from
        Finset.sum_boole (R := ℕ) (fun k => p ^ k ∣ n) _]
      exact Nat.factorization_eq_card_pow_dvd_of_lt (hP p hp) hn
        (hsize.trans_le (Nat.pow_le_pow_left (hP p hp).two_le E))
    _ = _ := Finset.sum_boole (R := ℕ) (fun pk : ℕ × ℕ => pk.1 ^ pk.2 ∣ n) _

/-- The factor list count is bounded by the large factors and the total
multiplicities of a set containing every intervening prime factor. -/
theorem count_larger_le (n q M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ n.primeFactorsList, q < p → p ≤ M → p ∈ P) :
    n.primeFactorsList.countP (fun p => decide (q < p)) ≤
      n.primeFactorsList.countP (fun p => decide (M < p)) + ∑ p ∈ P, n.factorization p := by
  rw [← Finset.sum_filter_count_eq_countP (fun p => q < p), ← Finset.sum_filter_count_eq_countP (fun p => M < p)]
  simp only [Nat.primeFactorsList_count_eq]
  have hsub : n.primeFactorsList.toFinset.filter (fun p => q < p) ⊆
      n.primeFactorsList.toFinset.filter (fun p => M < p) ∪ P := by
    intro p hp
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hp
    by_cases h : M < p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩)
    · exact Finset.mem_union_right _ (hP p (List.mem_toFinset.mp hm) hq (by omega))
  apply (Finset.sum_le_sum_of_subset hsub).trans
  let S := n.primeFactorsList.toFinset.filter (fun p => M < p)
  change (∑ p ∈ S ∪ P, n.factorization p) ≤ (∑ p ∈ S, n.factorization p) + ∑ p ∈ P, n.factorization p
  rw [← Finset.sum_union_inter (s₁ := S) (s₂ := P)]
  exact Nat.le_add_right _ _

end A331625
