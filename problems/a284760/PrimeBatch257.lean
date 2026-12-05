import PrimeShortlist
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem exclude199 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 199 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 199 99 3 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 199 3 [2, 3, 3, 11] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude211 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 211 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 211 105 2 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 211 2 [2, 3, 5, 7] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude223 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 223 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 223) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 223 111 3 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 223 3 [2, 3, 37] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude227 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 227 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 227) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 227 113 2 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 227 2 [2, 113] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude229 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 229 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 229 114 6 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 229 6 [2, 2, 3, 19] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude233 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 233 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 233) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 233 116 3 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 233 3 [2, 2, 2, 29] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude239 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 239 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 239 119 7 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 239 7 [2, 7, 17] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude241 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 241 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 241 120 7 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 241 7 [2, 2, 2, 2, 3, 5] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude251 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 251 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 251 125 6 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 251 6 [2, 5, 5, 5] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem exclude257 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : 257 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  exact not_quartic_zero_of_prime_shortlist_check n 257 128 3 hn ho (by decide) hpn
    (by decide) (primeShortlist_orderOf 257 3 [2, 2, 2, 2, 2, 2, 2, 2] (by decide)
      (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem prime_cases_198_257 (p : Fin 258) :
    p.val.Prime → 197 < p.val → p.val ∈ [199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
  have check : ∀ q : Fin 258, q.val.Prime → 197 < q.val →
      q.val ∈ [199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by decide +kernel
  exact check p

/-- The packed square screen and direct cube checks extend the certified prime
factor exclusion through 257. -/
theorem not_quartic_zero_of_prime_dvd_up_to_257 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 257) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 197
  · exact not_quartic_zero_of_prime_dvd_up_to_197 n p hn ho hp h hpn
  have hcases := prime_cases_198_257 ⟨p, by omega⟩ Fact.out (Nat.lt_of_not_ge h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude199 n hn ho hpn
  · exact exclude211 n hn ho hpn
  · exact exclude223 n hn ho hpn
  · exact exclude227 n hn ho hpn
  · exact exclude229 n hn ho hpn
  · exact exclude233 n hn ho hpn
  · exact exclude239 n hn ho hpn
  · exact exclude241 n hn ho hpn
  · exact exclude251 n hn ho hpn
  · exact exclude257 n hn ho hpn

/-- Every odd composite below the square of the next prime is excluded. -/
theorem not_quartic_zero_of_composite_lt_263_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 263 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hlt : p < 263 := by
    by_contra! h
    exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left h 2).trans hsq)
  have hgap : ∀ q : Fin 263, q.val.Prime → q.val ≤ 257 := by decide +kernel
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_257 n p hn ho h5 (hgap ⟨p, hlt⟩ hp) hpn hd

end OMA.A284760
