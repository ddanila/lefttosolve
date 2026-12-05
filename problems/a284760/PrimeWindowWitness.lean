import Mathlib.Data.Nat.Prime.Defs

namespace OMA.A284760

/-- At each index, accept the candidate or check a supplied proper divisor.
A zero witness asks the checker to use the acceptance predicate. -/
def primeWindowCheck (candidate : ℕ → ℕ) (accept : ℕ → Bool)
    (start : ℕ) (factors : List ℕ) : Bool :=
  (factors.zipIdx start).all fun (d, i) =>
    let q := candidate i
    if d = 0 then accept q else decide (2 ≤ d ∧ d < q ∧ d ∣ q)

theorem accepted_of_prime_of_primeWindowCheck
    (candidate : ℕ → ℕ) (accept : ℕ → Bool) (start : ℕ) (factors : List ℕ)
    (hcheck : primeWindowCheck candidate accept start factors = true)
    (i : Fin factors.length) (hp : (candidate (start + i.val)).Prime) :
    accept (candidate (start + i.val)) = true := by
  let d := factors[i.val]
  let q := candidate (start + i.val)
  have hi : i.val < (factors.zipIdx start).length := by simpa only [List.length_zipIdx] using i.isLt
  have hm : (d, start + i.val) ∈ factors.zipIdx start := by
    simpa only [List.getElem_zipIdx] using
      (List.getElem_mem (l := factors.zipIdx start) (n := i.val) hi)
  have hh := List.all_eq_true.mp hcheck (d, start + i.val) hm
  change (if d = 0 then accept q else decide (2 ≤ d ∧ d < q ∧ d ∣ q)) = true at hh
  by_cases hd : d = 0
  · simpa only [if_pos hd] using hh
  · have hproper : 2 ≤ d ∧ d < q ∧ d ∣ q := by
      simpa only [if_neg hd, decide_eq_true_eq] using hh
    exact False.elim ((Nat.ne_of_lt hproper.2.1) ((Nat.dvd_prime_two_le hp hproper.1).mp hproper.2.2))

end OMA.A284760
