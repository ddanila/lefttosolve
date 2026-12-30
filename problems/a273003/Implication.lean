import Fibonacci987

/-!
Comparison of OEIS A273003 with Zubkov's Zenodo release 0.1.0.
The local definition and statement below use the text of the site
statement at blob 8d8bdf2e0efb9574e0786823d22b0846564969a6.
The root theorem comes from the independently published project.
-/

namespace SiteComparison

def IsDescendingDigits (n : ℕ) : Prop :=
  List.Pairwise (fun a b : ℕ => b ≤ a) (Nat.digits 10 n).reverse

theorem main : IsGreatest {x : ℕ | ∃ n : ℕ, Nat.fib n = x ∧ IsDescendingDigits x} 987 :=
  OMA.S_oeis_a273003.main

theorem all_larger_indices (n : ℕ) (hn : 17 ≤ n) :
    ¬ IsDescendingDigits (Nat.fib n) := by
  intro hd
  have bound : Nat.fib n ≤ 987 := main.2 ⟨n, rfl, hd⟩
  have hlo : 1597 ≤ Nat.fib n := by
    exact (show 1597 ≤ Nat.fib 17 by decide).trans (Nat.fib_mono hn)
  exact (by decide : ¬ 1597 ≤ 987) (hlo.trans bound)

#print axioms main
#print axioms all_larger_indices

end SiteComparison
