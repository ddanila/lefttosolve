import OMAReductions.R_oeis_a292083_R1
import Mathlib

/- For each candidate denominator b, the equation forces the numerator
prime to be ⌊k*b/2⌋. Only the denominators need to be enumerated. -/
private def possible (n : ℕ) : Bool :=
  2 ≤ n && (List.range 314).all (fun d => decide (d ≤ 1 ∨ n ≤ d ∨ n % d ≠ 0))

private theorem possible_prime {n : ℕ} (h : n.Prime) : possible n = true := by
  simp only [possible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.two_le, fun d _ => ?_⟩
  by_cases hd : n % d = 0
  · rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd) with rfl | rfl <;> omega
  · exact Or.inr (Or.inr hd)

private theorem certify (k p q : ℕ)
    (w : Odd k ∧ p.Prime ∧ q.Prime ∧ q < 2*k ∧ k*q = 2*p+1)
    (unique : (List.range (2*k)).all (fun b =>
      decide (possible b = true → k*b % 2 = 1 → possible (k*b / 2) = true → b = q)) = true) :
    Odd k ∧ ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2*k ∧ k*t.2 = 2*t.1+1 := by
  refine ⟨w.1, (p,q), w.2, ?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hlt,he⟩
  change k*b = 2*a+1 at he
  have test := of_decide_eq_true (List.all_eq_true.mp unique b (List.mem_range.mpr hlt))
  have eq : b = q := test (possible_prime hb) (by omega) (by
    rw [show k*b / 2 = a by omega]
    exact possible_prime ha)
  subst b
  rw [w.2.2.2.2] at he
  exact Prod.ext (show a = p by omega) rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a292083_R1.H2 := by
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify 3 7 5 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 7 17 5 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 11 71 13 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 19 47 5 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 23 149 13 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 37 1091 59 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 47 1433 61 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 227 20543 181 (by norm_num [Nat.odd_iff]) (by decide +kernel)
  · exact certify 313 1721 11 (by norm_num [Nat.odd_iff]) (by decide +kernel)
