import FixedPrimeCertificates

namespace Erdos470Audit

/-- The H1 statement of the platform reduction at blob c70b42b5dc. -/
def Target : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,3,true),(7,3,true),(13,2,true)] 31 4 (10^21)

private theorem suffix_bounds (ys : List (ℕ × ℕ)) (start : ℕ)
    (tail : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) start)) :
    ∀ x ∈ ys, start ≤ x.1 ∧ 0 < x.2 := by
  induction ys generalizing start with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨lower, _, _, _, positive, rest⟩ := tail
    intro x member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨lower, positive⟩
    · obtain ⟨next, positive⟩ := ih (y.1 + 2) rest x member
      exact ⟨by omega, positive⟩

theorem target_of_branch
    (branch : ∀ ys : List (ℕ × ℕ), ys.length = 4 →
      (∀ x ∈ ys, 31 ≤ x.1) → (∀ x ∈ ys, 0 < x.2) →
      (∀ x ∈ fixedPrimePrefix ++ ys, x.1.Prime) →
      (fixedPrimePrefix ++ ys).Pairwise (fun a b => a.1 < b.1) →
      (((fixedPrimePrefix ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod) < 10 ^ 21 →
      (∀ d ∈ (((fixedPrimePrefix ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).properDivisors,
        d.Deficient) →
      ¬ (((fixedPrimePrefix ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod).Weird) : Target := by
  intro xs ys specs order n within weird primitive
  obtain ⟨prefixSpec, tail, length⟩ := specs
  obtain ⟨a, xsA, ha, restA, eqA⟩ := List.forall₂_cons_left_iff.mp prefixSpec
  obtain ⟨b, xsB, hb, restB, eqB⟩ := List.forall₂_cons_left_iff.mp restA
  obtain ⟨c, xsC, hc, restC, eqC⟩ := List.forall₂_cons_left_iff.mp restB
  have eqNil := List.forall₂_nil_left_iff.mp restC
  subst xs xsA xsB xsC
  have ea : a = (3, 3) := Prod.ext ha.2.1.symm (ha.2.2.2 rfl).symm
  have eb : b = (7, 3) := Prod.ext hb.2.1.symm (hb.2.2.2 rfl).symm
  have ec : c = (13, 2) := Prod.ext hc.2.1.symm (hc.2.2.2 rfl).symm
  subst a b c
  have bound := suffix_bounds ys 31 tail
  exact branch ys length (fun x hx => (bound x hx).1) (fun x hx => (bound x hx).2)
    order.1 order.2 within primitive weird

#print axioms target_of_branch

end Erdos470Audit
