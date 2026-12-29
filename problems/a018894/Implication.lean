import Mathlib

/-!
Comparison for OEIS A018894. The statement definitions are due to
Sudharsan Rajendiran. The restricted H2 is by @walterreade.

The published counterexample is due to NOELOO6, building on samyycX.
This file proves the logical implication. It treats the record data
checked in check.py as hypotheses.
-/

namespace ParentCheck

def ratio (k : ℕ) : ℚ := (ArithmeticFunction.sigma 1 k : ℚ) / (Nat.totient k : ℚ)

def IsRecord (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → ratio j < ratio k

def H2 : Prop :=
  ∀ t : ℕ, IsRecord t → 300 < t → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ ∀ r : ℕ, IsRecord r → r < t/p → p ∣ r → ratio r < ratio (t/p)

def Obstructs (t p r : ℕ) : Prop :=
  IsRecord r ∧ r < t/p ∧ p ∣ r ∧ ratio (t/p) ≤ ratio r

/-- A direct table of earlier records suffices. -/
theorem fromTable {t : ℕ} (ht : IsRecord t) (hlarge : 300 < t)
    (h : ∀ p : ℕ, p.Prime → p ∣ t → ∃ r : ℕ, Obstructs t p r) : ¬ H2 := by
  intro step
  obtain ⟨p, hp, hd, better⟩ := step t ht hlarge
  obtain ⟨r, hr, hlt, hpr, hy⟩ := h p hp hd
  exact (not_lt_of_ge hy) (better r hr hlt hpr)

/-- This is H1 of the earlier R2 reduction, proved upstream in #239784. -/
def Submultiplicative : Prop :=
  ∀ p n : ℕ, p.Prime → 0 < n → ratio (p*n) ≤ ratio p * ratio n

/-- The extra divisibility restriction is automatic for an earlier
obstruction. This is the contrapositive argument in reduction #153728. -/
theorem containsPrime (hs : Submultiplicative) {t p r : ℕ}
    (ht : IsRecord t) (hp : p.Prime) (hd : p ∣ t)
    (hr : IsRecord r) (hlt : r < t/p) (hval : ratio (t/p) ≤ ratio r) :
    p ∣ r := by
  by_contra hpr
  have hc := hp.coprime_iff_not_dvd.mpr hpr
  have prod : ratio (p*r) = ratio p * ratio r := by
    unfold ratio
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc]
    push_cast
    ring
  have he : p * (t/p) = t := Nat.mul_div_cancel' hd
  have hsmall : p*r < t := (Nat.mul_lt_mul_of_pos_left hlt hp.pos).trans_eq he
  have hmore := ht.2 (p*r) (Nat.mul_pos hp.pos hr.1) hsmall
  have hup := hs p (t/p) hp (Nat.zero_lt_of_lt hlt)
  rw [he] at hup
  have hpos : 0 ≤ ratio p := by unfold ratio; positivity
  rw [prod] at hmore
  exact (not_le_of_gt hmore) (hup.trans (mul_le_mul_of_nonneg_left hval hpos))

/-- Ordinary non-record quotients as in the original publication suffice.
The least competitor is a strict record, even if some ratios tie. -/
theorem fromPublished (hs : Submultiplicative) {t : ℕ}
    (ht : IsRecord t) (hlarge : 300 < t)
    (h : ∀ p : ℕ, p.Prime → p ∣ t → ¬ IsRecord (t/p)) : ¬ H2 := by
  classical
  apply fromTable ht hlarge
  intro p hp hd
  have pos : 1 ≤ t/p := Nat.div_pos (Nat.le_of_dvd ht.1 hd) hp.pos
  have bad : ∃ j : ℕ, 1 ≤ j ∧ j < t/p ∧ ratio (t/p) ≤ ratio j := by
    by_contra! hno
    exact h p hp hd ⟨pos, hno⟩
  let r := Nat.find bad
  obtain ⟨hr, hlt, hval⟩ := Nat.find_spec bad
  have rec' : IsRecord r := by
    refine ⟨hr, ?_⟩
    intro j hj hjr
    have low : ratio j < ratio (t/p) := by
      exact lt_of_not_ge (fun hu => Nat.find_min bad hjr ⟨hj, hjr.trans hlt, hu⟩)
    exact low.trans_le hval
  exact ⟨r, rec', hlt, containsPrime hs ht hp hd rec' hlt hval, hval⟩

#print axioms fromTable
#print axioms containsPrime
#print axioms fromPublished

end ParentCheck
