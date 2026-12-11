import Mathlib

open scoped BigOperators

namespace A203533

/-- The imbalance from a final incomplete residue block costs
at most q/4 in the ordered opposite-pair count. -/
theorem incomplete_block_lower {q a t overlap : ℝ} (hq : 0 < q)
    (ht : 0 ≤ t) (htq : t ≤ q) (ho : 0 ≤ overlap) (hcross : 2*t-q ≤ overlap) :
    (q*a+t)^2/q-q/4 ≤ q*a^2+2*a*t+overlap := by
  have hb : t^2 ≤ q*overlap+q^2/4 := by
    by_cases h : t ≤ q/2
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ q/2+t by linarith),
        mul_nonneg hq.le ho]
    · have h' : q-t ≤ q/2 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ q/2+(q-t) by linarith),
        mul_nonneg hq.le (sub_nonneg.mpr hcross)]
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ hq).2
  nlinarith only [hb]

/-- Equal-residue pairs gain at most q/4 from the incomplete block. -/
theorem incomplete_block_upper {q a t : ℝ} (hq : 0 < q) :
    q*a^2+2*a*t+t ≤ (q*a+t)^2/q+q/4 := by
  have h : q*a^2+2*a*t+t-q/4 ≤ (q*a+t)^2/q := by
    apply (le_div_iff₀ hq).2
    nlinarith [sq_nonneg (t-q/2)]
  linarith

/-- Removing entries costs at most twice the largest original
residue count times the number of removed entries. -/
theorem deletion_lower_bound {R : Type} [Fintype R] (flip : Equiv.Perm R)
    (full deleted : R → ℝ) (cap : ℝ) (hd : ∀ r, 0 ≤ deleted r)
    (hcap : ∀ r, full r ≤ cap) :
    (∑ r, full r * full (flip r)) - 2*cap * (∑ r, deleted r) ≤
      ∑ r, (full r - deleted r) * (full (flip r) - deleted (flip r)) := by
  have hsum : (∑ r, deleted (flip r)) = ∑ r, deleted r :=
    Equiv.sum_comp flip deleted
  have hmain : ∑ r, (full r * full (flip r) - cap * deleted r -
      cap * deleted (flip r)) ≤
      ∑ r, (full r - deleted r) * (full (flip r) - deleted (flip r)) := by
    apply Finset.sum_le_sum
    intro r _
    nlinarith only [mul_le_mul_of_nonneg_right (hcap r) (hd (flip r)),
      mul_le_mul_of_nonneg_left (hcap (flip r)) (hd r),
      mul_nonneg (hd r) (hd (flip r))]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hmain
  convert hmain using 1
  ring

/-- Sufficient large-modulus margin after accounting for prime deletion
and the surviving diagonal. -/
theorem large_modulus_margin {n q D X : ℝ}
    (hmargin : q/2+D^2/q+2*D+X/q ≤ n) :
    n^2/q+q/4-n ≤ n^2/q-q/4-D^2/q-2*D-X/q := by
  linarith

#print axioms incomplete_block_lower
#print axioms incomplete_block_upper
#print axioms deletion_lower_bound
#print axioms large_modulus_margin

end A203533
