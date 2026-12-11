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

/-- The scan uses the integer form of the sufficient margin test. -/
theorem clearance_iff {n q D X : ℝ} (hq : 0 < q) :
    q/2+D^2/q+2*D+X/q ≤ n ↔ 0 ≤ (2*n-4*D)*q-q^2-(2*D^2+2*X) := by
  have ht : 0 < 2*q := by positivity
  have he : (q/2+D^2/q+2*D+X/q)*(2*q) =
      q^2+2*D^2+4*q*D+2*X := by
    field_simp
    ring
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_right h ht.le
    rw [he] at hh
    linarith
  · intro h
    apply le_of_mul_le_mul_right _ ht
    rw [he]
    linarith

/-- Clearing the margin's denominator gives a concave quadratic.
If two moduli pass that quadratic test, every modulus between them passes. -/
theorem clearance_interval {b c u q v : ℝ} (huq : u ≤ q) (hqv : q ≤ v)
    (hu : 0 ≤ b*u-u^2-c) (hv : 0 ≤ b*v-v^2-c) :
    0 ≤ b*q-q^2-c := by
  by_cases h : u = v
  · have he : q = u := by linarith
    rwa [he]
  have huv : 0 < v-u := by
    have := lt_of_le_of_ne (huq.trans hqv) h
    linarith
  apply nonneg_of_mul_nonneg_right _ huv
  have he : (v-u)*(b*q-q^2-c) =
      (v-q)*(b*u-u^2-c) + (q-u)*(b*v-v^2-c) + (v-u)*(q-u)*(v-q) := by
    ring
  rw [he]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hqv) hu) (mul_nonneg (sub_nonneg.mpr huq) hv))
    (mul_nonneg (mul_nonneg huv.le (sub_nonneg.mpr huq)) (sub_nonneg.mpr hqv))

#print axioms incomplete_block_lower
#print axioms incomplete_block_upper
#print axioms deletion_lower_bound
#print axioms large_modulus_margin
#print axioms clearance_iff
#print axioms clearance_interval

end A203533
