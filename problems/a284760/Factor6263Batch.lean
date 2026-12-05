import ExceptionalPrimeBound
import PrimeBatch6262
-- Generate with generate_batch_bernoulli_certificate.py 6260 OUTPUT/BatchCofactors2508089_2520613.lean 2508089 2520613.
import BatchCofactors2508089_2520613

namespace OMA.A284760

open Finset

set_option maxRecDepth 8192 in
/-- The first shared Bernoulli certificate advances the checked
cofactor cutoff to the next prime in the surviving class. -/
theorem not_quartic_zero_of_composite_with_6263_lt_2539399_mul (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 2539399) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hsmall : n < 6263 * 2508089
  · exact not_quartic_zero_of_composite_with_6263_lt_2508089_mul n hn ho hcomp hp hsmall
  intro hz
  have hlarge (s : ℕ) (hs : s.Prime) (hsn : s ∣ n) (_ : s ≠ 6263) : 6263 ≤ s :=
    prime_dvd_ge_6263_of_quartic_zero n s hn ho hs hsn hz
  obtain ⟨q, hqprime, hqlo, _, heq, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 6263 hn ho hcomp hp
      (hbound.trans_le (by decide)) hlarge hz
  have hqgt : 6263 < q := by
    by_contra! h
    obtain rfl : q = 6263 := by omega
    exact (by decide : ¬ 6263 ≡ 3289 [MOD 6262]) hqclass
  have hqhi : q < 2539399 := (Nat.mul_lt_mul_left (by decide : 0 < 6263)).mp (heq ▸ hbound)
  have hqlow : 2508089 ≤ q := by
    by_contra! h
    exact hsmall (heq.symm ▸ Nat.mul_lt_mul_of_pos_left h (by decide))
  have hqform : 3289 + 6262 * (q / 6262) = q := by
    rw [← (show q % 6262 = 3289 from hqclass)]
    exact Nat.mod_add_div q 6262
  have hcover : ∀ i : Fin 5, (3289 + 6262 * (400 + i.val)).Prime →
      (3289 + 6262 * (400 + i.val)) ∣ BatchCofactors2508089_2520613.M := by
    intro i
    fin_cases i <;> norm_num [BatchCofactors2508089_2520613.M]
  let i : Fin 5 := ⟨q / 6262 - 400, by omega⟩
  have hi : 3289 + 6262 * (400 + i.val) = q := by
    dsimp [i]
    rw [show 400 + (q / 6262 - 400) = q / 6262 by omega, hqform]
  have hqM : q ∣ BatchCofactors2508089_2520613.M :=
    hi ▸ hcover i (hi.symm ▸ hqprime)
  let : Fact q.Prime := ⟨hqprime⟩
  exact BatchCofactors2508089_2520613.excluded q hqM (by omega)
    (cofactor_bernoulli_num_dvd_of_quartic_zero 6263 q (by decide) hqprime hqgt (by decide)
      (heq ▸ hz))

end OMA.A284760
