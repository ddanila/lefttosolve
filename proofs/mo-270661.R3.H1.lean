import OMAReductions.R_mo_270661_R3
import Mathlib

/-! MO 270661. Reduce the exponents of a square multiple modulo two. -/

open OMA.S_mo_270661

theorem OMA.solution : OMA.R_mo_270661_R3.H1 := by
  intro a b ha hb
  let S := (a*b^2).factorization.support ∪ a.factorization.support
  have eq : a = ∏ p ∈ S, p ^ a.factorization p := by
    exact (Nat.prod_factorization_pow_eq_self ha.ne').symm.trans
      (Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp))
  unfold sfp
  rw [Finsupp.prod_of_support_subset _ (show (a*b^2).factorization.support ⊆ S from
    Finset.subset_union_left) _ (by simp)]
  refine dvd_trans ?_ (dvd_of_eq eq.symm)
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  apply pow_dvd_pow
  rw [Nat.factorization_mul ha.ne' (pow_ne_zero _ hb.ne'),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  omega
