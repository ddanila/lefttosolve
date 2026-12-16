import OMAReductions.R_oeis_a350072_R1_H2_R2
import SupportFloor

namespace SupportFloor
open Finset OMA.S_oeis_a350072 OMA.R_oeis_a350072_R1 OMA.R_oeis_a350072_R1_H2_R2

-- Telescope up to the second successor, keeping the minimum as a parameter.
lemma telescopeFrom (L : ℕ) (S : Finset ℕ) (Q : ℕ) (hQ : L ≤ Q)
    (facts : ∀ p ∈ S, L ≤ p ∧ p.Prime ∧ nextPrime p ≤ Q) :
    L^2 * (∏ p ∈ S, nextPrime p ^ 2) ≤ Q^2 * ∏ p ∈ S, (p^2+p+1) := by
  induction S using Finset.induction_on_max generalizing Q with
  | empty => simpa using Nat.pow_le_pow_left hQ 2
  | insert p S top ih =>
    obtain ⟨hp,pr,ub⟩ := facts p (mem_insert_self ..)
    have h := ih p hp (fun v hv => ⟨(facts v (mem_insert_of_mem hv)).1,
      (facts v (mem_insert_of_mem hv)).2.1,next_le (top v hv) pr⟩)
    have ne : p ∉ S := fun he => (top p he).false
    rw [prod_insert ne, prod_insert ne, mul_left_comm, ← mul_assoc (Q^2)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ub 2) (h.trans
      (Nat.mul_le_mul_right _ (show p^2 ≤ (p^2+p+1) by omega))) |>.trans_eq (by ring)

theorem largeSuccessor (S : Finset ℕ) (hs : 2 ≤ S.card) (pr : ∀ p ∈ S, p.Prime)
    (div : (∏ p ∈ S, (p^2+p+1)) ∣ ∏ p ∈ S, nextPrime p ^ 2) :
    ∃ M ∈ S, (∀ p ∈ S, p ≤ M) ∧ 11262736 ≤ nextPrime M := by
  have closed (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : r.Prime) (d : r ∣ p^2+p+1) :
      ∃ u ∈ S, nextPrime u = r := by
    have h := (d.trans (dvd_prod_of_mem (fun v => v^2+v+1) hp)).trans div
    obtain ⟨v,hv,dv⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    exact ⟨v,hv,((Nat.prime_dvd_prime_iff_eq hr (next_spec v).2).mp
      (hr.dvd_of_dvd_pow dv)).symm⟩
  have res := OMA.R_oeis_a350072_R1.squarefree_residues S pr div
  have lo := minimum S pr div
  have ne : S.Nonempty := card_pos.mp (by omega)
  let M := S.max' ne
  have hM : M ∈ S := max'_mem _ _
  have top (p : ℕ) (hp : p ∈ S) : p ≤ M := le_max' S p hp
  have nn : (S.erase M).Nonempty := card_pos.mp (by rw [card_erase_of_mem hM]; omega)
  let u := (S.erase M).max' nn
  have hu : u ∈ S.erase M := max'_mem _ _
  obtain ⟨neM,hsu⟩ := mem_erase.mp hu
  have second (p : ℕ) (hp : p ∈ S) (lt : p < M) : p ≤ u :=
    le_max' _ p (mem_erase.mpr ⟨lt.ne,hp⟩)
  obtain ⟨bound,_,low⟩ := gap S hM top (fun p hp => ⟨le_trans (by decide : 17 ≤ 839) (lo p hp),pr p hp,res p hp⟩)
    closed div u hsu ((top u hsu).lt_of_ne neM) second
  refine ⟨M,hM,top,?_⟩
  let Q := nextPrime M
  let q := nextPrime u
  let T := S.erase M
  obtain ⟨uq,qp⟩ := next_spec u
  have tel := telescopeFrom 839 T q ((lo u hsu).trans uq.le) fun p hp => by
    obtain ⟨ne',mem⟩ := mem_erase.mp hp
    have le := second p mem ((top p mem).lt_of_ne ne')
    exact ⟨lo p mem,pr p mem,next_le (le.trans_lt uq) qp⟩
  have pos : 0 < ∏ p ∈ T, (p^2+p+1) := prod_pos fun p _ => Nat.succ_pos _
  rw [← mul_prod_erase _ (fun x : ℕ => x^2+x+1) hM,
      ← mul_prod_erase _ (fun p => nextPrime p ^ 2) hM] at low
  have mid : 839^2 * (M^2+M+1) * Q ≤ Q^2 * q^2 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 839^2 * (Q * ((M^2+M+1) * ∏ p ∈ T, (p^2+p+1))) := by ring
      _ ≤ 839^2 * (Q^2 * ∏ p ∈ T, nextPrime p ^ 2) := Nat.mul_le_mul_left _ low
      _ = Q^2 * (839^2 * ∏ p ∈ T, nextPrime p ^ 2) := by ring
      _ ≤ Q^2 * (q^2 * ∏ p ∈ T, (p^2+p+1)) := Nat.mul_le_mul_left _ tel
      _ = _ := by ring
  have lb : (4*q)^2 ≤ M^2+M+1 := (Nat.pow_le_pow_left bound 2).trans (by omega)
  have il := (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (839^2) lb)).trans mid
  have hQ : 0 < Q := (next_spec M).2.pos
  have hq : 0 < q := qp.pos
  change 11262736 ≤ Q
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q*q^2 by positivity)
  nlinarith only [il]

end SupportFloor

#print axioms SupportFloor.largeSuccessor
