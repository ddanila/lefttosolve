import MovingRoots
import Horizon

/-! Limit of a sieve that only uses the degree of the pulled back equation. -/
namespace RootRange263
open Filter Finset Joint263 ReducedSeries263 Topology

variable {b u v g U : ℕ → ℕ} (o : Orbit b u v g U)
include o

theorem shortRange :
    ∀ᶠ m in atTop, ∀ k p : ℕ, p ∣ u (m+k) → 2^k < p → k < m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Horizon263.prefixSmall o 2)
  filter_upwards [eventually_gt_atTop N] with m nm k p dv large
  let i := m+k-1
  have eq : m+k = i+1 := by unfold i; omega
  rw [eq] at dv
  have up : 0 < u (i+1) := Nat.pos_of_mul_pos_right
    (show 0 < u (i+1)*U (i+1) from o.flow.hp _)
  have gp : 0 < ∏ j ∈ range (i+1), g j := prod_pos fun j _ => (o.move j).1
  have l := large.trans_le ((Nat.le_of_dvd up dv).trans (Nat.le_mul_of_pos_left _ gp))
  have a := (Nat.pow_le_pow_left l.le 2).trans_lt (hN i (by omega))
  rw [← pow_mul] at a
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp a
  omega

theorem budget :
    ∀ᶠ m in atTop, (∏ i ∈ Ico m (2*m), u i) ≤ 2^(m^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Horizon263.prefixSmall o 2)
  filter_upwards [eventually_gt_atTop N] with m nm
  have small (i : ℕ) (hi : i ∈ Ico m (2*m)) : u i ≤ 2^m := by
    obtain ⟨mi,im⟩ := mem_Ico.mp hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have gp : 0 < ∏ l ∈ range (j+1), g l := prod_pos fun l _ => (o.move l).1
    have e := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (u (j+1)) gp) 2).trans_lt
      (hN j (by omega))
    have r := e.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ m*2 by omega))
    rw [pow_mul] at r
    by_contra! no
    exact r.not_ge (Nat.pow_le_pow_left no.le 2)
  apply (prod_le_prod' small).trans
  rw [prod_const,Nat.card_Ico,show 2*m-m=m by omega,← pow_mul,pow_two m]

theorem barrier (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    ∀ᶠ m in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, ∃ k : ℕ, p ∣ u (m+k) ∧ 2^k < p) → (∏ p ∈ S, p) < v m := by
  filter_upwards [shortRange o,budget o,Horizon263.huge o lim,eventually_ge_atTop 5] with
    m range' cap big five S pr good
  have dv : (∏ p ∈ S, p)^1 ∣ ∏ i ∈ Ico m (2*m), u i := by
    apply Repayment263.pack S pr
    intro p hp
    obtain ⟨k,d,l⟩ := good p hp
    have := range' k p d l
    rw [pow_one]
    exact d.trans (dvd_prod_of_mem u (mem_Ico.mpr (by omega)))
  rw [pow_one] at dv
  have pos : 0 < ∏ i ∈ Ico m (2*m), u i := prod_pos fun i _ =>
    Nat.pos_of_mul_pos_right (show 0 < u i*U i from o.flow.hp _)
  have lt : m^2 < 2^m := by
    clear cap range' big dv pos good
    induction m,five using Nat.le_induction with
    | base => decide
    | succ i l ih => rw [pow_succ 2]; nlinarith
  exact ((Nat.le_of_dvd pos dv).trans cap).trans_lt
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) lt).trans_le big)

#print axioms shortRange
#print axioms budget
#print axioms barrier
end RootRange263
