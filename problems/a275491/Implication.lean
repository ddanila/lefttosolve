import OMAStatements.S_oeis_a275491
import Mathlib

/-!
OEIS A275491 (statement credited to Sudharsan Rajendiran). The input
in transfer is the infinitude result in Damian Reda's Erdos470Paper1Answer.lean,
theorem erdos_470_ii at c598ee1d0e4e0f5975c49db808e818d5ccb89d43.
-/

namespace WeirdBelowTen

open Filter OMA.S_oeis_a275491

theorem sameWeird (n : ℕ) : Weird n ↔ Nat.Weird n := by
  unfold Weird
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨show Nat.Abundant n by unfold Nat.Abundant; omega, fun h => hn h.2⟩
  · rintro ⟨ha, hn⟩
    refine ⟨?_, fun hs => hn ⟨ha.pos, hs⟩⟩
    unfold Nat.Abundant at ha
    omega

theorem counting (S : Set ℕ) (h : S.Infinite) :
    Tendsto (fun n : ℕ => {m : ℕ | m < 10 ^ n ∧ m ∈ S}.ncard) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  obtain ⟨s, hs, hfin, hcard⟩ := h.exists_subset_ncard_eq k
  obtain ⟨B, hB⟩ := hfin.bddAbove
  filter_upwards [eventually_ge_atTop B] with n hn
  have hn' : B < 10 ^ n := calc
    B ≤ n := hn
    _ < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) _
  have sub : s ⊆ {m : ℕ | m < 10 ^ n ∧ m ∈ S} :=
    fun m hm => ⟨lt_of_le_of_lt (hB hm) hn', hs hm⟩
  exact hcard.ge.trans (Set.ncard_le_ncard sub ((Set.finite_Iio _).subset fun _ hy => hy.1))

theorem transfer
    (h : {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird}.Infinite) :
    type_of% @OMA.S_oeis_a275491.main := by
  apply counting {m | PrimitiveWeird m}
  simpa only [PrimitiveWeird, sameWeird] using h

#print axioms sameWeird
#print axioms counting
#print axioms transfer

end WeirdBelowTen
