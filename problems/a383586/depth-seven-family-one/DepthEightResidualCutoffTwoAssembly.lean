import DepthEightResidualCutoffTwoData

namespace OMA.S_oeis_a383586

def residualCutoffTwoNodeChecked (i : ℕ) : Bool :=
  (probeLookup i).any (sevenMemoNodeCheck 5001 probeTarget probeLookup)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem everyNodeChecked (allChecked : (List.range' 0 3334).all residualCutoffTwoNodeChecked = true) (i : ℕ) (node : AffineMemoNode)
    (present : probeLookup i = some node) :
    sevenMemoNodeCheck 5001 probeTarget probeLookup node = true := by
  have within : i < probeCodes.size := by
    unfold probeLookup at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : probeCodes.size = 3334 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 3334 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [residualCutoffTwoNodeChecked, present] using ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rootNode : AffineMemoNode := ((probeLookup 3333).get (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem familySafe (allChecked : (List.range' 0 3334).all residualCutoffTwoNodeChecked = true) :
    affineSafeOn 5001 8 probeTarget (2928, 4986) (fixedPrefixAffineAmounts 89 211 817) := by
  have present : probeLookup 3333 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 5001 probeTarget probeLookup (everyNodeChecked allChecked) 3333 rootNode present
  have depth : rootNode.fuel = 8 := by rfl
  have bounds : rootNode.bounds = (2928, 4986) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 89 211 817 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthEightResidualCutoffTwoOfChecks
    (allChecked : (List.range' 0 3334).all residualCutoffTwoNodeChecked = true) (n : ℕ) (lo : 2928 ≤ n) (hi : n ≤ 4986)
    (member : probeTarget.getLsbD n = true) : ¬ diameterAtMost n 8 := by
  intro diameter
  let state : State := ![89, 211, 817, n - 1117]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 89 211 817 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe allChecked n state (by omega) member
    (by change (2928 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 4986; exact_mod_cast hi) rep (diameter _ sum)

set_option maxHeartbeats 0 in
theorem residualCutoffTwoTargetBounds (n : ℕ) (member : probeTarget.getLsbD n = true) :
    2928 ≤ n ∧ n ≤ 4986 := by
  have mask : probeTarget = intervalMask 5001 2928 4986 &&& probeTarget :=
    by decide +kernel
  rw [mask, BitVec.getLsbD_and, Bool.and_eq_true] at member
  obtain ⟨_, _, lo, hi⟩ := (intervalMask_bit _ _ _ _).mp member.1
  exact ⟨lo, hi⟩

end OMA.S_oeis_a383586
