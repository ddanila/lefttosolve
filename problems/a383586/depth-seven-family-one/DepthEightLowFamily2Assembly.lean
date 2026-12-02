import DepthEightLowFamily2Data

namespace OMA.S_oeis_a383586

def eightLowNodeChecked2 (i : ℕ) : Bool :=
  (eightLowLookup2 i).any (sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem everyNodeChecked (allChecked : (List.range' 0 3611).all eightLowNodeChecked2 = true) (i : ℕ) (node : AffineMemoNode)
    (present : eightLowLookup2 i = some node) :
    sevenMemoNodeCheck 22688 eightLowTarget2 eightLowLookup2 node = true := by
  have within : i < eightLowCodes2.size := by
    unfold eightLowLookup2 at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : eightLowCodes2.size = 3611 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 3611 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [eightLowNodeChecked2, present] using ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rootNode : AffineMemoNode := ((eightLowLookup2 3610).get (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem familySafe (allChecked : (List.range' 0 3611).all eightLowNodeChecked2 = true) :
    affineSafeOn 22688 8 eightLowTarget2 (4905, 21857) (fixedPrefixAffineAmounts 344 380 911) := by
  have present : eightLowLookup2 3610 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 22688 eightLowTarget2 eightLowLookup2 (everyNodeChecked allChecked) 3610 rootNode present
  have depth : rootNode.fuel = 8 := by rfl
  have bounds : rootNode.bounds = (4905, 21857) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 344 380 911 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthEightLowFamily2OfChecks
    (allChecked : (List.range' 0 3611).all eightLowNodeChecked2 = true) (n : ℕ) (lo : 4905 ≤ n) (hi : n ≤ 21857)
    (member : eightLowTarget2.getLsbD n = true) : ¬ diameterAtMost n 8 := by
  intro diameter
  let state : State := ![344, 380, 911, n - 1635]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 344 380 911 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe allChecked n state (by omega) member
    (by change (4905 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 21857; exact_mod_cast hi) rep (diameter _ sum)

set_option maxHeartbeats 0 in
theorem eightLowTarget2_bounds (n : ℕ) (member : eightLowTarget2.getLsbD n = true) :
    4905 ≤ n ∧ n ≤ 21857 := by
  have mask : eightLowTarget2 = intervalMask 22688 4905 21857 &&& eightLowTarget2 :=
    by decide +kernel
  rw [mask, BitVec.getLsbD_and, Bool.and_eq_true] at member
  obtain ⟨_, _, lo, hi⟩ := (intervalMask_bit _ _ _ _).mp member.1
  exact ⟨lo, hi⟩

end OMA.S_oeis_a383586
