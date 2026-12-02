import DepthEightLowFamily1Data

namespace OMA.S_oeis_a383586

def eightLowNodeChecked1 (i : ℕ) : Bool :=
  (eightLowLookup1 i).any (sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem everyNodeChecked (allChecked : (List.range' 0 3850).all eightLowNodeChecked1 = true) (i : ℕ) (node : AffineMemoNode)
    (present : eightLowLookup1 i = some node) :
    sevenMemoNodeCheck 22688 eightLowTarget1 eightLowLookup1 node = true := by
  have within : i < eightLowCodes1.size := by
    unfold eightLowLookup1 at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : eightLowCodes1.size = 3850 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 3850 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [eightLowNodeChecked1, present] using ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rootNode : AffineMemoNode := ((eightLowLookup1 3849).get (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem familySafe (allChecked : (List.range' 0 3850).all eightLowNodeChecked1 = true) :
    affineSafeOn 22688 8 eightLowTarget1 (4215, 22637) (fixedPrefixAffineAmounts 248 497 801) := by
  have present : eightLowLookup1 3849 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 22688 eightLowTarget1 eightLowLookup1 (everyNodeChecked allChecked) 3849 rootNode present
  have depth : rootNode.fuel = 8 := by rfl
  have bounds : rootNode.bounds = (4215, 22637) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 248 497 801 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthEightLowFamily1OfChecks
    (allChecked : (List.range' 0 3850).all eightLowNodeChecked1 = true) (n : ℕ) (lo : 4215 ≤ n) (hi : n ≤ 22637)
    (member : eightLowTarget1.getLsbD n = true) : ¬ diameterAtMost n 8 := by
  intro diameter
  let state : State := ![248, 497, 801, n - 1546]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 248 497 801 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe allChecked n state (by omega) member
    (by change (4215 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 22637; exact_mod_cast hi) rep (diameter _ sum)

set_option maxHeartbeats 0 in
theorem eightLowTarget1_bounds (n : ℕ) (member : eightLowTarget1.getLsbD n = true) :
    4215 ≤ n ∧ n ≤ 22637 := by
  have mask : eightLowTarget1 = intervalMask 22688 4215 22637 &&& eightLowTarget1 :=
    by decide +kernel
  rw [mask, BitVec.getLsbD_and, Bool.and_eq_true] at member
  obtain ⟨_, _, lo, hi⟩ := (intervalMask_bit _ _ _ _).mp member.1
  exact ⟨lo, hi⟩

end OMA.S_oeis_a383586
