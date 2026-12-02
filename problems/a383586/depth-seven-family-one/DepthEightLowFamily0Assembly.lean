import DepthEightLowFamily0Data

namespace OMA.S_oeis_a383586

def eightLowNodeChecked0 (i : ℕ) : Bool :=
  (eightLowLookup0 i).any (sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem everyNodeChecked (allChecked : (List.range' 0 4259).all eightLowNodeChecked0 = true) (i : ℕ) (node : AffineMemoNode)
    (present : eightLowLookup0 i = some node) :
    sevenMemoNodeCheck 22688 eightLowTarget0 eightLowLookup0 node = true := by
  have within : i < eightLowCodes0.size := by
    unfold eightLowLookup0 at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : eightLowCodes0.size = 4259 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 4259 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [eightLowNodeChecked0, present] using ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def rootNode : AffineMemoNode := ((eightLowLookup0 4258).get (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem familySafe (allChecked : (List.range' 0 4259).all eightLowNodeChecked0 = true) :
    affineSafeOn 22688 8 eightLowTarget0 (4967, 22681) (fixedPrefixAffineAmounts 607 615 641) := by
  have present : eightLowLookup0 4258 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 22688 eightLowTarget0 eightLowLookup0 (everyNodeChecked allChecked) 4258 rootNode present
  have depth : rootNode.fuel = 8 := by rfl
  have bounds : rootNode.bounds = (4967, 22681) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 607 615 641 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem depthEightLowFamily0OfChecks
    (allChecked : (List.range' 0 4259).all eightLowNodeChecked0 = true) (n : ℕ) (lo : 4967 ≤ n) (hi : n ≤ 22681)
    (member : eightLowTarget0.getLsbD n = true) : ¬ diameterAtMost n 8 := by
  intro diameter
  let state : State := ![607, 615, 641, n - 1863]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 607 615 641 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe allChecked n state (by omega) member
    (by change (4967 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 22681; exact_mod_cast hi) rep (diameter _ sum)

set_option maxHeartbeats 0 in
theorem eightLowTarget0_bounds (n : ℕ) (member : eightLowTarget0.getLsbD n = true) :
    4967 ≤ n ∧ n ≤ 22681 := by
  have mask : eightLowTarget0 = intervalMask 22688 4967 22681 &&& eightLowTarget0 :=
    by decide +kernel
  rw [mask, BitVec.getLsbD_and, Bool.and_eq_true] at member
  obtain ⟨_, _, lo, hi⟩ := (intervalMask_bit _ _ _ _).mp member.1
  exact ⟨lo, hi⟩

end OMA.S_oeis_a383586
