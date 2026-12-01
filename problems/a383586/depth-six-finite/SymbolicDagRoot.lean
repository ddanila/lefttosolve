import SymbolicDagBatchSound
open OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def packedRoot : AffineMemoNode := decodeAffineMemoNode 0x6a300000060152e000444aeb18283ec80d4005c001b06c48ece

theorem packedDagRootSafe
    (checked : ∀ (i : ℕ) (node : AffineMemoNode), packedDagLookup i = some node →
      affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup node = true) :
    affineSafeOn 3466 6 packedDagTarget (473, 3465) (fixedPrefixAffineAmounts 27 46 53) := by
  have present : packedDagLookup 3397 = some packedRoot := by rfl
  have safe := affineMemoNodeCheckLookup_sound 3466 packedDagTarget packedDagLookup checked 3397 packedRoot present
  have fuel : packedRoot.fuel = 6 := by rfl
  have bounds : packedRoot.bounds = (473, 3465) := by rfl
  have amounts : packedRoot.amounts = fixedPrefixAffineAmounts 27 46 53 := by
    funext i
    fin_cases i <;> rfl
  rwa [fuel, bounds, amounts] at safe

theorem packedDagObstruction
    (safe : affineSafeOn 3466 6 packedDagTarget (473, 3465) (fixedPrefixAffineAmounts 27 46 53))
    (S : ℕ) (lower : 473 ≤ S) (upper : S ≤ 3465) (member : packedDagTarget.getLsbD S = true) :
    ¬ diameterAtMost S 6 := by
  intro diameter
  let state : State := ![27, 46, 53, S - 126]
  have sum : total state = S := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt S (fixedPrefixAffineAmounts 27 46 53 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact safe S state (by omega) member
    (by change (473 : ℤ) ≤ (S : ℤ); exact_mod_cast lower)
    (by change (S : ℤ) ≤ 3465; exact_mod_cast upper)
    rep (diameter _ sum)

end OMA.S_oeis_a383586
