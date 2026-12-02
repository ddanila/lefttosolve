import DepthSevenFamily2Batch0
import DepthSevenFamily2Batch1
import DepthSevenFamily2Batch2
import DepthSevenFamily2Batch3
import DepthSevenFamily2Batch4
import DepthSevenFamily2Batch5
import DepthSevenFamily2Batch6
import DepthSevenFamily2Batch7
import DepthSevenFamily2Batch8
import DepthSevenFamily2Batch9
import DepthSevenFamily2Batch10
import DepthSevenFamily2Batch11
import DepthSevenFamily2Batch12
import DepthSevenFamily2Batch13
import DepthSevenFamily2Batch14
import DepthSevenFamily2Batch15
import DepthSevenFamily2Batch16
import DepthSevenFamily2Batch17
import DepthSevenFamily2Batch18
import DepthSevenFamily2Batch19
import DepthSevenFamily2Batch20
import DepthSevenFamily2Batch21
import DepthSevenFamily2Batch22

namespace OMA.S_oeis_a383586

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def nodeChecked (i : ℕ) : Bool :=
  (sevenLookup2 i).any (sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2)

private theorem checkedAppend (s m n : ℕ)
    (left : (List.range' s m).all nodeChecked = true)
    (right : (List.range' (s + m) n).all nodeChecked = true) :
    (List.range' s (m + n)).all nodeChecked = true := by
  simp only [← List.range'_append_1, List.all_append, left, right, Bool.and_true]

private theorem allChecked : (List.range' 0 713).all nodeChecked = true :=
  checkedAppend 0 356 357 (checkedAppend 0 176 180 (checkedAppend 0 88 88 (checkedAppend 0 44 44 (checkedAppend 0 20 24 (checkedAppend 0 8 12 (checkedAppend 0 4 4 (sevenFamily2Checked0) (sevenFamily2Checked4)) (checkedAppend 8 4 8 (sevenFamily2Checked8) (checkedAppend 12 4 4 (sevenFamily2Checked12) (sevenFamily2Checked16)))) (checkedAppend 20 12 12 (checkedAppend 20 4 8 (sevenFamily2Checked20) (checkedAppend 24 4 4 (sevenFamily2Checked24) (sevenFamily2Checked28))) (checkedAppend 32 4 8 (sevenFamily2Checked32) (checkedAppend 36 4 4 (sevenFamily2Checked36) (sevenFamily2Checked40))))) (checkedAppend 44 20 24 (checkedAppend 44 8 12 (checkedAppend 44 4 4 (sevenFamily2Checked44) (sevenFamily2Checked48)) (checkedAppend 52 4 8 (sevenFamily2Checked52) (checkedAppend 56 4 4 (sevenFamily2Checked56) (sevenFamily2Checked60)))) (checkedAppend 64 12 12 (checkedAppend 64 4 8 (sevenFamily2Checked64) (checkedAppend 68 4 4 (sevenFamily2Checked68) (sevenFamily2Checked72))) (checkedAppend 76 4 8 (sevenFamily2Checked76) (checkedAppend 80 4 4 (sevenFamily2Checked80) (sevenFamily2Checked84)))))) (checkedAppend 88 44 44 (checkedAppend 88 20 24 (checkedAppend 88 8 12 (checkedAppend 88 4 4 (sevenFamily2Checked88) (sevenFamily2Checked92)) (checkedAppend 96 4 8 (sevenFamily2Checked96) (checkedAppend 100 4 4 (sevenFamily2Checked100) (sevenFamily2Checked104)))) (checkedAppend 108 12 12 (checkedAppend 108 4 8 (sevenFamily2Checked108) (checkedAppend 112 4 4 (sevenFamily2Checked112) (sevenFamily2Checked116))) (checkedAppend 120 4 8 (sevenFamily2Checked120) (checkedAppend 124 4 4 (sevenFamily2Checked124) (sevenFamily2Checked128))))) (checkedAppend 132 20 24 (checkedAppend 132 8 12 (checkedAppend 132 4 4 (sevenFamily2Checked132) (sevenFamily2Checked136)) (checkedAppend 140 4 8 (sevenFamily2Checked140) (checkedAppend 144 4 4 (sevenFamily2Checked144) (sevenFamily2Checked148)))) (checkedAppend 152 12 12 (checkedAppend 152 4 8 (sevenFamily2Checked152) (checkedAppend 156 4 4 (sevenFamily2Checked156) (sevenFamily2Checked160))) (checkedAppend 164 4 8 (sevenFamily2Checked164) (checkedAppend 168 4 4 (sevenFamily2Checked168) (sevenFamily2Checked172))))))) (checkedAppend 176 88 92 (checkedAppend 176 44 44 (checkedAppend 176 20 24 (checkedAppend 176 8 12 (checkedAppend 176 4 4 (sevenFamily2Checked176) (sevenFamily2Checked180)) (checkedAppend 184 4 8 (sevenFamily2Checked184) (checkedAppend 188 4 4 (sevenFamily2Checked188) (sevenFamily2Checked192)))) (checkedAppend 196 12 12 (checkedAppend 196 4 8 (sevenFamily2Checked196) (checkedAppend 200 4 4 (sevenFamily2Checked200) (sevenFamily2Checked204))) (checkedAppend 208 4 8 (sevenFamily2Checked208) (checkedAppend 212 4 4 (sevenFamily2Checked212) (sevenFamily2Checked216))))) (checkedAppend 220 20 24 (checkedAppend 220 8 12 (checkedAppend 220 4 4 (sevenFamily2Checked220) (sevenFamily2Checked224)) (checkedAppend 228 4 8 (sevenFamily2Checked228) (checkedAppend 232 4 4 (sevenFamily2Checked232) (sevenFamily2Checked236)))) (checkedAppend 240 12 12 (checkedAppend 240 4 8 (sevenFamily2Checked240) (checkedAppend 244 4 4 (sevenFamily2Checked244) (sevenFamily2Checked248))) (checkedAppend 252 4 8 (sevenFamily2Checked252) (checkedAppend 256 4 4 (sevenFamily2Checked256) (sevenFamily2Checked260)))))) (checkedAppend 264 44 48 (checkedAppend 264 20 24 (checkedAppend 264 8 12 (checkedAppend 264 4 4 (sevenFamily2Checked264) (sevenFamily2Checked268)) (checkedAppend 272 4 8 (sevenFamily2Checked272) (checkedAppend 276 4 4 (sevenFamily2Checked276) (sevenFamily2Checked280)))) (checkedAppend 284 12 12 (checkedAppend 284 4 8 (sevenFamily2Checked284) (checkedAppend 288 4 4 (sevenFamily2Checked288) (sevenFamily2Checked292))) (checkedAppend 296 4 8 (sevenFamily2Checked296) (checkedAppend 300 4 4 (sevenFamily2Checked300) (sevenFamily2Checked304))))) (checkedAppend 308 24 24 (checkedAppend 308 12 12 (checkedAppend 308 4 8 (sevenFamily2Checked308) (checkedAppend 312 4 4 (sevenFamily2Checked312) (sevenFamily2Checked316))) (checkedAppend 320 4 8 (sevenFamily2Checked320) (checkedAppend 324 4 4 (sevenFamily2Checked324) (sevenFamily2Checked328)))) (checkedAppend 332 12 12 (checkedAppend 332 4 8 (sevenFamily2Checked332) (checkedAppend 336 4 4 (sevenFamily2Checked336) (sevenFamily2Checked340))) (checkedAppend 344 4 8 (sevenFamily2Checked344) (checkedAppend 348 4 4 (sevenFamily2Checked348) (sevenFamily2Checked352)))))))) (checkedAppend 356 180 177 (checkedAppend 356 88 92 (checkedAppend 356 44 44 (checkedAppend 356 20 24 (checkedAppend 356 8 12 (checkedAppend 356 4 4 (sevenFamily2Checked356) (sevenFamily2Checked360)) (checkedAppend 364 4 8 (sevenFamily2Checked364) (checkedAppend 368 4 4 (sevenFamily2Checked368) (sevenFamily2Checked372)))) (checkedAppend 376 12 12 (checkedAppend 376 4 8 (sevenFamily2Checked376) (checkedAppend 380 4 4 (sevenFamily2Checked380) (sevenFamily2Checked384))) (checkedAppend 388 4 8 (sevenFamily2Checked388) (checkedAppend 392 4 4 (sevenFamily2Checked392) (sevenFamily2Checked396))))) (checkedAppend 400 20 24 (checkedAppend 400 8 12 (checkedAppend 400 4 4 (sevenFamily2Checked400) (sevenFamily2Checked404)) (checkedAppend 408 4 8 (sevenFamily2Checked408) (checkedAppend 412 4 4 (sevenFamily2Checked412) (sevenFamily2Checked416)))) (checkedAppend 420 12 12 (checkedAppend 420 4 8 (sevenFamily2Checked420) (checkedAppend 424 4 4 (sevenFamily2Checked424) (sevenFamily2Checked428))) (checkedAppend 432 4 8 (sevenFamily2Checked432) (checkedAppend 436 4 4 (sevenFamily2Checked436) (sevenFamily2Checked440)))))) (checkedAppend 444 44 48 (checkedAppend 444 20 24 (checkedAppend 444 8 12 (checkedAppend 444 4 4 (sevenFamily2Checked444) (sevenFamily2Checked448)) (checkedAppend 452 4 8 (sevenFamily2Checked452) (checkedAppend 456 4 4 (sevenFamily2Checked456) (sevenFamily2Checked460)))) (checkedAppend 464 12 12 (checkedAppend 464 4 8 (sevenFamily2Checked464) (checkedAppend 468 4 4 (sevenFamily2Checked468) (sevenFamily2Checked472))) (checkedAppend 476 4 8 (sevenFamily2Checked476) (checkedAppend 480 4 4 (sevenFamily2Checked480) (sevenFamily2Checked484))))) (checkedAppend 488 24 24 (checkedAppend 488 12 12 (checkedAppend 488 4 8 (sevenFamily2Checked488) (checkedAppend 492 4 4 (sevenFamily2Checked492) (sevenFamily2Checked496))) (checkedAppend 500 4 8 (sevenFamily2Checked500) (checkedAppend 504 4 4 (sevenFamily2Checked504) (sevenFamily2Checked508)))) (checkedAppend 512 12 12 (checkedAppend 512 4 8 (sevenFamily2Checked512) (checkedAppend 516 4 4 (sevenFamily2Checked516) (sevenFamily2Checked520))) (checkedAppend 524 4 8 (sevenFamily2Checked524) (checkedAppend 528 4 4 (sevenFamily2Checked528) (sevenFamily2Checked532))))))) (checkedAppend 536 88 89 (checkedAppend 536 44 44 (checkedAppend 536 20 24 (checkedAppend 536 8 12 (checkedAppend 536 4 4 (sevenFamily2Checked536) (sevenFamily2Checked540)) (checkedAppend 544 4 8 (sevenFamily2Checked544) (checkedAppend 548 4 4 (sevenFamily2Checked548) (sevenFamily2Checked552)))) (checkedAppend 556 12 12 (checkedAppend 556 4 8 (sevenFamily2Checked556) (checkedAppend 560 4 4 (sevenFamily2Checked560) (sevenFamily2Checked564))) (checkedAppend 568 4 8 (sevenFamily2Checked568) (checkedAppend 572 4 4 (sevenFamily2Checked572) (sevenFamily2Checked576))))) (checkedAppend 580 20 24 (checkedAppend 580 8 12 (checkedAppend 580 4 4 (sevenFamily2Checked580) (sevenFamily2Checked584)) (checkedAppend 588 4 8 (sevenFamily2Checked588) (checkedAppend 592 4 4 (sevenFamily2Checked592) (sevenFamily2Checked596)))) (checkedAppend 600 12 12 (checkedAppend 600 4 8 (sevenFamily2Checked600) (checkedAppend 604 4 4 (sevenFamily2Checked604) (sevenFamily2Checked608))) (checkedAppend 612 4 8 (sevenFamily2Checked612) (checkedAppend 616 4 4 (sevenFamily2Checked616) (sevenFamily2Checked620)))))) (checkedAppend 624 44 45 (checkedAppend 624 20 24 (checkedAppend 624 8 12 (checkedAppend 624 4 4 (sevenFamily2Checked624) (sevenFamily2Checked628)) (checkedAppend 632 4 8 (sevenFamily2Checked632) (checkedAppend 636 4 4 (sevenFamily2Checked636) (sevenFamily2Checked640)))) (checkedAppend 644 12 12 (checkedAppend 644 4 8 (sevenFamily2Checked644) (checkedAppend 648 4 4 (sevenFamily2Checked648) (sevenFamily2Checked652))) (checkedAppend 656 4 8 (sevenFamily2Checked656) (checkedAppend 660 4 4 (sevenFamily2Checked660) (sevenFamily2Checked664))))) (checkedAppend 668 24 21 (checkedAppend 668 12 12 (checkedAppend 668 4 8 (sevenFamily2Checked668) (checkedAppend 672 4 4 (sevenFamily2Checked672) (sevenFamily2Checked676))) (checkedAppend 680 4 8 (sevenFamily2Checked680) (checkedAppend 684 4 4 (sevenFamily2Checked684) (sevenFamily2Checked688)))) (checkedAppend 692 12 9 (checkedAppend 692 4 8 (sevenFamily2Checked692) (checkedAppend 696 4 4 (sevenFamily2Checked696) (sevenFamily2Checked700))) (checkedAppend 704 4 5 (sevenFamily2Checked704) (checkedAppend 708 4 1 (sevenFamily2Checked708) (sevenFamily2Checked712))))))))

private theorem everyNodeChecked (i : ℕ) (node : AffineMemoNode)
    (present : sevenLookup2 i = some node) :
    sevenMemoNodeCheck 6804 sevenTarget2 sevenLookup2 node = true := by
  have within : i < sevenCodes2.size := by
    unfold sevenLookup2 at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : sevenCodes2.size = 713 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 713 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [nodeChecked, present] using ok

private def rootNode : AffineMemoNode := ((sevenLookup2 712).get (by decide))

private theorem familySafe :
    affineSafeOn 6804 7 sevenTarget2 (1293, 6803) (fixedPrefixAffineAmounts 16 62 291) := by
  have present : sevenLookup2 712 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 6804 sevenTarget2 sevenLookup2 everyNodeChecked 712 rootNode present
  have depth : rootNode.fuel = 7 := by rfl
  have bounds : rootNode.bounds = (1293, 6803) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 16 62 291 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

theorem depthSevenFamily2 (n : ℕ) (lo : 1293 ≤ n) (hi : n ≤ 6803)
    (member : sevenTarget2.getLsbD n = true) : ¬ diameterAtMost n 7 := by
  intro diameter
  let state : State := ![16, 62, 291, n - 369]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 16 62 291 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe n state (by omega) member
    (by change (1293 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 6803; exact_mod_cast hi) rep (diameter _ sum)

end OMA.S_oeis_a383586
