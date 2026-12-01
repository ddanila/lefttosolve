import DepthSevenFamily1Batch0
import DepthSevenFamily1Batch1
import DepthSevenFamily1Batch2
import DepthSevenFamily1Batch3
import DepthSevenFamily1Batch4
import DepthSevenFamily1Batch5
import DepthSevenFamily1Batch6
import DepthSevenFamily1Batch7
import DepthSevenFamily1Batch8
import DepthSevenFamily1Batch9
import DepthSevenFamily1Batch10
import DepthSevenFamily1Batch11
import DepthSevenFamily1Batch12
import DepthSevenFamily1Batch13
import DepthSevenFamily1Batch14
import DepthSevenFamily1Batch15
import DepthSevenFamily1Batch16
import DepthSevenFamily1Batch17
import DepthSevenFamily1Batch18
import DepthSevenFamily1Batch19
import DepthSevenFamily1Batch20
import DepthSevenFamily1Batch21
import DepthSevenFamily1Batch22
import DepthSevenFamily1Batch23
import DepthSevenFamily1Batch24
import DepthSevenFamily1Batch25
import DepthSevenFamily1Batch26
import DepthSevenFamily1Batch27

namespace OMA.S_oeis_a383586

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def nodeChecked (i : ℕ) : Bool :=
  (sevenLookup1 i).any (sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1)

private theorem checkedAppend (s m n : ℕ)
    (left : (List.range' s m).all nodeChecked = true)
    (right : (List.range' (s + m) n).all nodeChecked = true) :
    (List.range' s (m + n)).all nodeChecked = true := by
  simp only [← List.range'_append_1, List.all_append, left, right, Bool.and_true]

private theorem allChecked : (List.range' 0 884).all nodeChecked = true :=
  checkedAppend 0 440 444 (checkedAppend 0 220 220 (checkedAppend 0 108 112 (checkedAppend 0 52 56 (checkedAppend 0 24 28 (checkedAppend 0 12 12 (checkedAppend 0 4 8 (sevenFamily1Checked0) (checkedAppend 4 4 4 (sevenFamily1Checked4) (sevenFamily1Checked8))) (checkedAppend 12 4 8 (sevenFamily1Checked12) (checkedAppend 16 4 4 (sevenFamily1Checked16) (sevenFamily1Checked20)))) (checkedAppend 24 12 16 (checkedAppend 24 4 8 (sevenFamily1Checked24) (checkedAppend 28 4 4 (sevenFamily1Checked28) (sevenFamily1Checked32))) (checkedAppend 36 8 8 (checkedAppend 36 4 4 (sevenFamily1Checked36) (sevenFamily1Checked40)) (checkedAppend 44 4 4 (sevenFamily1Checked44) (sevenFamily1Checked48))))) (checkedAppend 52 28 28 (checkedAppend 52 12 16 (checkedAppend 52 4 8 (sevenFamily1Checked52) (checkedAppend 56 4 4 (sevenFamily1Checked56) (sevenFamily1Checked60))) (checkedAppend 64 8 8 (checkedAppend 64 4 4 (sevenFamily1Checked64) (sevenFamily1Checked68)) (checkedAppend 72 4 4 (sevenFamily1Checked72) (sevenFamily1Checked76)))) (checkedAppend 80 12 16 (checkedAppend 80 4 8 (sevenFamily1Checked80) (checkedAppend 84 4 4 (sevenFamily1Checked84) (sevenFamily1Checked88))) (checkedAppend 92 8 8 (checkedAppend 92 4 4 (sevenFamily1Checked92) (sevenFamily1Checked96)) (checkedAppend 100 4 4 (sevenFamily1Checked100) (sevenFamily1Checked104)))))) (checkedAppend 108 56 56 (checkedAppend 108 28 28 (checkedAppend 108 12 16 (checkedAppend 108 4 8 (sevenFamily1Checked108) (checkedAppend 112 4 4 (sevenFamily1Checked112) (sevenFamily1Checked116))) (checkedAppend 120 8 8 (checkedAppend 120 4 4 (sevenFamily1Checked120) (sevenFamily1Checked124)) (checkedAppend 128 4 4 (sevenFamily1Checked128) (sevenFamily1Checked132)))) (checkedAppend 136 12 16 (checkedAppend 136 4 8 (sevenFamily1Checked136) (checkedAppend 140 4 4 (sevenFamily1Checked140) (sevenFamily1Checked144))) (checkedAppend 148 8 8 (checkedAppend 148 4 4 (sevenFamily1Checked148) (sevenFamily1Checked152)) (checkedAppend 156 4 4 (sevenFamily1Checked156) (sevenFamily1Checked160))))) (checkedAppend 164 28 28 (checkedAppend 164 12 16 (checkedAppend 164 4 8 (sevenFamily1Checked164) (checkedAppend 168 4 4 (sevenFamily1Checked168) (sevenFamily1Checked172))) (checkedAppend 176 8 8 (checkedAppend 176 4 4 (sevenFamily1Checked176) (sevenFamily1Checked180)) (checkedAppend 184 4 4 (sevenFamily1Checked184) (sevenFamily1Checked188)))) (checkedAppend 192 12 16 (checkedAppend 192 4 8 (sevenFamily1Checked192) (checkedAppend 196 4 4 (sevenFamily1Checked196) (sevenFamily1Checked200))) (checkedAppend 204 8 8 (checkedAppend 204 4 4 (sevenFamily1Checked204) (sevenFamily1Checked208)) (checkedAppend 212 4 4 (sevenFamily1Checked212) (sevenFamily1Checked216))))))) (checkedAppend 220 108 112 (checkedAppend 220 52 56 (checkedAppend 220 24 28 (checkedAppend 220 12 12 (checkedAppend 220 4 8 (sevenFamily1Checked220) (checkedAppend 224 4 4 (sevenFamily1Checked224) (sevenFamily1Checked228))) (checkedAppend 232 4 8 (sevenFamily1Checked232) (checkedAppend 236 4 4 (sevenFamily1Checked236) (sevenFamily1Checked240)))) (checkedAppend 244 12 16 (checkedAppend 244 4 8 (sevenFamily1Checked244) (checkedAppend 248 4 4 (sevenFamily1Checked248) (sevenFamily1Checked252))) (checkedAppend 256 8 8 (checkedAppend 256 4 4 (sevenFamily1Checked256) (sevenFamily1Checked260)) (checkedAppend 264 4 4 (sevenFamily1Checked264) (sevenFamily1Checked268))))) (checkedAppend 272 28 28 (checkedAppend 272 12 16 (checkedAppend 272 4 8 (sevenFamily1Checked272) (checkedAppend 276 4 4 (sevenFamily1Checked276) (sevenFamily1Checked280))) (checkedAppend 284 8 8 (checkedAppend 284 4 4 (sevenFamily1Checked284) (sevenFamily1Checked288)) (checkedAppend 292 4 4 (sevenFamily1Checked292) (sevenFamily1Checked296)))) (checkedAppend 300 12 16 (checkedAppend 300 4 8 (sevenFamily1Checked300) (checkedAppend 304 4 4 (sevenFamily1Checked304) (sevenFamily1Checked308))) (checkedAppend 312 8 8 (checkedAppend 312 4 4 (sevenFamily1Checked312) (sevenFamily1Checked316)) (checkedAppend 320 4 4 (sevenFamily1Checked320) (sevenFamily1Checked324)))))) (checkedAppend 328 56 56 (checkedAppend 328 28 28 (checkedAppend 328 12 16 (checkedAppend 328 4 8 (sevenFamily1Checked328) (checkedAppend 332 4 4 (sevenFamily1Checked332) (sevenFamily1Checked336))) (checkedAppend 340 8 8 (checkedAppend 340 4 4 (sevenFamily1Checked340) (sevenFamily1Checked344)) (checkedAppend 348 4 4 (sevenFamily1Checked348) (sevenFamily1Checked352)))) (checkedAppend 356 12 16 (checkedAppend 356 4 8 (sevenFamily1Checked356) (checkedAppend 360 4 4 (sevenFamily1Checked360) (sevenFamily1Checked364))) (checkedAppend 368 8 8 (checkedAppend 368 4 4 (sevenFamily1Checked368) (sevenFamily1Checked372)) (checkedAppend 376 4 4 (sevenFamily1Checked376) (sevenFamily1Checked380))))) (checkedAppend 384 28 28 (checkedAppend 384 12 16 (checkedAppend 384 4 8 (sevenFamily1Checked384) (checkedAppend 388 4 4 (sevenFamily1Checked388) (sevenFamily1Checked392))) (checkedAppend 396 8 8 (checkedAppend 396 4 4 (sevenFamily1Checked396) (sevenFamily1Checked400)) (checkedAppend 404 4 4 (sevenFamily1Checked404) (sevenFamily1Checked408)))) (checkedAppend 412 12 16 (checkedAppend 412 4 8 (sevenFamily1Checked412) (checkedAppend 416 4 4 (sevenFamily1Checked416) (sevenFamily1Checked420))) (checkedAppend 424 8 8 (checkedAppend 424 4 4 (sevenFamily1Checked424) (sevenFamily1Checked428)) (checkedAppend 432 4 4 (sevenFamily1Checked432) (sevenFamily1Checked436)))))))) (checkedAppend 440 220 224 (checkedAppend 440 108 112 (checkedAppend 440 52 56 (checkedAppend 440 24 28 (checkedAppend 440 12 12 (checkedAppend 440 4 8 (sevenFamily1Checked440) (checkedAppend 444 4 4 (sevenFamily1Checked444) (sevenFamily1Checked448))) (checkedAppend 452 4 8 (sevenFamily1Checked452) (checkedAppend 456 4 4 (sevenFamily1Checked456) (sevenFamily1Checked460)))) (checkedAppend 464 12 16 (checkedAppend 464 4 8 (sevenFamily1Checked464) (checkedAppend 468 4 4 (sevenFamily1Checked468) (sevenFamily1Checked472))) (checkedAppend 476 8 8 (checkedAppend 476 4 4 (sevenFamily1Checked476) (sevenFamily1Checked480)) (checkedAppend 484 4 4 (sevenFamily1Checked484) (sevenFamily1Checked488))))) (checkedAppend 492 28 28 (checkedAppend 492 12 16 (checkedAppend 492 4 8 (sevenFamily1Checked492) (checkedAppend 496 4 4 (sevenFamily1Checked496) (sevenFamily1Checked500))) (checkedAppend 504 8 8 (checkedAppend 504 4 4 (sevenFamily1Checked504) (sevenFamily1Checked508)) (checkedAppend 512 4 4 (sevenFamily1Checked512) (sevenFamily1Checked516)))) (checkedAppend 520 12 16 (checkedAppend 520 4 8 (sevenFamily1Checked520) (checkedAppend 524 4 4 (sevenFamily1Checked524) (sevenFamily1Checked528))) (checkedAppend 532 8 8 (checkedAppend 532 4 4 (sevenFamily1Checked532) (sevenFamily1Checked536)) (checkedAppend 540 4 4 (sevenFamily1Checked540) (sevenFamily1Checked544)))))) (checkedAppend 548 56 56 (checkedAppend 548 28 28 (checkedAppend 548 12 16 (checkedAppend 548 4 8 (sevenFamily1Checked548) (checkedAppend 552 4 4 (sevenFamily1Checked552) (sevenFamily1Checked556))) (checkedAppend 560 8 8 (checkedAppend 560 4 4 (sevenFamily1Checked560) (sevenFamily1Checked564)) (checkedAppend 568 4 4 (sevenFamily1Checked568) (sevenFamily1Checked572)))) (checkedAppend 576 12 16 (checkedAppend 576 4 8 (sevenFamily1Checked576) (checkedAppend 580 4 4 (sevenFamily1Checked580) (sevenFamily1Checked584))) (checkedAppend 588 8 8 (checkedAppend 588 4 4 (sevenFamily1Checked588) (sevenFamily1Checked592)) (checkedAppend 596 4 4 (sevenFamily1Checked596) (sevenFamily1Checked600))))) (checkedAppend 604 28 28 (checkedAppend 604 12 16 (checkedAppend 604 4 8 (sevenFamily1Checked604) (checkedAppend 608 4 4 (sevenFamily1Checked608) (sevenFamily1Checked612))) (checkedAppend 616 8 8 (checkedAppend 616 4 4 (sevenFamily1Checked616) (sevenFamily1Checked620)) (checkedAppend 624 4 4 (sevenFamily1Checked624) (sevenFamily1Checked628)))) (checkedAppend 632 12 16 (checkedAppend 632 4 8 (sevenFamily1Checked632) (checkedAppend 636 4 4 (sevenFamily1Checked636) (sevenFamily1Checked640))) (checkedAppend 644 8 8 (checkedAppend 644 4 4 (sevenFamily1Checked644) (sevenFamily1Checked648)) (checkedAppend 652 4 4 (sevenFamily1Checked652) (sevenFamily1Checked656))))))) (checkedAppend 660 112 112 (checkedAppend 660 56 56 (checkedAppend 660 28 28 (checkedAppend 660 12 16 (checkedAppend 660 4 8 (sevenFamily1Checked660) (checkedAppend 664 4 4 (sevenFamily1Checked664) (sevenFamily1Checked668))) (checkedAppend 672 8 8 (checkedAppend 672 4 4 (sevenFamily1Checked672) (sevenFamily1Checked676)) (checkedAppend 680 4 4 (sevenFamily1Checked680) (sevenFamily1Checked684)))) (checkedAppend 688 12 16 (checkedAppend 688 4 8 (sevenFamily1Checked688) (checkedAppend 692 4 4 (sevenFamily1Checked692) (sevenFamily1Checked696))) (checkedAppend 700 8 8 (checkedAppend 700 4 4 (sevenFamily1Checked700) (sevenFamily1Checked704)) (checkedAppend 708 4 4 (sevenFamily1Checked708) (sevenFamily1Checked712))))) (checkedAppend 716 28 28 (checkedAppend 716 12 16 (checkedAppend 716 4 8 (sevenFamily1Checked716) (checkedAppend 720 4 4 (sevenFamily1Checked720) (sevenFamily1Checked724))) (checkedAppend 728 8 8 (checkedAppend 728 4 4 (sevenFamily1Checked728) (sevenFamily1Checked732)) (checkedAppend 736 4 4 (sevenFamily1Checked736) (sevenFamily1Checked740)))) (checkedAppend 744 12 16 (checkedAppend 744 4 8 (sevenFamily1Checked744) (checkedAppend 748 4 4 (sevenFamily1Checked748) (sevenFamily1Checked752))) (checkedAppend 756 8 8 (checkedAppend 756 4 4 (sevenFamily1Checked756) (sevenFamily1Checked760)) (checkedAppend 764 4 4 (sevenFamily1Checked764) (sevenFamily1Checked768)))))) (checkedAppend 772 56 56 (checkedAppend 772 28 28 (checkedAppend 772 12 16 (checkedAppend 772 4 8 (sevenFamily1Checked772) (checkedAppend 776 4 4 (sevenFamily1Checked776) (sevenFamily1Checked780))) (checkedAppend 784 8 8 (checkedAppend 784 4 4 (sevenFamily1Checked784) (sevenFamily1Checked788)) (checkedAppend 792 4 4 (sevenFamily1Checked792) (sevenFamily1Checked796)))) (checkedAppend 800 12 16 (checkedAppend 800 4 8 (sevenFamily1Checked800) (checkedAppend 804 4 4 (sevenFamily1Checked804) (sevenFamily1Checked808))) (checkedAppend 812 8 8 (checkedAppend 812 4 4 (sevenFamily1Checked812) (sevenFamily1Checked816)) (checkedAppend 820 4 4 (sevenFamily1Checked820) (sevenFamily1Checked824))))) (checkedAppend 828 28 28 (checkedAppend 828 12 16 (checkedAppend 828 4 8 (sevenFamily1Checked828) (checkedAppend 832 4 4 (sevenFamily1Checked832) (sevenFamily1Checked836))) (checkedAppend 840 8 8 (checkedAppend 840 4 4 (sevenFamily1Checked840) (sevenFamily1Checked844)) (checkedAppend 848 4 4 (sevenFamily1Checked848) (sevenFamily1Checked852)))) (checkedAppend 856 12 16 (checkedAppend 856 4 8 (sevenFamily1Checked856) (checkedAppend 860 4 4 (sevenFamily1Checked860) (sevenFamily1Checked864))) (checkedAppend 868 8 8 (checkedAppend 868 4 4 (sevenFamily1Checked868) (sevenFamily1Checked872)) (checkedAppend 876 4 4 (sevenFamily1Checked876) (sevenFamily1Checked880))))))))

private theorem everyNodeChecked (i : ℕ) (node : AffineMemoNode)
    (present : sevenLookup1 i = some node) :
    sevenMemoNodeCheck 24660 sevenTarget1 sevenLookup1 node = true := by
  have within : i < sevenCodes1.size := by
    unfold sevenLookup1 at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : sevenCodes1.size = 884 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 884 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [nodeChecked, present] using ok

private def rootNode : AffineMemoNode := ((sevenLookup1 883).get (by decide))

private theorem familySafe :
    affineSafeOn 24660 7 sevenTarget1 (1617, 24659) (fixedPrefixAffineAmounts 147 228 268) := by
  have present : sevenLookup1 883 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 24660 sevenTarget1 sevenLookup1 everyNodeChecked 883 rootNode present
  have depth : rootNode.fuel = 7 := by rfl
  have bounds : rootNode.bounds = (1617, 24659) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 147 228 268 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

theorem depthSevenFamily1 (n : ℕ) (lo : 1617 ≤ n) (hi : n ≤ 24659)
    (member : sevenTarget1.getLsbD n = true) : ¬ diameterAtMost n 7 := by
  intro diameter
  let state : State := ![147, 228, 268, n - 643]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 147 228 268 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe n state (by omega) member
    (by change (1617 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 24659; exact_mod_cast hi) rep (diameter _ sum)

end OMA.S_oeis_a383586
