import DepthSevenFamily0Batch0
import DepthSevenFamily0Batch1
import DepthSevenFamily0Batch2
import DepthSevenFamily0Batch3
import DepthSevenFamily0Batch4
import DepthSevenFamily0Batch5
import DepthSevenFamily0Batch6
import DepthSevenFamily0Batch7
import DepthSevenFamily0Batch8
import DepthSevenFamily0Batch9
import DepthSevenFamily0Batch10
import DepthSevenFamily0Batch11
import DepthSevenFamily0Batch12
import DepthSevenFamily0Batch13
import DepthSevenFamily0Batch14
import DepthSevenFamily0Batch15
import DepthSevenFamily0Batch16
import DepthSevenFamily0Batch17
import DepthSevenFamily0Batch18
import DepthSevenFamily0Batch19
import DepthSevenFamily0Batch20
import DepthSevenFamily0Batch21
import DepthSevenFamily0Batch22
import DepthSevenFamily0Batch23
import DepthSevenFamily0Batch24

namespace OMA.S_oeis_a383586

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def nodeChecked (i : ℕ) : Bool :=
  (sevenLookup i).any (sevenMemoNodeCheck 24660 sevenTarget sevenLookup)

private theorem checkedAppend (s m n : ℕ)
    (left : (List.range' s m).all nodeChecked = true)
    (right : (List.range' (s + m) n).all nodeChecked = true) :
    (List.range' s (m + n)).all nodeChecked = true := by
  simp only [← List.range'_append_1, List.all_append, left, right, Bool.and_true]

private theorem allChecked : (List.range' 0 800).all nodeChecked = true :=
  checkedAppend 0 400 400 (checkedAppend 0 200 200 (checkedAppend 0 100 100 (checkedAppend 0 48 52 (checkedAppend 0 24 24 (checkedAppend 0 12 12 (checkedAppend 0 4 8 (sevenChecked0) (checkedAppend 4 4 4 (sevenChecked4) (sevenChecked8))) (checkedAppend 12 4 8 (sevenChecked12) (checkedAppend 16 4 4 (sevenChecked16) (sevenChecked20)))) (checkedAppend 24 12 12 (checkedAppend 24 4 8 (sevenChecked24) (checkedAppend 28 4 4 (sevenChecked28) (sevenChecked32))) (checkedAppend 36 4 8 (sevenChecked36) (checkedAppend 40 4 4 (sevenChecked40) (sevenChecked44))))) (checkedAppend 48 24 28 (checkedAppend 48 12 12 (checkedAppend 48 4 8 (sevenChecked48) (checkedAppend 52 4 4 (sevenChecked52) (sevenChecked56))) (checkedAppend 60 4 8 (sevenChecked60) (checkedAppend 64 4 4 (sevenChecked64) (sevenChecked68)))) (checkedAppend 72 12 16 (checkedAppend 72 4 8 (sevenChecked72) (checkedAppend 76 4 4 (sevenChecked76) (sevenChecked80))) (checkedAppend 84 8 8 (checkedAppend 84 4 4 (sevenChecked84) (sevenChecked88)) (checkedAppend 92 4 4 (sevenChecked92) (sevenChecked96)))))) (checkedAppend 100 48 52 (checkedAppend 100 24 24 (checkedAppend 100 12 12 (checkedAppend 100 4 8 (sevenChecked100) (checkedAppend 104 4 4 (sevenChecked104) (sevenChecked108))) (checkedAppend 112 4 8 (sevenChecked112) (checkedAppend 116 4 4 (sevenChecked116) (sevenChecked120)))) (checkedAppend 124 12 12 (checkedAppend 124 4 8 (sevenChecked124) (checkedAppend 128 4 4 (sevenChecked128) (sevenChecked132))) (checkedAppend 136 4 8 (sevenChecked136) (checkedAppend 140 4 4 (sevenChecked140) (sevenChecked144))))) (checkedAppend 148 24 28 (checkedAppend 148 12 12 (checkedAppend 148 4 8 (sevenChecked148) (checkedAppend 152 4 4 (sevenChecked152) (sevenChecked156))) (checkedAppend 160 4 8 (sevenChecked160) (checkedAppend 164 4 4 (sevenChecked164) (sevenChecked168)))) (checkedAppend 172 12 16 (checkedAppend 172 4 8 (sevenChecked172) (checkedAppend 176 4 4 (sevenChecked176) (sevenChecked180))) (checkedAppend 184 8 8 (checkedAppend 184 4 4 (sevenChecked184) (sevenChecked188)) (checkedAppend 192 4 4 (sevenChecked192) (sevenChecked196))))))) (checkedAppend 200 100 100 (checkedAppend 200 48 52 (checkedAppend 200 24 24 (checkedAppend 200 12 12 (checkedAppend 200 4 8 (sevenChecked200) (checkedAppend 204 4 4 (sevenChecked204) (sevenChecked208))) (checkedAppend 212 4 8 (sevenChecked212) (checkedAppend 216 4 4 (sevenChecked216) (sevenChecked220)))) (checkedAppend 224 12 12 (checkedAppend 224 4 8 (sevenChecked224) (checkedAppend 228 4 4 (sevenChecked228) (sevenChecked232))) (checkedAppend 236 4 8 (sevenChecked236) (checkedAppend 240 4 4 (sevenChecked240) (sevenChecked244))))) (checkedAppend 248 24 28 (checkedAppend 248 12 12 (checkedAppend 248 4 8 (sevenChecked248) (checkedAppend 252 4 4 (sevenChecked252) (sevenChecked256))) (checkedAppend 260 4 8 (sevenChecked260) (checkedAppend 264 4 4 (sevenChecked264) (sevenChecked268)))) (checkedAppend 272 12 16 (checkedAppend 272 4 8 (sevenChecked272) (checkedAppend 276 4 4 (sevenChecked276) (sevenChecked280))) (checkedAppend 284 8 8 (checkedAppend 284 4 4 (sevenChecked284) (sevenChecked288)) (checkedAppend 292 4 4 (sevenChecked292) (sevenChecked296)))))) (checkedAppend 300 48 52 (checkedAppend 300 24 24 (checkedAppend 300 12 12 (checkedAppend 300 4 8 (sevenChecked300) (checkedAppend 304 4 4 (sevenChecked304) (sevenChecked308))) (checkedAppend 312 4 8 (sevenChecked312) (checkedAppend 316 4 4 (sevenChecked316) (sevenChecked320)))) (checkedAppend 324 12 12 (checkedAppend 324 4 8 (sevenChecked324) (checkedAppend 328 4 4 (sevenChecked328) (sevenChecked332))) (checkedAppend 336 4 8 (sevenChecked336) (checkedAppend 340 4 4 (sevenChecked340) (sevenChecked344))))) (checkedAppend 348 24 28 (checkedAppend 348 12 12 (checkedAppend 348 4 8 (sevenChecked348) (checkedAppend 352 4 4 (sevenChecked352) (sevenChecked356))) (checkedAppend 360 4 8 (sevenChecked360) (checkedAppend 364 4 4 (sevenChecked364) (sevenChecked368)))) (checkedAppend 372 12 16 (checkedAppend 372 4 8 (sevenChecked372) (checkedAppend 376 4 4 (sevenChecked376) (sevenChecked380))) (checkedAppend 384 8 8 (checkedAppend 384 4 4 (sevenChecked384) (sevenChecked388)) (checkedAppend 392 4 4 (sevenChecked392) (sevenChecked396)))))))) (checkedAppend 400 200 200 (checkedAppend 400 100 100 (checkedAppend 400 48 52 (checkedAppend 400 24 24 (checkedAppend 400 12 12 (checkedAppend 400 4 8 (sevenChecked400) (checkedAppend 404 4 4 (sevenChecked404) (sevenChecked408))) (checkedAppend 412 4 8 (sevenChecked412) (checkedAppend 416 4 4 (sevenChecked416) (sevenChecked420)))) (checkedAppend 424 12 12 (checkedAppend 424 4 8 (sevenChecked424) (checkedAppend 428 4 4 (sevenChecked428) (sevenChecked432))) (checkedAppend 436 4 8 (sevenChecked436) (checkedAppend 440 4 4 (sevenChecked440) (sevenChecked444))))) (checkedAppend 448 24 28 (checkedAppend 448 12 12 (checkedAppend 448 4 8 (sevenChecked448) (checkedAppend 452 4 4 (sevenChecked452) (sevenChecked456))) (checkedAppend 460 4 8 (sevenChecked460) (checkedAppend 464 4 4 (sevenChecked464) (sevenChecked468)))) (checkedAppend 472 12 16 (checkedAppend 472 4 8 (sevenChecked472) (checkedAppend 476 4 4 (sevenChecked476) (sevenChecked480))) (checkedAppend 484 8 8 (checkedAppend 484 4 4 (sevenChecked484) (sevenChecked488)) (checkedAppend 492 4 4 (sevenChecked492) (sevenChecked496)))))) (checkedAppend 500 48 52 (checkedAppend 500 24 24 (checkedAppend 500 12 12 (checkedAppend 500 4 8 (sevenChecked500) (checkedAppend 504 4 4 (sevenChecked504) (sevenChecked508))) (checkedAppend 512 4 8 (sevenChecked512) (checkedAppend 516 4 4 (sevenChecked516) (sevenChecked520)))) (checkedAppend 524 12 12 (checkedAppend 524 4 8 (sevenChecked524) (checkedAppend 528 4 4 (sevenChecked528) (sevenChecked532))) (checkedAppend 536 4 8 (sevenChecked536) (checkedAppend 540 4 4 (sevenChecked540) (sevenChecked544))))) (checkedAppend 548 24 28 (checkedAppend 548 12 12 (checkedAppend 548 4 8 (sevenChecked548) (checkedAppend 552 4 4 (sevenChecked552) (sevenChecked556))) (checkedAppend 560 4 8 (sevenChecked560) (checkedAppend 564 4 4 (sevenChecked564) (sevenChecked568)))) (checkedAppend 572 12 16 (checkedAppend 572 4 8 (sevenChecked572) (checkedAppend 576 4 4 (sevenChecked576) (sevenChecked580))) (checkedAppend 584 8 8 (checkedAppend 584 4 4 (sevenChecked584) (sevenChecked588)) (checkedAppend 592 4 4 (sevenChecked592) (sevenChecked596))))))) (checkedAppend 600 100 100 (checkedAppend 600 48 52 (checkedAppend 600 24 24 (checkedAppend 600 12 12 (checkedAppend 600 4 8 (sevenChecked600) (checkedAppend 604 4 4 (sevenChecked604) (sevenChecked608))) (checkedAppend 612 4 8 (sevenChecked612) (checkedAppend 616 4 4 (sevenChecked616) (sevenChecked620)))) (checkedAppend 624 12 12 (checkedAppend 624 4 8 (sevenChecked624) (checkedAppend 628 4 4 (sevenChecked628) (sevenChecked632))) (checkedAppend 636 4 8 (sevenChecked636) (checkedAppend 640 4 4 (sevenChecked640) (sevenChecked644))))) (checkedAppend 648 24 28 (checkedAppend 648 12 12 (checkedAppend 648 4 8 (sevenChecked648) (checkedAppend 652 4 4 (sevenChecked652) (sevenChecked656))) (checkedAppend 660 4 8 (sevenChecked660) (checkedAppend 664 4 4 (sevenChecked664) (sevenChecked668)))) (checkedAppend 672 12 16 (checkedAppend 672 4 8 (sevenChecked672) (checkedAppend 676 4 4 (sevenChecked676) (sevenChecked680))) (checkedAppend 684 8 8 (checkedAppend 684 4 4 (sevenChecked684) (sevenChecked688)) (checkedAppend 692 4 4 (sevenChecked692) (sevenChecked696)))))) (checkedAppend 700 48 52 (checkedAppend 700 24 24 (checkedAppend 700 12 12 (checkedAppend 700 4 8 (sevenChecked700) (checkedAppend 704 4 4 (sevenChecked704) (sevenChecked708))) (checkedAppend 712 4 8 (sevenChecked712) (checkedAppend 716 4 4 (sevenChecked716) (sevenChecked720)))) (checkedAppend 724 12 12 (checkedAppend 724 4 8 (sevenChecked724) (checkedAppend 728 4 4 (sevenChecked728) (sevenChecked732))) (checkedAppend 736 4 8 (sevenChecked736) (checkedAppend 740 4 4 (sevenChecked740) (sevenChecked744))))) (checkedAppend 748 24 28 (checkedAppend 748 12 12 (checkedAppend 748 4 8 (sevenChecked748) (checkedAppend 752 4 4 (sevenChecked752) (sevenChecked756))) (checkedAppend 760 4 8 (sevenChecked760) (checkedAppend 764 4 4 (sevenChecked764) (sevenChecked768)))) (checkedAppend 772 12 16 (checkedAppend 772 4 8 (sevenChecked772) (checkedAppend 776 4 4 (sevenChecked776) (sevenChecked780))) (checkedAppend 784 8 8 (checkedAppend 784 4 4 (sevenChecked784) (sevenChecked788)) (checkedAppend 792 4 4 (sevenChecked792) (sevenChecked796))))))))

private theorem everyNodeChecked (i : ℕ) (node : AffineMemoNode)
    (present : sevenLookup i = some node) :
    sevenMemoNodeCheck 24660 sevenTarget sevenLookup node = true := by
  have within : i < sevenCodes.size := by
    unfold sevenLookup at present
    by_contra absent
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt absent)] at present
  have size : sevenCodes.size = 800 := by rfl
  rw [size] at within
  have member : i ∈ List.range' 0 800 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using within⟩
  have ok := List.all_eq_true.mp allChecked i member
  simpa [nodeChecked, present] using ok

private def rootNode : AffineMemoNode := ((sevenLookup 799).get (by decide))

private theorem familySafe :
    affineSafeOn 24660 7 sevenTarget (1655, 24653) (fixedPrefixAffineAmounts 155 184 190) := by
  have present : sevenLookup 799 = some rootNode := by rfl
  have safe := sevenMemoNodeCheck_sound 24660 sevenTarget sevenLookup everyNodeChecked 799 rootNode present
  have depth : rootNode.fuel = 7 := by rfl
  have bounds : rootNode.bounds = (1655, 24653) := by rfl
  have amounts : rootNode.amounts = fixedPrefixAffineAmounts 155 184 190 := by
    funext i
    fin_cases i <;> rfl
  rwa [depth, bounds, amounts] at safe

theorem depthSevenFirstFamily (n : ℕ) (lo : 1655 ≤ n) (hi : n ≤ 24653)
    (member : sevenTarget.getLsbD n = true) : ¬ diameterAtMost n 7 := by
  intro diameter
  let state : State := ![155, 184, 190, n - 529]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt n (fixedPrefixAffineAmounts 155 184 190 i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega)]
    ring
  exact familySafe n state (by omega) member
    (by change (1655 : ℤ) ≤ n; exact_mod_cast lo)
    (by change (n : ℤ) ≤ 24653; exact_mod_cast hi) rep (diameter _ sum)

end OMA.S_oeis_a383586
