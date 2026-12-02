namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay291Rows291Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001,
  0x7738661773866177386617738661773866177386617738661,
  0x73866107386610738661073866107386610738661,
  0x7d738617d738617d738617d73861,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay291Rows291Checked : sevenTupleReplayBlockCheck 291 291 depthSevenTupleReplay291Rows291Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum291Rows291 (b : ℕ) (lo : 291 ≤ b) (hi : b < 295)
    (index : Fin (boundaryRowWidth 1180 291 b)) :
    canEmptyWithin 7 ![291, b, b + index.val, 1180 - 291 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 291 b 291 depthSevenTupleReplay291Rows291Rows index lo (by change b < 295; exact hi) depthSevenTupleReplay291Rows291Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay291Rows295Rows : Array ℕ := #[
  0x719600071960007196,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay291Rows295Checked : sevenTupleReplayBlockCheck 291 295 depthSevenTupleReplay291Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum291Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 291 b)) :
    canEmptyWithin 7 ![291, b, b + index.val, 1180 - 291 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 291 b 295 depthSevenTupleReplay291Rows295Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay291Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum291 : boundaryRowsCovered 1180 7 291 291 := by
  intro x b lo hi row index
  have first : x = 291 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 291 b).mp row
  by_cases cut291 : b < 295
  · exact sevenTupleReplayMinimum291Rows291 b (by omega) cut291 index
  exact sevenTupleReplayMinimum291Rows295 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay292Rows292Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001,
  0x74386617438661743866174386617438661,
  0x743861074386107438610743861,
  0x71960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay292Rows292Checked : sevenTupleReplayBlockCheck 292 292 depthSevenTupleReplay292Rows292Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum292Rows292 (b : ℕ) (lo : 292 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 292 b)) :
    canEmptyWithin 7 ![292, b, b + index.val, 1180 - 292 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 292 b 292 depthSevenTupleReplay292Rows292Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay292Rows292Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay292Rows296Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay292Rows296Checked : sevenTupleReplayBlockCheck 292 296 depthSevenTupleReplay292Rows296Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum292Rows296 (b : ℕ) (lo : 296 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 292 b)) :
    canEmptyWithin 7 ![292, b, b + index.val, 1180 - 292 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 292 b 296 depthSevenTupleReplay292Rows296Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay292Rows296Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum292 : boundaryRowsCovered 1180 7 292 292 := by
  intro x b lo hi row index
  have first : x = 292 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 292 b).mp row
  by_cases cut292 : b < 296
  · exact sevenTupleReplayMinimum292Rows292 b (by omega) cut292 index
  exact sevenTupleReplayMinimum292Rows296 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay293Rows293Rows : Array ℕ := #[
  0x10000001000000100000010000001,
  0x73866107386610738661,
  0x71960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay293Rows293Checked : sevenTupleReplayBlockCheck 293 293 depthSevenTupleReplay293Rows293Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum293Rows293 (b : ℕ) (lo : 293 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 293 b)) :
    canEmptyWithin 7 ![293, b, b + index.val, 1180 - 293 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 293 b 293 depthSevenTupleReplay293Rows293Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay293Rows293Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum293 : boundaryRowsCovered 1180 7 293 293 := by
  intro x b lo hi row index
  have first : x = 293 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 293 b).mp row
  exact sevenTupleReplayMinimum293Rows293 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay294Rows294Rows : Array ℕ := #[
  0x100000010000001,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay294Rows294Checked : sevenTupleReplayBlockCheck 294 294 depthSevenTupleReplay294Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum294Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 294 b)) :
    canEmptyWithin 7 ![294, b, b + index.val, 1180 - 294 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 294 b 294 depthSevenTupleReplay294Rows294Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay294Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum294 : boundaryRowsCovered 1180 7 294 294 := by
  intro x b lo hi row index
  have first : x = 294 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 294 b).mp row
  exact sevenTupleReplayMinimum294Rows294 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay295Rows295Rows : Array ℕ := #[
  0x1,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay295Rows295Checked : sevenTupleReplayBlockCheck 295 295 depthSevenTupleReplay295Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum295Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 295 b)) :
    canEmptyWithin 7 ![295, b, b + index.val, 1180 - 295 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 295 b 295 depthSevenTupleReplay295Rows295Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay295Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum295 : boundaryRowsCovered 1180 7 295 295 := by
  intro x b lo hi row index
  have first : x = 295 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 295 b).mp row
  exact sevenTupleReplayMinimum295Rows295 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthSevenBoundaryHigh : boundaryRowsCovered 1180 7 291 295 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthSevenBoundaryMinimum291 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum292 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum293 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum294 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum295 _ b (by decide) (by decide) row index

end OMA.S_oeis_a383586
