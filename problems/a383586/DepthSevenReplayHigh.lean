namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay287Rows287Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b7771000b8630b2b66100bb617000b62b00bb243006617200641630061342000196300006170000006,
  0x77386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661,
  0x7db10000b71007db7100bb617000b7710001963000b62b00b7761000061700bb24300b77710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay287Rows287Checked : sevenTupleReplayBlockCheck 287 287 depthSevenTupleReplay287Rows287Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum287Rows287 (b : ℕ) (lo : 287 ≤ b) (hi : b < 291)
    (index : Fin (boundaryRowWidth 1180 287 b)) :
    canEmptyWithin 7 ![287, b, b + index.val, 1180 - 287 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 287 b 287 depthSevenTupleReplay287Rows287Rows index lo (by change b < 291; exact hi) depthSevenTupleReplay287Rows287Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay287Rows291Rows : Array ℕ := #[
  0x7386610738661073866107386610738661073866107386610738661073866107386610738661,
  0xbb6170077db10000b71000061700bc2b1000b62b0074163000b7710000006,
  0x7d738617d738617d738617d738617d738617d738617d738617d73861,
  0x7ddb1000071600be7160000b71000b62b0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay287Rows291Checked : sevenTupleReplayBlockCheck 287 291 depthSevenTupleReplay287Rows291Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum287Rows291 (b : ℕ) (lo : 291 ≤ b) (hi : b < 295)
    (index : Fin (boundaryRowWidth 1180 287 b)) :
    canEmptyWithin 7 ![287, b, b + index.val, 1180 - 287 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 287 b 291 depthSevenTupleReplay287Rows291Rows index lo (by change b < 295; exact hi) depthSevenTupleReplay287Rows291Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay287Rows295Rows : Array ℕ := #[
  0x71960007196000719600071960007196,
  0xbb8630007db10000006,
  0x77d386177d3861,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay287Rows295Checked : sevenTupleReplayBlockCheck 287 295 depthSevenTupleReplay287Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum287Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 287 b)) :
    canEmptyWithin 7 ![287, b, b + index.val, 1180 - 287 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 287 b 295 depthSevenTupleReplay287Rows295Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay287Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum287 : boundaryRowsCovered 1180 7 287 287 := by
  intro x b lo hi row index
  have first : x = 287 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 287 b).mp row
  by_cases cut287 : b < 291
  · exact sevenTupleReplayMinimum287Rows287 b (by omega) cut287 index
  by_cases cut291 : b < 295
  · exact sevenTupleReplayMinimum287Rows291 b (by omega) cut291 index
  exact sevenTupleReplayMinimum287Rows295 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay288Rows288Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b777100bc2b100bb617000b62b00bb24300641630061342000196300006170000006,
  0x773686177368617736861773686177368617736861773686177368617736861773686177368617736861,
  0x7db10000b7100bb6170001963000b771000b62b000061700b776100bb2430000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay288Rows288Checked : sevenTupleReplayBlockCheck 288 288 depthSevenTupleReplay288Rows288Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum288Rows288 (b : ℕ) (lo : 288 ≤ b) (hi : b < 292)
    (index : Fin (boundaryRowWidth 1180 288 b)) :
    canEmptyWithin 7 ![288, b, b + index.val, 1180 - 288 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 288 b 288 depthSevenTupleReplay288Rows288Rows index lo (by change b < 292; exact hi) depthSevenTupleReplay288Rows288Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay288Rows292Rows : Array ℕ := #[
  0x77638107763810776381077638107763810776381077638107763810776381,
  0xbe71600006170000b710007172000b62b00616970000006,
  0xb000bb63000616b0000b71000b62b0000006,
  0x7196000719600071960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay288Rows292Checked : sevenTupleReplayBlockCheck 288 292 depthSevenTupleReplay288Rows292Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum288Rows292 (b : ℕ) (lo : 292 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 288 b)) :
    canEmptyWithin 7 ![288, b, b + index.val, 1180 - 288 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 288 b 292 depthSevenTupleReplay288Rows292Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay288Rows292Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay288Rows296Rows : Array ℕ := #[
  0xb000be720000006,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay288Rows296Checked : sevenTupleReplayBlockCheck 288 296 depthSevenTupleReplay288Rows296Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum288Rows296 (b : ℕ) (lo : 296 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 288 b)) :
    canEmptyWithin 7 ![288, b, b + index.val, 1180 - 288 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 288 b 296 depthSevenTupleReplay288Rows296Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay288Rows296Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum288 : boundaryRowsCovered 1180 7 288 288 := by
  intro x b lo hi row index
  have first : x = 288 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 288 b).mp row
  by_cases cut288 : b < 292
  · exact sevenTupleReplayMinimum288Rows288 b (by omega) cut288 index
  by_cases cut292 : b < 296
  · exact sevenTupleReplayMinimum288Rows292 b (by omega) cut292 index
  exact sevenTupleReplayMinimum288Rows296 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay289Rows289Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b777100bb617000b62b00bb2430061342000196300006170000006,
  0x7438661743866174386617438661743866174386617438661743866174386617438661,
  0x7386610738661073866107386610738661073866107386610738661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay289Rows289Checked : sevenTupleReplayBlockCheck 289 289 depthSevenTupleReplay289Rows289Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum289Rows289 (b : ℕ) (lo : 289 ≤ b) (hi : b < 293)
    (index : Fin (boundaryRowWidth 1180 289 b)) :
    canEmptyWithin 7 ![289, b, b + index.val, 1180 - 289 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 289 b 289 depthSevenTupleReplay289Rows289Rows index lo (by change b < 293; exact hi) depthSevenTupleReplay289Rows289Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay289Rows293Rows : Array ℕ := #[
  0x743861074386107438610743861074386107438610743861,
  0x71600be7160000b71000b62b0000006,
  0x7196000719600071960007196,
  0x7ddb10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay289Rows293Checked : sevenTupleReplayBlockCheck 289 293 depthSevenTupleReplay289Rows293Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum289Rows293 (b : ℕ) (lo : 293 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 289 b)) :
    canEmptyWithin 7 ![289, b, b + index.val, 1180 - 289 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 289 b 293 depthSevenTupleReplay289Rows293Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay289Rows293Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay289Rows297Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay289Rows297Checked : sevenTupleReplayBlockCheck 289 297 depthSevenTupleReplay289Rows297Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum289Rows297 (b : ℕ) (lo : 297 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 289 b)) :
    canEmptyWithin 7 ![289, b, b + index.val, 1180 - 289 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 289 b 297 depthSevenTupleReplay289Rows297Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay289Rows297Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum289 : boundaryRowsCovered 1180 7 289 289 := by
  intro x b lo hi row index
  have first : x = 289 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 289 b).mp row
  by_cases cut289 : b < 293
  · exact sevenTupleReplayMinimum289Rows289 b (by omega) cut289 index
  by_cases cut293 : b < 297
  · exact sevenTupleReplayMinimum289Rows293 b (by omega) cut293 index
  exact sevenTupleReplayMinimum289Rows297 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay290Rows290Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100bb617000b62b00bb243000196300006170000006,
  0x74368617436861743686174368617436861743686174368617436861,
  0xbb6170000b710000617000b62b000b7710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay290Rows290Checked : sevenTupleReplayBlockCheck 290 290 depthSevenTupleReplay290Rows290Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum290Rows290 (b : ℕ) (lo : 290 ≤ b) (hi : b < 294)
    (index : Fin (boundaryRowWidth 1180 290 b)) :
    canEmptyWithin 7 ![290, b, b + index.val, 1180 - 290 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 290 b 290 depthSevenTupleReplay290Rows290Rows index lo (by change b < 294; exact hi) depthSevenTupleReplay290Rows290Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay290Rows294Rows : Array ℕ := #[
  0x7663810766381076638107663810766381,
  0x719600071960007196,
  0x692c741692c741,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay290Rows294Checked : sevenTupleReplayBlockCheck 290 294 depthSevenTupleReplay290Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum290Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 290 b)) :
    canEmptyWithin 7 ![290, b, b + index.val, 1180 - 290 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 290 b 294 depthSevenTupleReplay290Rows294Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay290Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum290 : boundaryRowsCovered 1180 7 290 290 := by
  intro x b lo hi row index
  have first : x = 290 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 290 b).mp row
  by_cases cut290 : b < 294
  · exact sevenTupleReplayMinimum290Rows290 b (by omega) cut290 index
  exact sevenTupleReplayMinimum290Rows294 b (by omega) (by omega) index

end OMA.S_oeis_a383586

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

theorem depthSevenBoundaryHigh : boundaryRowsCovered 1180 7 287 295 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthSevenBoundaryMinimum287 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum288 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum289 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum290 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum291 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum292 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum293 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum294 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum295 _ b (by decide) (by decide) row index

end OMA.S_oeis_a383586
