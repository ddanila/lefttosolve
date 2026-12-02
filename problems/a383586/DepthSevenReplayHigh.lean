namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay283Rows283Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b7776100b934200b82430b2b66100bb617000b62b00bb243077178206441630b682b10066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b7444100bb617000bb63000b62b000bb7200bb2430b777410061342026b64100019630bb2b410000617000616b0000006,
  0x77386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay283Rows283Checked : sevenTupleReplayBlockCheck 283 283 depthSevenTupleReplay283Rows283Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum283Rows283 (b : ℕ) (lo : 283 ≤ b) (hi : b < 287)
    (index : Fin (boundaryRowWidth 1180 283 b)) :
    canEmptyWithin 7 ![283, b, b + index.val, 1180 - 283 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 283 b 283 depthSevenTupleReplay283Rows283Rows index lo (by change b < 287; exact hi) depthSevenTupleReplay283Rows283Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay283Rows287Rows : Array ℕ := #[
  0x7438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661,
  0x7cdb10077db10000b71007617200bb61700b93420001963000b7710077163000b62b00b8243000061700b7761007717200bb24300616970000006,
  0x738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
  0x717200bb6170699e710000b7100b93420b3e77100006170074163000b62b0beb243000b77100b82430b682b10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay283Rows287Checked : sevenTupleReplayBlockCheck 283 287 depthSevenTupleReplay283Rows287Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum283Rows287 (b : ℕ) (lo : 287 ≤ b) (hi : b < 291)
    (index : Fin (boundaryRowWidth 1180 283 b)) :
    canEmptyWithin 7 ![283, b, b + index.val, 1180 - 283 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 283 b 287 depthSevenTupleReplay283Rows287Rows index lo (by change b < 291; exact hi) depthSevenTupleReplay283Rows287Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay283Rows291Rows : Array ℕ := #[
  0x743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861,
  0x7d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d73861,
  0xb0000716000bb6300be716000616b0000b710be2b41000b62b0bc2b410000006,
  0x749170066d1600b9342000071600be7160000b71000b62b0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay283Rows291Checked : sevenTupleReplayBlockCheck 283 291 depthSevenTupleReplay283Rows291Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum283Rows291 (b : ℕ) (lo : 291 ≤ b) (hi : b < 295)
    (index : Fin (boundaryRowWidth 1180 283 b)) :
    canEmptyWithin 7 ![283, b, b + index.val, 1180 - 283 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 283 b 291 depthSevenTupleReplay283Rows291Rows index lo (by change b < 295; exact hi) depthSevenTupleReplay283Rows291Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay283Rows295Rows : Array ℕ := #[
  0x7196000719600071960007196000719600071960007196,
  0x7981600b93420071996003db820000006,
  0xb007ddb1000be720000006,
  0x77d386177d3861,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay283Rows295Checked : sevenTupleReplayBlockCheck 283 295 depthSevenTupleReplay283Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum283Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 283 b)) :
    canEmptyWithin 7 ![283, b, b + index.val, 1180 - 283 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 283 b 295 depthSevenTupleReplay283Rows295Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay283Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay283Rows299Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay283Rows299Checked : sevenTupleReplayBlockCheck 283 299 depthSevenTupleReplay283Rows299Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum283Rows299 (b : ℕ) (lo : 299 ≤ b) (hi : b < 300)
    (index : Fin (boundaryRowWidth 1180 283 b)) :
    canEmptyWithin 7 ![283, b, b + index.val, 1180 - 283 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 283 b 299 depthSevenTupleReplay283Rows299Rows index lo (by change b < 300; exact hi) depthSevenTupleReplay283Rows299Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum283 : boundaryRowsCovered 1180 7 283 283 := by
  intro x b lo hi row index
  have first : x = 283 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 283 b).mp row
  by_cases cut283 : b < 287
  · exact sevenTupleReplayMinimum283Rows283 b (by omega) cut283 index
  by_cases cut287 : b < 291
  · exact sevenTupleReplayMinimum283Rows287 b (by omega) cut287 index
  by_cases cut291 : b < 295
  · exact sevenTupleReplayMinimum283Rows291 b (by omega) cut291 index
  by_cases cut295 : b < 299
  · exact sevenTupleReplayMinimum283Rows295 b (by omega) cut295 index
  exact sevenTupleReplayMinimum283Rows299 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay284Rows284Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610be2b41000b863000b9720b2b66100bb617000b62b00bb243077178200b8b630066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b777100bb617000bb63000b62b000bb7200bb243006134200bbb6300019630662b410000617000616b0000006,
  0x7db10000b7100661720b2b661000b771006416300bb61700b77610061342000b62b00b7771000196300bb2430b77661000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay284Rows284Checked : sevenTupleReplayBlockCheck 284 284 depthSevenTupleReplay284Rows284Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum284Rows284 (b : ℕ) (lo : 284 ≤ b) (hi : b < 288)
    (index : Fin (boundaryRowWidth 1180 284 b)) :
    canEmptyWithin 7 ![284, b, b + index.val, 1180 - 284 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 284 b 284 depthSevenTupleReplay284Rows284Rows index lo (by change b < 288; exact hi) depthSevenTupleReplay284Rows284Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay284Rows288Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b74100bb617000b771000bb630001963000b62b00b7761000bb72000061700bb243000616b00bb2b10000006,
  0x7cdb10077db10000b7100bb6170001963007617200bc2b1000b771000b62b000061700771630b9714200b776100bb2430000006,
  0xb0007db100bb6170000b710b3e771000bb63000b7410000617000b62b000b771000616b000bb7200b74410000006,
  0xbb617000b86300071720000b7100006170be2b4100b8b63000b62b000b9720074163000b7710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay284Rows288Checked : sevenTupleReplayBlockCheck 284 288 depthSevenTupleReplay284Rows288Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum284Rows288 (b : ℕ) (lo : 288 ≤ b) (hi : b < 292)
    (index : Fin (boundaryRowWidth 1180 284 b)) :
    canEmptyWithin 7 ![284, b, b + index.val, 1180 - 284 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 284 b 288 depthSevenTupleReplay284Rows288Rows index lo (by change b < 292; exact hi) depthSevenTupleReplay284Rows288Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay284Rows292Rows : Array ℕ := #[
  0xb00be7160000617000bb630000b710642eb1000616b000b62b000b741000b2b10000006,
  0x7160007db100be71600779170000b710be2b41000b62b007db710000006,
  0xb000bb63000616b000071600be7160000b71000b62b0000006,
  0x719600071960007196000719600071960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay284Rows292Checked : sevenTupleReplayBlockCheck 284 292 depthSevenTupleReplay284Rows292Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum284Rows292 (b : ℕ) (lo : 292 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 284 b)) :
    canEmptyWithin 7 ![284, b, b + index.val, 1180 - 284 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 284 b 292 depthSevenTupleReplay284Rows292Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay284Rows292Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay284Rows296Rows : Array ℕ := #[
  0xb000be720007db10007cb10000006,
  0x646661077ddb10000006,
  0xb0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay284Rows296Checked : sevenTupleReplayBlockCheck 284 296 depthSevenTupleReplay284Rows296Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum284Rows296 (b : ℕ) (lo : 296 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 284 b)) :
    canEmptyWithin 7 ![284, b, b + index.val, 1180 - 284 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 284 b 296 depthSevenTupleReplay284Rows296Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay284Rows296Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum284 : boundaryRowsCovered 1180 7 284 284 := by
  intro x b lo hi row index
  have first : x = 284 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 284 b).mp row
  by_cases cut284 : b < 288
  · exact sevenTupleReplayMinimum284Rows284 b (by omega) cut284 index
  by_cases cut288 : b < 292
  · exact sevenTupleReplayMinimum284Rows288 b (by omega) cut288 index
  by_cases cut292 : b < 296
  · exact sevenTupleReplayMinimum284Rows292 b (by omega) cut292 index
  exact sevenTupleReplayMinimum284Rows296 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay285Rows285Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b7746100bc2b10b2b66100bb617000b62b00bb24307717820066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100bb617000bb63000b62b000bb7200bb243026b64100019630b6b2b10000617000616b0000006,
  0x7db10000b71007db710064163000b77100bb617006134200b7761000b62b000196300b777100bb243000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay285Rows285Checked : sevenTupleReplayBlockCheck 285 285 depthSevenTupleReplay285Rows285Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum285Rows285 (b : ℕ) (lo : 285 ≤ b) (hi : b < 289)
    (index : Fin (boundaryRowWidth 1180 285 b)) :
    canEmptyWithin 7 ![285, b, b + index.val, 1180 - 285 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 285 b 285 depthSevenTupleReplay285Rows285Rows index lo (by change b < 289; exact hi) depthSevenTupleReplay285Rows285Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay285Rows289Rows : Array ℕ := #[
  0x743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861,
  0x738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
  0xb00bb617007db410000b71000bb630000617000b741000b62b000616b000b771000bb720000006,
  0xbe71600bc71600006170000b71000717200bc2b1000b62b0b3e77100779170000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay285Rows289Checked : sevenTupleReplayBlockCheck 285 289 depthSevenTupleReplay285Rows289Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum285Rows289 (b : ℕ) (lo : 289 ≤ b) (hi : b < 293)
    (index : Fin (boundaryRowWidth 1180 285 b)) :
    canEmptyWithin 7 ![285, b, b + index.val, 1180 - 285 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 285 b 289 depthSevenTupleReplay285Rows289Rows index lo (by change b < 293; exact hi) depthSevenTupleReplay285Rows289Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay285Rows293Rows : Array ℕ := #[
  0x76638107663810766381076638107663810766381076638107663810766381,
  0x199630007db1000071600be7160000b71000b62b0000006,
  0x719600071960007196000719600071960007196,
  0xb8b630071996000bc720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay285Rows293Checked : sevenTupleReplayBlockCheck 285 293 depthSevenTupleReplay285Rows293Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum285Rows293 (b : ℕ) (lo : 293 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 285 b)) :
    canEmptyWithin 7 ![285, b, b + index.val, 1180 - 285 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 285 b 293 depthSevenTupleReplay285Rows293Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay285Rows293Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay285Rows297Rows : Array ℕ := #[
  0x692c741692c741692c741,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay285Rows297Checked : sevenTupleReplayBlockCheck 285 297 depthSevenTupleReplay285Rows297Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum285Rows297 (b : ℕ) (lo : 297 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 285 b)) :
    canEmptyWithin 7 ![285, b, b + index.val, 1180 - 285 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 285 b 297 depthSevenTupleReplay285Rows297Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay285Rows297Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum285 : boundaryRowsCovered 1180 7 285 285 := by
  intro x b lo hi row index
  have first : x = 285 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 285 b).mp row
  by_cases cut285 : b < 289
  · exact sevenTupleReplayMinimum285Rows285 b (by omega) cut285 index
  by_cases cut289 : b < 293
  · exact sevenTupleReplayMinimum285Rows289 b (by omega) cut289 index
  by_cases cut293 : b < 297
  · exact sevenTupleReplayMinimum285Rows293 b (by omega) cut293 index
  exact sevenTupleReplayMinimum285Rows297 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay286Rows286Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710be2b410b774610b2b66100bb617000b62b00bb2430066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100bb617000bb63000b62b000bb7200bb243000196300bb62b0000617000616b0000006,
  0x74386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay286Rows286Checked : sevenTupleReplayBlockCheck 286 286 depthSevenTupleReplay286Rows286Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum286Rows286 (b : ℕ) (lo : 286 ≤ b) (hi : b < 290)
    (index : Fin (boundaryRowWidth 1180 286 b)) :
    canEmptyWithin 7 ![286, b, b + index.val, 1180 - 286 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 286 b 286 depthSevenTupleReplay286Rows286Rows index lo (by change b < 290; exact hi) depthSevenTupleReplay286Rows286Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay286Rows290Rows : Array ℕ := #[
  0x7366681736668173666817366681736668173666817366681736668173666817366681736668173666817366681,
  0x196300bb6170000b710b3e7710be2b410000617000b62b000b77100b824300616970000006,
  0x743861074386107438610743861074386107438610743861074386107438610743861,
  0x61700be71600b93420000b710077917000b62b00071720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay286Rows290Checked : sevenTupleReplayBlockCheck 286 290 depthSevenTupleReplay286Rows290Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum286Rows290 (b : ℕ) (lo : 290 ≤ b) (hi : b < 294)
    (index : Fin (boundaryRowWidth 1180 286 b)) :
    canEmptyWithin 7 ![286, b, b + index.val, 1180 - 286 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 286 b 290 depthSevenTupleReplay286Rows290Rows index lo (by change b < 294; exact hi) depthSevenTupleReplay286Rows290Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay286Rows294Rows : Array ℕ := #[
  0xb000bb63000616b00be7160000b71000b62b0000006,
  0x71960007196000719600071960007196,
  0xb00bbb6300be62b0000006,
  0x14646611464661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay286Rows294Checked : sevenTupleReplayBlockCheck 286 294 depthSevenTupleReplay286Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum286Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 286 b)) :
    canEmptyWithin 7 ![286, b, b + index.val, 1180 - 286 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 286 b 294 depthSevenTupleReplay286Rows294Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay286Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay286Rows298Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay286Rows298Checked : sevenTupleReplayBlockCheck 286 298 depthSevenTupleReplay286Rows298Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum286Rows298 (b : ℕ) (lo : 298 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 286 b)) :
    canEmptyWithin 7 ![286, b, b + index.val, 1180 - 286 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 286 b 298 depthSevenTupleReplay286Rows298Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay286Rows298Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum286 : boundaryRowsCovered 1180 7 286 286 := by
  intro x b lo hi row index
  have first : x = 286 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 286 b).mp row
  by_cases cut286 : b < 290
  · exact sevenTupleReplayMinimum286Rows286 b (by omega) cut286 index
  by_cases cut290 : b < 294
  · exact sevenTupleReplayMinimum286Rows290 b (by omega) cut290 index
  by_cases cut294 : b < 298
  · exact sevenTupleReplayMinimum286Rows294 b (by omega) cut294 index
  exact sevenTupleReplayMinimum286Rows298 b (by omega) (by omega) index

end OMA.S_oeis_a383586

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

theorem depthSevenBoundaryHigh : boundaryRowsCovered 1180 7 283 295 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthSevenBoundaryMinimum283 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum284 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum285 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum286 _ b (by decide) (by decide) row index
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
