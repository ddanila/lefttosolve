namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay278Rows278Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b777710be2b410077d96000b863000b972b2b6641b2b64610b2b66100bb617000b62b00bb243077178200b6497066416300b8b6300bb792064617206441630bb2b410066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b777100be62b00beb720b7764100bc2b10b2b6610b7776100bb617000bb63000b62b000bb7200bb24300661630007ddb006617200b82b100bbb6300bb62b0061342026b64100019630007cdb0000617000616b0000006,
  0x7db10000b71007db7107db761000b7710644163003db8200b77610be2b410b2b66100b7771006616300bb6170b776610066172000b62b0b77461006416300bb2430b77761006134207717820b77771000196300bed2b0bb2b41000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay278Rows278Checked : sevenTupleReplayBlockCheck 278 278 depthSevenTupleReplay278Rows278Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum278Rows278 (b : ℕ) (lo : 278 ≤ b) (hi : b < 282)
    (index : Fin (boundaryRowWidth 1180 278 b)) :
    canEmptyWithin 7 ![278, b, b + index.val, 1180 - 278 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 278 b 278 depthSevenTupleReplay278Rows278Rows index lo (by change b < 282; exact hi) depthSevenTupleReplay278Rows278Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay278Rows282Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710b2b6610066172b642b6100b776100bb6170064163000bb6300b7771000b62b000b2b1000bb7200b8b6300bb2430001963b742b410b7746107717820000617000bde3000616b26b28610000006,
  0x7cdb100661720000b7100771720b2b66100b86170064163000b7710be2b4100bb61700bc2b1006134200b77610746172000b62b000bee7000196300b777107b818600bb24307bb18600006170b776610717142077178200616970000006,
  0xb0007db10b2b6610000b7100beb63007db71000b741006134200bb617000b77100beb72000bb6300b74410001963000b62b00b776107db2b1000bb7200bbb63000061700bb24300b7771000616b0692b610b744410000006,
  0x7ddb1077cdb100613420000b710076172000b86300bb6170bbd7160be2b410001963000b7710077163000b972000b62b00b8b6307b8816000061700b77610077172383866100bb24300bb7926992b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay278Rows282Checked : sevenTupleReplayBlockCheck 278 282 depthSevenTupleReplay278Rows282Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum278Rows282 (b : ℕ) (lo : 282 ≤ b) (hi : b < 286)
    (index : Fin (boundaryRowWidth 1180 278 b)) :
    canEmptyWithin 7 ![278, b, b + index.val, 1180 - 278 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 278 b 282 depthSevenTupleReplay278Rows282Rows index lo (by change b < 286; exact hi) depthSevenTupleReplay278Rows282Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay278Rows286Rows : Array ℕ := #[
  0xb007ccb10007cb10b3e7710000b7100bb61700019630b9b8b6000b741000bb6300bc2b10642eb1000b771000b62b0000617000b2b100b7441000bb72000616b0b742b100b776100bb2430000006,
  0x7ccdb10007db1000196300bb6170000b710b3e7710074163007db710be2b4100bbc7207db7610000617000b62b000b771001996307db2b107bb1860692b61077196307db7710000006,
  0xb007cdb100bb6170077db10662b410000b7100be62b000bb630b3e7710000617000b74100b8b63000b62b00bbb63000616b000b77100b862b000bb7200bb62b0000006,
  0xbb61700bc71607d7db10bbb61700071720000b71000061707719630be2b4100bc2b10b3e771000b62b076791707b818607bb1860074163000b7710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay278Rows286Checked : sevenTupleReplayBlockCheck 278 286 depthSevenTupleReplay278Rows286Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum278Rows286 (b : ℕ) (lo : 286 ≤ b) (hi : b < 290)
    (index : Fin (boundaryRowWidth 1180 278 b)) :
    canEmptyWithin 7 ![278, b, b + index.val, 1180 - 278 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 278 b 286 depthSevenTupleReplay278Rows286Rows index lo (by change b < 290; exact hi) depthSevenTupleReplay278Rows286Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay278Rows290Rows : Array ℕ := #[
  0xb00be7160007db10007cb10000617000bb630000b7100be2b100071720077cb1000616b000b62b000b7410b3e771000b2b107db2b10000006,
  0xb863000061700be716066d1720bbe716003db820000b7100b8b630be2b410077917000b62b000717207bb186000b9720000006,
  0xb000071600bbe72000bb6300be7160077917000616b0000b7100bbb6300bc2b1000b62b007491700beb720000006,
  0x77917007cdb10007db100007160077db100be7160692b610000b710061697000b62b07cdb710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay278Rows290Checked : sevenTupleReplayBlockCheck 278 290 depthSevenTupleReplay278Rows290Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum278Rows290 (b : ℕ) (lo : 290 ≤ b) (hi : b < 294)
    (index : Fin (boundaryRowWidth 1180 278 b)) :
    canEmptyWithin 7 ![278, b, b + index.val, 1180 - 278 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 278 b 290 depthSevenTupleReplay278Rows290Rows index lo (by change b < 294; exact hi) depthSevenTupleReplay278Rows290Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay278Rows294Rows : Array ℕ := #[
  0xb000bb63000616b0be6d2b0007cb10642eb1000071600be7160000b71000b62b0000006,
  0x719600071960007196000719600071960007196000719600071960007196,
  0xb000be72073dbb60007db100be62b00bbe72007db410000006,
  0xb8b630071996006dc170bec2b1000bc720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay278Rows294Checked : sevenTupleReplayBlockCheck 278 294 depthSevenTupleReplay278Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum278Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 278 b)) :
    canEmptyWithin 7 ![278, b, b + index.val, 1180 - 278 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 278 b 294 depthSevenTupleReplay278Rows294Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay278Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay278Rows298Rows : Array ℕ := #[
  0xb07cdcb1007cdb1000be720000006,
  0xbb8863007ddb10000006,
  0xb0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay278Rows298Checked : sevenTupleReplayBlockCheck 278 298 depthSevenTupleReplay278Rows298Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum278Rows298 (b : ℕ) (lo : 298 ≤ b) (hi : b < 301)
    (index : Fin (boundaryRowWidth 1180 278 b)) :
    canEmptyWithin 7 ![278, b, b + index.val, 1180 - 278 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 278 b 298 depthSevenTupleReplay278Rows298Rows index lo (by change b < 301; exact hi) depthSevenTupleReplay278Rows298Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum278 : boundaryRowsCovered 1180 7 278 278 := by
  intro x b lo hi row index
  have first : x = 278 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 278 b).mp row
  by_cases cut278 : b < 282
  · exact sevenTupleReplayMinimum278Rows278 b (by omega) cut278 index
  by_cases cut282 : b < 286
  · exact sevenTupleReplayMinimum278Rows282 b (by omega) cut282 index
  by_cases cut286 : b < 290
  · exact sevenTupleReplayMinimum278Rows286 b (by omega) cut286 index
  by_cases cut290 : b < 294
  · exact sevenTupleReplayMinimum278Rows290 b (by omega) cut290 index
  by_cases cut294 : b < 298
  · exact sevenTupleReplayMinimum278Rows294 b (by omega) cut294 index
  exact sevenTupleReplayMinimum278Rows298 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay279Rows279Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b777710beb24300b861700bc2b10b97142b2b64610b2b66100bb617000b62b00bb24307717820664163066134207b818606461720bb616b0b6b2b10066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710be2b41000b86300bd62b0b2b6610b7744100bb617000bb63000b62b000bb7200bb243b742b41006617200b862b006416307bb18600613420bb2b4100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b771007cb9607db77100b77610b2b661006616300b777100bb61700661720b77661000b62b00641630b7746100bb24300613420b77761077178200019630b6b2b10007dcb000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay279Rows279Checked : sevenTupleReplayBlockCheck 279 279 depthSevenTupleReplay279Rows279Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum279Rows279 (b : ℕ) (lo : 279 ≤ b) (hi : b < 283)
    (index : Fin (boundaryRowWidth 1180 279 b)) :
    canEmptyWithin 7 ![279, b, b + index.val, 1180 - 279 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 279 b 279 depthSevenTupleReplay279Rows279Rows index lo (by change b < 283; exact hi) depthSevenTupleReplay279Rows279Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay279Rows283Rows : Array ℕ := #[
  0x773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661,
  0x7cdb10077db10000b710b2b66100641630077172000b863000b77100bb61700613420beb243000b97200b7761000b62b000196300b8b630bb616b00b777100bb243000061700bb7920b6b2b10b7766100616970000006,
  0xb0007db1007db410000b7103e7741007db71000b74100bb6170be2b41000b771000bb63000196300b7441000b62b0662b4100b7761000bb72000061700b774100bb243000616b00b777100bedeb0000006,
  0x7ddb10b3e77100b86170000b710beb34200bb6170076172000196300bbc7200bc2b1000b77100b8863000b62b00771630000617003ddcb0b9714200b776100b978200bb24300771720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay279Rows283Checked : sevenTupleReplayBlockCheck 279 283 depthSevenTupleReplay279Rows283Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum279Rows283 (b : ℕ) (lo : 283 ≤ b) (hi : b < 287)
    (index : Fin (boundaryRowWidth 1180 279 b)) :
    canEmptyWithin 7 ![279, b, b + index.val, 1180 - 279 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 279 b 283 depthSevenTupleReplay279Rows283Rows index lo (by change b < 287; exact hi) depthSevenTupleReplay279Rows283Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay279Rows287Rows : Array ℕ := #[
  0x73866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
  0x1444461144446114444611444461144446114444611444461144446114444611444461144446114444611444461144446114444611444461144446114444611444461,
  0xb00bb6170662b410077db10bbb6170000b71000bb6300006170be2b4100bc2b1000b741000b62b000616b007416307bb186000b771000bb720000006,
  0xbe716000b8630beb342077196300006170000b7100071720bb616b00b8b6300bb863000b62b0b3e771000b9720beb24300779170000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay279Rows287Checked : sevenTupleReplayBlockCheck 279 287 depthSevenTupleReplay279Rows287Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum279Rows287 (b : ℕ) (lo : 287 ≤ b) (hi : b < 291)
    (index : Fin (boundaryRowWidth 1180 279 b)) :
    canEmptyWithin 7 ![279, b, b + index.val, 1180 - 279 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 279 b 287 depthSevenTupleReplay279Rows287Rows index lo (by change b < 291; exact hi) depthSevenTupleReplay279Rows287Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay279Rows291Rows : Array ℕ := #[
  0x7d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d73861,
  0x7160beb342076791700be71600bc71600779170000b71066d17200bc2b1000b62b07b818600749170000006,
  0xb007ddb1000bb630000716000616b00be71600bd62b0000b710be2b41000b62b06464610000006,
  0xbeb342007cdb10007db10066d160077db1000071600be7160000b71000b62b0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay279Rows291Checked : sevenTupleReplayBlockCheck 279 291 depthSevenTupleReplay279Rows291Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum279Rows291 (b : ℕ) (lo : 291 ≤ b) (hi : b < 295)
    (index : Fin (boundaryRowWidth 1180 279 b)) :
    canEmptyWithin 7 ![279, b, b + index.val, 1180 - 279 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 279 b 291 depthSevenTupleReplay279Rows291Rows index lo (by change b < 295; exact hi) depthSevenTupleReplay279Rows291Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay279Rows295Rows : Array ℕ := #[
  0x719600071960007196000719600071960007196000719600071960007196,
  0xb886300b8b630079816000bc72007199600be9720000006,
  0x14444101444410144441014444101444410144441,
  0x7199860286671006dd170000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay279Rows295Checked : sevenTupleReplayBlockCheck 279 295 depthSevenTupleReplay279Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum279Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 279 b)) :
    canEmptyWithin 7 ![279, b, b + index.val, 1180 - 279 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 279 b 295 depthSevenTupleReplay279Rows295Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay279Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay279Rows299Rows : Array ℕ := #[
  0x77d386177d386177d3861,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay279Rows299Checked : sevenTupleReplayBlockCheck 279 299 depthSevenTupleReplay279Rows299Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum279Rows299 (b : ℕ) (lo : 299 ≤ b) (hi : b < 301)
    (index : Fin (boundaryRowWidth 1180 279 b)) :
    canEmptyWithin 7 ![279, b, b + index.val, 1180 - 279 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 279 b 299 depthSevenTupleReplay279Rows299Rows index lo (by change b < 301; exact hi) depthSevenTupleReplay279Rows299Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum279 : boundaryRowsCovered 1180 7 279 279 := by
  intro x b lo hi row index
  have first : x = 279 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 279 b).mp row
  by_cases cut279 : b < 283
  · exact sevenTupleReplayMinimum279Rows279 b (by omega) cut279 index
  by_cases cut283 : b < 287
  · exact sevenTupleReplayMinimum279Rows283 b (by omega) cut283 index
  by_cases cut287 : b < 291
  · exact sevenTupleReplayMinimum279Rows287 b (by omega) cut287 index
  by_cases cut291 : b < 295
  · exact sevenTupleReplayMinimum279Rows291 b (by omega) cut291 index
  by_cases cut295 : b < 299
  · exact sevenTupleReplayMinimum279Rows295 b (by omega) cut295 index
  exact sevenTupleReplayMinimum279Rows299 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay280Rows280Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610be2b41002889600b934200b82430003cc70b2b66100bb617000b62b00bb2430771782003dddb06161430b682b1064416306171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b777100beb720b776610b2b6610b7746100bb617000bb63000b62b006616300bb24300661720771782006416300bbb630061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b771002889600b861700b776100b934200bc2b100bb61700b8243073dbb6000b62b07db2b1069616300bb243003dddb0b682b100019636926b610697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay280Rows280Checked : sevenTupleReplayBlockCheck 280 280 depthSevenTupleReplay280Rows280Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum280Rows280 (b : ℕ) (lo : 280 ≤ b) (hi : b < 284)
    (index : Fin (boundaryRowWidth 1180 280 b)) :
    canEmptyWithin 7 ![280, b, b + index.val, 1180 - 280 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 280 b 280 depthSevenTupleReplay280Rows280Rows index lo (by change b < 284; exact hi) depthSevenTupleReplay280Rows280Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay280Rows284Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410b2b661000b77100be2b1006416300bb61700b7761000bb6300b7741000b62b00b7771000bb72000196300bb2430b77661b742b4100006170771782000616b0012ccb0000006,
  0x74386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661,
  0x7436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861,
  0x7ddb100741630b3e7710000b7100bb617000196300b93420be2b4100761720bbd243000b771000b62b000061700b82430b8394200771630b682b100b776100bb2430000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay280Rows284Checked : sevenTupleReplayBlockCheck 280 284 depthSevenTupleReplay280Rows284Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum280Rows284 (b : ℕ) (lo : 284 ≤ b) (hi : b < 288)
    (index : Fin (boundaryRowWidth 1180 280 b)) :
    canEmptyWithin 7 ![280, b, b + index.val, 1180 - 280 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 280 b 284 depthSevenTupleReplay280Rows284Rows index lo (by change b < 288; exact hi) depthSevenTupleReplay280Rows284Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay280Rows288Rows : Array ℕ := #[
  0xb007ccb10007cb100bb6170000b710b3e7710077cb1000bb63000b7410642eb10000617000b62b000b771000b2b1000616b000bb7200b74410b742b10000006,
  0xbc71600bb617000b8630777db10000b7100b9342b682b61000061700bc2b100b8b63000b62b000b97207b8186000b77100b82430b682b10000006,
  0x743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861,
  0x7cddb100be71600006170bec2b100b93420000b7107679170be2b410007172000b62b007791707bb1860b3e7710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay280Rows288Checked : sevenTupleReplayBlockCheck 280 288 depthSevenTupleReplay280Rows288Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum280Rows288 (b : ℕ) (lo : 288 ≤ b) (hi : b < 292)
    (index : Fin (boundaryRowWidth 1180 280 b)) :
    canEmptyWithin 7 ![280, b, b + index.val, 1180 - 280 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 280 b 288 depthSevenTupleReplay280Rows288Rows index lo (by change b < 292; exact hi) depthSevenTupleReplay280Rows288Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay280Rows292Rows : Array ℕ := #[
  0x766381076638107663810766381076638107663810766381076638107663810766381076638107663810766381,
  0x7dcdb10077917000071600b934200be71600749170000b710be2b41000b62b07bb1860000006,
  0x1746661174666117466611746661174666117466611746661174666117466611746661,
  0x71960007196000719600071960007196000719600071960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay280Rows292Checked : sevenTupleReplayBlockCheck 280 292 depthSevenTupleReplay280Rows292Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum280Rows292 (b : ℕ) (lo : 292 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 280 b)) :
    canEmptyWithin 7 ![280, b, b + index.val, 1180 - 280 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 280 b 292 depthSevenTupleReplay280Rows292Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay280Rows292Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay280Rows296Rows : Array ℕ := #[
  0x1766441176644117664411766441176644117664411766441,
  0x7199600b93420719986006dc170000006,
  0x692c741692c741692c741692c741,
  0xb93420000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay280Rows296Checked : sevenTupleReplayBlockCheck 280 296 depthSevenTupleReplay280Rows296Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum280Rows296 (b : ℕ) (lo : 296 ≤ b) (hi : b < 300)
    (index : Fin (boundaryRowWidth 1180 280 b)) :
    canEmptyWithin 7 ![280, b, b + index.val, 1180 - 280 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 280 b 296 depthSevenTupleReplay280Rows296Rows index lo (by change b < 300; exact hi) depthSevenTupleReplay280Rows296Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay280Rows300Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay280Rows300Checked : sevenTupleReplayBlockCheck 280 300 depthSevenTupleReplay280Rows300Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum280Rows300 (b : ℕ) (lo : 300 ≤ b) (hi : b < 301)
    (index : Fin (boundaryRowWidth 1180 280 b)) :
    canEmptyWithin 7 ![280, b, b + index.val, 1180 - 280 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 280 b 300 depthSevenTupleReplay280Rows300Rows index lo (by change b < 301; exact hi) depthSevenTupleReplay280Rows300Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum280 : boundaryRowsCovered 1180 7 280 280 := by
  intro x b lo hi row index
  have first : x = 280 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 280 b).mp row
  by_cases cut280 : b < 284
  · exact sevenTupleReplayMinimum280Rows280 b (by omega) cut280 index
  by_cases cut284 : b < 288
  · exact sevenTupleReplayMinimum280Rows284 b (by omega) cut284 index
  by_cases cut288 : b < 292
  · exact sevenTupleReplayMinimum280Rows288 b (by omega) cut288 index
  by_cases cut292 : b < 296
  · exact sevenTupleReplayMinimum280Rows292 b (by omega) cut292 index
  by_cases cut296 : b < 300
  · exact sevenTupleReplayMinimum280Rows296 b (by omega) cut296 index
  exact sevenTupleReplayMinimum280Rows300 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay281Rows281Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b77771000b863000b972b2b64610b2b66100bb617000b62b00bb243077178200b218300b8b6300bb79206171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b7444100bc2b10b7764100bb617000bb63000b62b000bb7200bb24302b6641006416300b82b100613420b6b2b100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b77100661630b2b66100b7761006617200bb61700b77710064163000b62b0b77661006134200bb2430b77461000196307717820b6b2b1000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay281Rows281Checked : sevenTupleReplayBlockCheck 281 281 depthSevenTupleReplay281Rows281Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum281Rows281 (b : ℕ) (lo : 281 ≤ b) (hi : b < 285)
    (index : Fin (boundaryRowWidth 1180 281 b)) :
    canEmptyWithin 7 ![281, b, b + index.val, 1180 - 281 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 281 b 281 depthSevenTupleReplay281Rows281Rows index lo (by change b < 285; exact hi) depthSevenTupleReplay281Rows281Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay281Rows285Rows : Array ℕ := #[
  0x77368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861,
  0x7cdb10077db10000b7100b86170077163006134200bb617000b77100bc2b100771720001963000b62b00b77610bb616b07b8186000061700bb24300b77710b6b2b100616970000006,
  0xb0007db1007db410000b71026b64100bb617000b7410001963000bb63000b7710662b41000b62b00b74410000617000bb7200b7761000616b00bb24300b77410000006,
  0x73866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay281Rows285Checked : sevenTupleReplayBlockCheck 281 285 depthSevenTupleReplay281Rows285Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum281Rows285 (b : ℕ) (lo : 285 ≤ b) (hi : b < 289)
    (index : Fin (boundaryRowWidth 1180 281 b)) :
    canEmptyWithin 7 ![281, b, b + index.val, 1180 - 281 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 281 b 285 depthSevenTupleReplay281Rows285Rows index lo (by change b < 289; exact hi) depthSevenTupleReplay281Rows285Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay281Rows289Rows : Array ℕ := #[
  0x7763810776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381,
  0xbb6170007db10beb34200071720000b710000617073dbb6007db710019963000b62b07db7610692b6107db2b1000b7710000006,
  0xb00be7160beb3420000617000bb630000b7100bd62b0007172000616b000b62b000b741006169700b862b0000006,
  0x6170beb34200be71600bc716003db820000b71007791700bc2b1000b62b07b818600071720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay281Rows289Checked : sevenTupleReplayBlockCheck 281 289 depthSevenTupleReplay281Rows289Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum281Rows289 (b : ℕ) (lo : 289 ≤ b) (hi : b < 293)
    (index : Fin (boundaryRowWidth 1180 281 b)) :
    canEmptyWithin 7 ![281, b, b + index.val, 1180 - 281 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 281 b 289 depthSevenTupleReplay281Rows289Rows index lo (by change b < 293; exact hi) depthSevenTupleReplay281Rows289Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay281Rows293Rows : Array ℕ := #[
  0xb007dcb1000bb630007cb1000616b0bbe7160000b710be2b41000b62b0077cb10000006,
  0x64d16000bc720066d1600b8b63000071600be7160000b71000b62b0000006,
  0x71960007196000719600071960007196000719600071960007196,
  0x692b61007cdb10007db100719960077db10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay281Rows293Checked : sevenTupleReplayBlockCheck 281 293 depthSevenTupleReplay281Rows293Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum281Rows293 (b : ℕ) (lo : 293 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 281 b)) :
    canEmptyWithin 7 ![281, b, b + index.val, 1180 - 281 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 281 b 293 depthSevenTupleReplay281Rows293Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay281Rows293Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay281Rows297Rows : Array ℕ := #[
  0xb00bbb63000be7200be62b0000006,
  0xb9b8630bb24d30000006,
  0xb0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay281Rows297Checked : sevenTupleReplayBlockCheck 281 297 depthSevenTupleReplay281Rows297Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum281Rows297 (b : ℕ) (lo : 297 ≤ b) (hi : b < 300)
    (index : Fin (boundaryRowWidth 1180 281 b)) :
    canEmptyWithin 7 ![281, b, b + index.val, 1180 - 281 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 281 b 297 depthSevenTupleReplay281Rows297Rows index lo (by change b < 300; exact hi) depthSevenTupleReplay281Rows297Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum281 : boundaryRowsCovered 1180 7 281 281 := by
  intro x b lo hi row index
  have first : x = 281 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 281 b).mp row
  by_cases cut281 : b < 285
  · exact sevenTupleReplayMinimum281Rows281 b (by omega) cut281 index
  by_cases cut285 : b < 289
  · exact sevenTupleReplayMinimum281Rows285 b (by omega) cut285 index
  by_cases cut289 : b < 293
  · exact sevenTupleReplayMinimum281Rows289 b (by omega) cut289 index
  by_cases cut293 : b < 297
  · exact sevenTupleReplayMinimum281Rows293 b (by omega) cut293 index
  exact sevenTupleReplayMinimum281Rows297 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay282Rows282Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610be2b4100b861700bc2b10b971420b2b66100bb617000b62b00bb24307717820646172064416306171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b2b661000b97200bb617000bb63000b62b006617200bb2430064163077178200bbb6300bb62b00019630662b410000617000616b0000006,
  0x7db10000b71007db710066163000b7710b2b661006617200b776100bb617006416300b7771000b62b00613420b7766100bb24300019630b774610771782000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay282Rows282Checked : sevenTupleReplayBlockCheck 282 282 depthSevenTupleReplay282Rows282Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum282Rows282 (b : ℕ) (lo : 282 ≤ b) (hi : b < 286)
    (index : Fin (boundaryRowWidth 1180 282 b)) :
    canEmptyWithin 7 ![282, b, b + index.val, 1180 - 282 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 282 b 282 depthSevenTupleReplay282Rows282Rows index lo (by change b < 286; exact hi) depthSevenTupleReplay282Rows282Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay282Rows286Rows : Array ℕ := #[
  0x377668137766813776681377668137766813776681377668137766813776681377668137766813776681377668137766813776681377668137766813776681377668137766813776681,
  0x7cdb10077db10000b710061342000b86300bb6170077163000b7710001963000b972000b62b007717200b7761000061707bb18600bb24300bb79200b77710000006,
  0xb0007db1007db410000b7100bb6170001963000b741000bb6300beb72000b771000b62b000061700bbb63000bb72000616b00b776100bb2430000006,
  0x7ddb1000196300bb6170000b710b3e77100741630be2b4100bc2b10000617000b62b000b77107b8186007417200b21830b971420000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay282Rows286Checked : sevenTupleReplayBlockCheck 282 286 depthSevenTupleReplay282Rows286Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum282Rows286 (b : ℕ) (lo : 286 ≤ b) (hi : b < 290)
    (index : Fin (boundaryRowWidth 1180 282 b)) :
    canEmptyWithin 7 ![282, b, b + index.val, 1180 - 282 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 282 b 286 depthSevenTupleReplay282Rows286Rows index lo (by change b < 290; exact hi) depthSevenTupleReplay282Rows286Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay282Rows290Rows : Array ℕ := #[
  0xb00bb6170007cb10774db10000b71000bb6300006170b3e771000b741000b62b000616b000b2b1000b771000bb720000006,
  0xbe7160007db10bbe71600006170000b7100071720019963007db71000b62b0692b6107db76100779170000006,
  0xb000061700be716000bb6300be62b0000b71000616b00bc2b1000b62b0007172000b7410000006,
  0xbc720000716007791700be71600b8b630000b710be2b41000b62b00bbc720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay282Rows290Checked : sevenTupleReplayBlockCheck 282 290 depthSevenTupleReplay282Rows290Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum282Rows290 (b : ℕ) (lo : 290 ≤ b) (hi : b < 294)
    (index : Fin (boundaryRowWidth 1180 282 b)) :
    canEmptyWithin 7 ![282, b, b + index.val, 1180 - 282 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 282 b 290 depthSevenTupleReplay282Rows290Rows index lo (by change b < 294; exact hi) depthSevenTupleReplay282Rows290Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay282Rows294Rows : Array ℕ := #[
  0x164444116444411644441164444116444411644441164444116444411644441,
  0x7196000719600071960007196000719600071960007196,
  0xb007ddb100bbb63000bc7200bbe720000006,
  0x61697007cdb10007db10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay282Rows294Checked : sevenTupleReplayBlockCheck 282 294 depthSevenTupleReplay282Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum282Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 282 b)) :
    canEmptyWithin 7 ![282, b, b + index.val, 1180 - 282 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 282 b 294 depthSevenTupleReplay282Rows294Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay282Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay282Rows298Rows : Array ℕ := #[
  0xb0642eb10000006,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay282Rows298Checked : sevenTupleReplayBlockCheck 282 298 depthSevenTupleReplay282Rows298Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum282Rows298 (b : ℕ) (lo : 298 ≤ b) (hi : b < 300)
    (index : Fin (boundaryRowWidth 1180 282 b)) :
    canEmptyWithin 7 ![282, b, b + index.val, 1180 - 282 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 282 b 298 depthSevenTupleReplay282Rows298Rows index lo (by change b < 300; exact hi) depthSevenTupleReplay282Rows298Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum282 : boundaryRowsCovered 1180 7 282 282 := by
  intro x b lo hi row index
  have first : x = 282 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 282 b).mp row
  by_cases cut282 : b < 286
  · exact sevenTupleReplayMinimum282Rows282 b (by omega) cut282 index
  by_cases cut286 : b < 290
  · exact sevenTupleReplayMinimum282Rows286 b (by omega) cut286 index
  by_cases cut290 : b < 294
  · exact sevenTupleReplayMinimum282Rows290 b (by omega) cut290 index
  by_cases cut294 : b < 298
  · exact sevenTupleReplayMinimum282Rows294 b (by omega) cut294 index
  exact sevenTupleReplayMinimum282Rows298 b (by omega) (by omega) index

end OMA.S_oeis_a383586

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

theorem depthSevenBoundaryHigh : boundaryRowsCovered 1180 7 278 295 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthSevenBoundaryMinimum278 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum279 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum280 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum281 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum282 _ b (by decide) (by decide) row index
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
