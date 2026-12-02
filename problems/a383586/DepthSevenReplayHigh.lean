namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows270Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b7777100b8992007e9c70194b920beb6170be2b41003dcdb0b9614300b861700bc2b10b971420029986007999600bbee700298960b2b66100bb617000b62b00bb243077178277183420bbe8610b8394200288860b9b61707b8186029989600bb863066617206641630bb2b410006dd706461720033cdb00003c70066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b744410b776610b7764100beb6300be62b00beb720b77741000b86300bd62b000b97203cccb106661630b2b661066617200bb617000bb63000b62b000bb7200bb2430003dcb0771782002888600b29e700b8b6300b862b00bb7920007ecb006616300bb62b006617202b664100641630b7eeb10061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b77100033c1006998600b77610003ec7000699200b7771033c7610be2b410b77661033c77100299860b774610b2b66100298960007ddb00bb61706441630003cdb000b62b07db2b17db2b4100bb24300661630b83942077178200661720077ddb0007dd7006416300716db069616300613420bb2b41069617200019630033cdb0697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows270Checked : sevenTupleReplayBlockCheck 270 270 depthSevenTupleReplay270Rows270Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows270 (b : ℕ) (lo : 270 ≤ b) (hi : b < 274)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 270 depthSevenTupleReplay270Rows270Rows index lo (by change b < 274; exact hi) depthSevenTupleReplay270Rows270Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows274Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710777cb100b7441003cccb00b7761b2b646100b7741007999600b77710b2b66100bc2b100298960b7766100bb6170066163000bb630b77461000b62b0066172000bb720b7776100bb2430064163b742b410b777710771782006134202b8ee7026b64100b3ec700019630033ce70662b4100669d7000061702b6dd3000616b03ceb610000006,
  0x3cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd79203cd792,
  0xb0007db1007db410000b7107db441007db71000b74107db76100beb63000b7710b2b661006617200b744107db77100beb7200b776100bb617006416300b7741000bb63073dbb600b7771000b62b006134207db2b1000bb72026b6410003dcb00bb243000196300bbb630014ddb0662b4100bb62b077178200006170b774410019963000616b0692b610b7eeb10000006,
  0x7ddb1077cdb100771720000b7100661720beb61700799960b2b66100b86170029986000b77100641630be2b41003dcdb00bb61700bc2b1074617200b7761006134200669d70b9b617000b62b0003cdb0bbb61700b77710001963007e9c707b818600bb243028988607171420b77661000061700b7dd3b82b77100716db06661cb0bb2b410b774610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows274Checked : sevenTupleReplayBlockCheck 270 274 depthSevenTupleReplay270Rows274Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows274 (b : ℕ) (lo : 274 ≤ b) (hi : b < 278)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 274 depthSevenTupleReplay270Rows274Rows index lo (by change b < 278; exact hi) depthSevenTupleReplay270Rows274Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows278Rows : Array ℕ := #[
  0xb007ccb10007cb10774db10000b710b2b66100641630003ce7000b741003cccb00771720029896000b77100bb6170061342003ddcb00b7441000bb63000b9720642eb100b7761000b62b0001963000b2b100b7741000bb7200bb8630003dcb00b777100bb24300006170b9bb6300bb792b742b41000616b00b29e70b7766107717820000006,
  0x1444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661144466114446611444661,
  0x146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461146446114644611464461,
  0x613420beb6170b3e771002998600b9bb60000b710029896000b86300bb61700033c1007617200019630be2b41003dcdb0bb96170028886000b7710664661000b972000b62b00b8b63007716300006170289886000bde707bb816077777100b77610664641032b7c100bb24300bb79200771720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows278Checked : sevenTupleReplayBlockCheck 270 278 depthSevenTupleReplay270Rows278Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows278 (b : ℕ) (lo : 278 ≤ b) (hi : b < 282)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 278 depthSevenTupleReplay270Rows278Rows index lo (by change b < 282; exact hi) depthSevenTupleReplay270Rows278Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows282Rows : Array ℕ := #[
  0x164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641164464116446411644641,
  0x2998600b861702428410029896000196300bb6170000b710b3e77100741630b9b61700033c10bbb6170be2b41003dcdb00bc2b10299896002282b0000617000b62b000b771028988600741720003cdb0003ec707bb18600bed2b0b8b992064664100bbe8107679170000006,
  0xb000196300beb63077cdb100bb617000b86303e76410000b710662b4100be62b0b3e771000bb6300bd62b0074163000b741000061700beb7200b8b63000b62b000b97200bbb63000b771000616b077196300b862b000bb7207679170003dcb00b74410000006,
  0x1764661176466117646611764661176466117646611764661176466117646611764661176466117646611764661176466117646611764661176466117646611764661176466117646611764661176466117646611764661176466117646611764661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows282Checked : sevenTupleReplayBlockCheck 270 282 depthSevenTupleReplay270Rows282Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows282 (b : ℕ) (lo : 282 ≤ b) (hi : b < 286)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 282 depthSevenTupleReplay270Rows282Rows index lo (by change b < 286; exact hi) depthSevenTupleReplay270Rows282Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows286Rows : Array ℕ := #[
  0xb00bb617007ccb138386610007cb168e2b6100071720be2cb10000b71000bb630000617007dcdb0077cb10642eb100bc2b10b3e771000b741000b62b000616b068e2b10286661000b2b1007416307cb2b1000b771000bb720000006,
  0xbe7160b6bb92000b86300bbbb60bbe7160644641002888600006170000b71000717207cb99607647710be2b4100b8b63002282b0767917000b62b0b3e7710b9b863000b9720007ddb0b839420003cdb00779170000006,
  0x14446101444610144461014446101444610144461014446101444610144461014446101444610144461014446101444610144461014446101444610144461014446101444610144461014446101444610144461,
  0xbee71600b8992000061700be716066d17200bc7160bbe716074196307679170000b71076691702898860be2b4100bc2b10077917000b62b0007172024446107bb186006ddd703446710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows286Checked : sevenTupleReplayBlockCheck 270 286 depthSevenTupleReplay270Rows286Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows286 (b : ℕ) (lo : 286 ≤ b) (hi : b < 290)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 286 depthSevenTupleReplay270Rows286Rows index lo (by change b < 290; exact hi) depthSevenTupleReplay270Rows286Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows290Rows : Array ℕ := #[
  0x14644101464410146441014644101464410146441014644101464410146441014644101464410146441014644101464410146441014644101464410146441014644101464410146441,
  0x28886007ddb100007160007db10019963007791700be7160699e710bbe71607d41720000b710692b610be2b410074917000b62b006664107bb186007db710000006,
  0xb00779170646d16000bb6300bbe720000716000616b00be62b00be71600bb86300bbb630000b71002282b00bc2b1000b62b003ddcb03e74410000006,
  0x749170344761000bc720066d160bd77710bec2b100b8b6300007160bee71600be7160bbe7160000b710be2b41000b62b07bb1860000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows290Checked : sevenTupleReplayBlockCheck 270 290 depthSevenTupleReplay270Rows290Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows290 (b : ℕ) (lo : 290 ≤ b) (hi : b < 294)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 290 depthSevenTupleReplay270Rows290Rows index lo (by change b < 294; exact hi) depthSevenTupleReplay270Rows290Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows294Rows : Array ℕ := #[
  0xb000bb63000616b007ccb10007db1073dbb60007cb10642eb1007db410774db1000071600be7160000b71000b62b0000006,
  0x7196000719600071960007196000719600071960007196000719600071960007196000719600071960007196,
  0xb000be72003e74100b8b630be6d2b00bbb6300be62b00bbe7200bd62b007199607199860000006,
  0x11416001141600114160011416001141600114160011416001141600114160011416,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows294Checked : sevenTupleReplayBlockCheck 270 294 depthSevenTupleReplay270Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 294 depthSevenTupleReplay270Rows294Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay270Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows298Rows : Array ℕ := #[
  0xb07ddcb1007ddb1000be72006dc1707199860bb66610007cb10000006,
  0xbb863006dd1707199860bb8b630bc776102b98920000006,
  0x17646101764610176461017646101764610176461,
  0x2867710149b8207197d60000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows298Checked : sevenTupleReplayBlockCheck 270 298 depthSevenTupleReplay270Rows298Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows298 (b : ℕ) (lo : 298 ≤ b) (hi : b < 302)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 298 depthSevenTupleReplay270Rows298Rows index lo (by change b < 302; exact hi) depthSevenTupleReplay270Rows298Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay270Rows302Rows : Array ℕ := #[
  0xb0642eb10000006,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay270Rows302Checked : sevenTupleReplayBlockCheck 270 302 depthSevenTupleReplay270Rows302Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum270Rows302 (b : ℕ) (lo : 302 ≤ b) (hi : b < 304)
    (index : Fin (boundaryRowWidth 1180 270 b)) :
    canEmptyWithin 7 ![270, b, b + index.val, 1180 - 270 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 270 b 302 depthSevenTupleReplay270Rows302Rows index lo (by change b < 304; exact hi) depthSevenTupleReplay270Rows302Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum270 : boundaryRowsCovered 1180 7 270 270 := by
  intro x b lo hi row index
  have first : x = 270 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 270 b).mp row
  by_cases cut270 : b < 274
  · exact sevenTupleReplayMinimum270Rows270 b (by omega) cut270 index
  by_cases cut274 : b < 278
  · exact sevenTupleReplayMinimum270Rows274 b (by omega) cut274 index
  by_cases cut278 : b < 282
  · exact sevenTupleReplayMinimum270Rows278 b (by omega) cut278 index
  by_cases cut282 : b < 286
  · exact sevenTupleReplayMinimum270Rows282 b (by omega) cut282 index
  by_cases cut286 : b < 290
  · exact sevenTupleReplayMinimum270Rows286 b (by omega) cut286 index
  by_cases cut290 : b < 294
  · exact sevenTupleReplayMinimum270Rows290 b (by omega) cut290 index
  by_cases cut294 : b < 298
  · exact sevenTupleReplayMinimum270Rows294 b (by omega) cut294 index
  by_cases cut298 : b < 302
  · exact sevenTupleReplayMinimum270Rows298 b (by omega) cut298 index
  exact sevenTupleReplayMinimum270Rows302 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows271Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b7777177b6661003db82b7746610beb3420beb24300688820b6816300b934200b82430761782b2b6661b2b66410007ee30b2b66100bb617000b62b00bb2430771782000bdc7013c88200b2183018888200be2cb0b682b1066616306661720bb616b0b6b2b100bdd6b0646172064416306171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b744410b776610b776410b774610be2b410b777610b7774100b93420bc2b4100b8243bbe2b410b2b661b642b6100bb617000bb63000b62b000bb7200bb243000bdd3077178262b664106441630011ccb0b682b10bbb617006616307bb18600661720bb2b410064163662b4410061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b771000bed307db77100b77617db74610b9614300b77710b6816300b8617000b86300b934200bc2b10b2b66100b82430b9714200bb61700bb9b2073dbb6000b62b07db2b17db2b4100bb2430b9b617b682b61006617207b81860b682b10064163b82b771001c2cb006134200b3ec70696172000196303ccb410697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows271Checked : sevenTupleReplayBlockCheck 271 271 depthSevenTupleReplay271Rows271Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows271 (b : ℕ) (lo : 271 ≤ b) (hi : b < 275)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 271 depthSevenTupleReplay271Rows271Rows index lo (by change b < 275; exact hi) depthSevenTupleReplay271Rows271Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows275Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710777cb100b744100beb6300b776100be62b00b774100beb7200b7771be2b7410b7444106b998600bb617002c1c7000bb630642eb1000b62b000b2b1000bb720b742b100bb243b7442b10b77741bb2b641006134200bbb63026b64100bb62b000196300bb7b20bb2b41bb2b74100006170073dcb000616b26b28610000006,
  0x7cdb10077db10000b7107cdb710747163077db710bec2b1000b7710b681630beb34200661630b2b66100b776100b93420beb243006617200bb61700b777100b82430066dcb0064163000b62b0b7766107617820777163006134200bb2430b774610bb616b0b682b1000196307717820b777610b6b2b10007ecb000061700114c30b77771019986300616970000006,
  0x7738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661,
  0x7ddb1077cdb100661720000b7100771720b681630b2b661007cb960beb3420064163000b771071614300b934200bb61700b9bb20beb243006134200b7761074617200b8243000b62bb682b6100b6497000196300b77710bb616b076178200bb2430b682b10b8bbb200006170b776610b6b2b10bb628307717820beeb616992b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows275Checked : sevenTupleReplayBlockCheck 271 275 depthSevenTupleReplay271Rows275Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows275 (b : ℕ) (lo : 275 ≤ b) (hi : b < 279)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 275 depthSevenTupleReplay271Rows275Rows index lo (by change b < 279; exact hi) depthSevenTupleReplay271Rows275Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows279Rows : Array ℕ := #[
  0x7438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661,
  0x7ccdb10007db10b6816300069920000b7100b8617006696b007db71000b8632ee7cb100bb61700b93420007ed3000b77100bc2b10b9b6170001963000b972b682b61000b62b00b824300b8b6300b77610b9714207b818600006170007ee30b682b100bb243074178200bb79200b7771077db42b82b7710000006,
  0xb007cdb107cdb410077db106666610000b71077db410076172026b64100bb617000b74100b93420be2b410001963000bb63000b7710bc2b4100771630662b41000b62b00b744100b8243be2b7710000617000bb7200b776107bb1860077172000616b00bb24300b774100616970b82b410000006,
  0x7cddb1007416307d7db10b3e7710007de30000b710beb34200bb617003db82000196300b93420038882007617207cb996b3e7671007dcc7000b7710beb243000b62b0bb616b000061700b82430bbe8610077163066bde300b21830b682b100b776100bbe8100bb2430b6b2b10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows279Checked : sevenTupleReplayBlockCheck 271 279 depthSevenTupleReplay271Rows279Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows279 (b : ℕ) (lo : 279 ≤ b) (hi : b < 283)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 279 depthSevenTupleReplay271Rows279Rows index lo (by change b < 283; exact hi) depthSevenTupleReplay271Rows279Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows283Rows : Array ℕ := #[
  0x738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
  0x664441077ddb1000196301de78200bb6170beb3420000b710be9b630b3e77100b934200741630bedb72077667100bbc7200b886300006170bb616b000b62b00bb863000b7710beb7920012ccb00b8243007417207719630b682b1064664100b97820000006,
  0xb000717207ddb4100bb61706466410699e710662b410000b7103e764100b9342000bb630b3e7710be2b410000617000b74100741630bc2b41000b62b06464610beb243000616b000b77107bb18600b8243000bb720b682b100bdeeb0000006,
  0x7dddb100bb6170007db1000b8630077db1069716301de7820000b7100b934207d71630000617073dbb6007db7100bc2b100b8b630019963000b62b07db761000b97200741630692b6107db2b1000b77100b82430b682b10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows283Checked : sevenTupleReplayBlockCheck 271 283 depthSevenTupleReplay271Rows283Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows283 (b : ℕ) (lo : 283 ≤ b) (hi : b < 287)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 283 depthSevenTupleReplay271Rows283Rows index lo (by change b < 287; exact hi) depthSevenTupleReplay271Rows283Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows287Rows : Array ℕ := #[
  0x743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861,
  0x117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c82,
  0x7d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d73861,
  0x61707419630beb342b682b6100be7160bec2b100b93420bb616b066d1720000b7100779170bbd71601de7820764471000b62b07b881603db8820188bb200071720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows287Checked : sevenTupleReplayBlockCheck 271 287 depthSevenTupleReplay271Rows287Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows287 (b : ℕ) (lo : 287 ≤ b) (hi : b < 291)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 287 depthSevenTupleReplay271Rows287Rows index lo (by change b < 291; exact hi) depthSevenTupleReplay271Rows287Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows291Rows : Array ℕ := #[
  0xb07cdcb1000071600bbe72000bb630007cb100be71600be62b000616b00666610000b7100bbb630be2b410344671000b62b0077cb10bc2b4100beb720000006,
  0xb682b61007ddb100199630007db1000071600b9342007777100be71600bc7160692b610000b7107d417200bc2b1000b62b006664101de7820000006,
  0x7976441797644179764417976441797644179764417976441797644179764417976441797644179764417976441797644179764417976441,
  0xbeb3420bb616b01949b200b886300b93420064d1600be9720066d160066461000071600be7160000b71000b62b0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows291Checked : sevenTupleReplayBlockCheck 271 291 depthSevenTupleReplay271Rows291Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows291 (b : ℕ) (lo : 291 ≤ b) (hi : b < 295)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 291 depthSevenTupleReplay271Rows291Rows index lo (by change b < 295; exact hi) depthSevenTupleReplay271Rows291Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows295Rows : Array ℕ := #[
  0x7196000719600071960007196000719600071960007196000719600071960007196000719600071960007196,
  0x1998637bd3e71007cdb100b9342066d196006169700664410077db1007199607199860000006,
  0xb0079816000be7200b9342003e74100719960077661003db8200689920000006,
  0xb8b6300bb86300b93420be6d2b0007db10719996000bc720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows295Checked : sevenTupleReplayBlockCheck 271 295 depthSevenTupleReplay271Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 295 depthSevenTupleReplay271Rows295Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay271Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows299Rows : Array ℕ := #[
  0xb00bbb63007ddb10076771000be7200be62b0000006,
  0x7197d600b93420bb24d300689820000006,
  0x77d386177d386177d386177d3861,
  0xb93420000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows299Checked : sevenTupleReplayBlockCheck 271 299 depthSevenTupleReplay271Rows299Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows299 (b : ℕ) (lo : 299 ≤ b) (hi : b < 303)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 299 depthSevenTupleReplay271Rows299Rows index lo (by change b < 303; exact hi) depthSevenTupleReplay271Rows299Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay271Rows303Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay271Rows303Checked : sevenTupleReplayBlockCheck 271 303 depthSevenTupleReplay271Rows303Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum271Rows303 (b : ℕ) (lo : 303 ≤ b) (hi : b < 304)
    (index : Fin (boundaryRowWidth 1180 271 b)) :
    canEmptyWithin 7 ![271, b, b + index.val, 1180 - 271 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 271 b 303 depthSevenTupleReplay271Rows303Rows index lo (by change b < 304; exact hi) depthSevenTupleReplay271Rows303Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum271 : boundaryRowsCovered 1180 7 271 271 := by
  intro x b lo hi row index
  have first : x = 271 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 271 b).mp row
  by_cases cut271 : b < 275
  · exact sevenTupleReplayMinimum271Rows271 b (by omega) cut271 index
  by_cases cut275 : b < 279
  · exact sevenTupleReplayMinimum271Rows275 b (by omega) cut275 index
  by_cases cut279 : b < 283
  · exact sevenTupleReplayMinimum271Rows279 b (by omega) cut279 index
  by_cases cut283 : b < 287
  · exact sevenTupleReplayMinimum271Rows283 b (by omega) cut283 index
  by_cases cut287 : b < 291
  · exact sevenTupleReplayMinimum271Rows287 b (by omega) cut287 index
  by_cases cut291 : b < 295
  · exact sevenTupleReplayMinimum271Rows291 b (by omega) cut291 index
  by_cases cut295 : b < 299
  · exact sevenTupleReplayMinimum271Rows295 b (by omega) cut295 index
  by_cases cut299 : b < 303
  · exact sevenTupleReplayMinimum271Rows299 b (by omega) cut299 index
  exact sevenTupleReplayMinimum271Rows303 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows272Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b7766100699860b777610b7777100bb6c300bbc7200299960be2b4100b8b9202b9982000b863000b9720743d860be9b630beb7920007ddb0b2b66100bb617000b62b00bb24307717820bbbc7200b886300b9782029998600b8b6300bb79206661720bbb61706613420bb2b410646172064416306171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b744410b7766100beb630b7746100beb720b777610b7774100bc2b1b2b6461003dddb0b2b66100bbb8600bb617000bb63000b62b000bb7200bb2430646172077178200b21830b9616b061714200b82b1006616300bbb6300661720003ddb006416300bdd6b0061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b771066416307db77100b77610661342007999600b77710be2b41007cddb0b7766106461720b2b6610b77461064416300bb6170b77761073dbb6000b62b07db2b1006616300bb24307b881600661720007cdb0bbb61700641630b9629706961630061342692b6610bb2b4100019636926b610697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows272Checked : sevenTupleReplayBlockCheck 272 272 depthSevenTupleReplay272Rows272Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows272 (b : ℕ) (lo : 272 ≤ b) (hi : b < 276)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 272 depthSevenTupleReplay272Rows272Rows index lo (by change b < 276; exact hi) depthSevenTupleReplay272Rows272Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows276Rows : Array ℕ := #[
  0x117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c820117c82,
  0x7cdb10077db10000b7107cdb710029996077db710beb617000b771006616300b86170b2b6610be2b4100b7761006617200bc2b100bb617077124300b777100641630b97142000b62b07761720b7766100613420bbb61700bb24307b81860b77461000196300be6db077178207771720b7776100006170bb2b416692b61019986300616970000006,
  0xb0007db1007db410000b7107db441007db71000b74100661720b2b661000b77100be62b00bbc7200b7441006416300bb61700b7761662b441000bb6300b77410061342000b62b00b777107db2b1000bb720b74441000196300bb24300bbb630662b41069716300bb62b000061707717820019963000616b0692b610b774410000006,
  0x6617200299960699e710000b7107ddb710b2b66100771720064163003db82000b863000b7710be2b4100bb61707161430061342007ecdb000b97200b77610299996000b62b0bbb617000196300b8b630069ee300b777100b218300bb24307bb186000061700bb7920bb62970b776610003ee707717820bb2b410000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows276Checked : sevenTupleReplayBlockCheck 272 276 depthSevenTupleReplay272Rows276Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows276 (b : ℕ) (lo : 276 ≤ b) (hi : b < 280)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 276 depthSevenTupleReplay272Rows276Rows index lo (by change b < 280; exact hi) depthSevenTupleReplay272Rows276Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows280Rows : Array ℕ := #[
  0xb007ccb10007cb10b2b6610000b7100b9bb600771630068882000b741018bbb2006134200bb617000b771b3e774100bc2b1000bb6300b7441003dddb0001963000b62b00b7761000b2b10662b41000bb7200b77410b742b1000061700bb24300b777100be6db000616bb742b410b74441001c2cb0000006,
  0xb2b6610007db10beb61700761720000b710061342007cb96007db7107cbb9200bb61707db7610be2b410077163000b7710001963073dbb60bbb6176926b61000b62b07db7710697163007717200b7761000061707bb81607bb186001996300bb24300bbe810692b610bb628300b77710000006,
  0xb007cdb10b3e7710077db100beb630000b71026b641000b86300bb6170076172000b741000196300bd62b000bb6300beb72000b7710662b41000b972000b62b007716300b7441000061700bbb63000bb7200b862b00b7761000616b00bb62b00bb243006169700b77410000006,
  0x7cddb100bb6c300b861700741630b3e7710000b7100bb61700019630bc71720b8b6c30b9b6170be2b4100bbc7200bc2b1007617200b8863000b771000b62b000061700bb863001d4d307b81860b98b6307bb1860017ddb007716300b978200b776100bb2430000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows280Checked : sevenTupleReplayBlockCheck 272 280 depthSevenTupleReplay272Rows280Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows280 (b : ℕ) (lo : 280 ≤ b) (hi : b < 284)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 280 depthSevenTupleReplay272Rows280Rows index lo (by change b < 284; exact hi) depthSevenTupleReplay272Rows280Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows284Rows : Array ℕ := #[
  0xb007dcb10007db10007cb1000196300bb6170000b710b3e771003db820077cb1007db71000bb63000b741073dbb607db7610747cb10000617000b62b000b771069e2b1000b2b107db2b1000616b000bb7200b74410beb2b107db77107679170000006,
  0x1963077ddb1001888200bb617000b8630be6d2b0000b7107dbbb20bbb6170b3e7710bbd7160be2b41007416300006170066ddb00b8b63000b62b000b97207b8816000b771077196307bb186bb6667107679170069ee300741720000006,
  0xb007ddb100bb61700071720662b410699e710bd616b0000b7100be62b000bb6303e764100006170b3e77100bc2b1000b74100beb72000b62b00bbb63000616b07b81860767917000b771be2b741000bb7200bb62b0000006,
  0xbb617007cdb10007db106971630077db10bec2b100071720000b710000617077196307cdb710be2b41007db7100199630b3e771000b62b077db7107db7610692b6107bb18600616970074163000b7710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows284Checked : sevenTupleReplayBlockCheck 272 284 depthSevenTupleReplay272Rows284Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows284 (b : ℕ) (lo : 284 ≤ b) (hi : b < 288)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 284 depthSevenTupleReplay272Rows284Rows index lo (by change b < 288; exact hi) depthSevenTupleReplay272Rows284Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows288Rows : Array ℕ := #[
  0x17664611766461176646117664611766461176646117664611766461176646117664611766461176646117664611766461176646117664611766461176646117664611766461176646117664611766461,
  0x176666117666611766661176666117666611766661176666117666611766661176666117666611766661176666117666611766661176666117666611766661176666117666611766661,
  0xb000061700bbe720007db100be716000bb63007db410019963073dbb60000b71000616b007791700bbb630692b61000b62b007db7100beb720007172000b7410000006,
  0xbc72000071607679170bee716067444100be71600779170bbe71600b8b630000b7101d4ed30be2b41066d172000b62b007491707bb186003eee70000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows288Checked : sevenTupleReplayBlockCheck 272 288 depthSevenTupleReplay272Rows288Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows288 (b : ℕ) (lo : 288 ≤ b) (hi : b < 292)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 288 depthSevenTupleReplay272Rows288Rows index lo (by change b < 292; exact hi) depthSevenTupleReplay272Rows288Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows292Rows : Array ℕ := #[
  0xb07cdcb1007cdb1000bb6300007160007cb1000616b00be716006666100be2b10000b7126b286100bc2b1000b62b07cdb710077cb10000006,
  0x19963007ddb10066d160007db100b886300be9720000716007777100be7160bbe7160000b710be2b41000b62b00666410000006,
  0xb000bb63000616b000bc720bebb6300b8b6300be62b00bbb6300bd62b000071600be7160000b71000b62b0000006,
  0x719600071960007196000719600071960007196000719600071960007196000719600071960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows292Checked : sevenTupleReplayBlockCheck 272 292 depthSevenTupleReplay272Rows292Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows292 (b : ℕ) (lo : 292 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 292 depthSevenTupleReplay272Rows292Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay272Rows292Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows296Rows : Array ℕ := #[
  0xb000be720692b61007ccb10007db10642eb10007cb10629e6b007db410774db10000006,
  0x7981600b8b63007cdb100616970071996006644107199860077db10000006,
  0xb007199600bbb63000be72071998600be62b003e7410000006,
  0x73dbb607ccdb1006dd1702446610007db10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows296Checked : sevenTupleReplayBlockCheck 272 296 depthSevenTupleReplay272Rows296Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows296 (b : ℕ) (lo : 296 ≤ b) (hi : b < 300)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 296 depthSevenTupleReplay272Rows296Rows index lo (by change b < 300; exact hi) depthSevenTupleReplay272Rows296Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay272Rows300Rows : Array ℕ := #[
  0xb07ddcb1007ddb10be6d2b0000006,
  0xbe77710616ddb0000006,
  0xb0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay272Rows300Checked : sevenTupleReplayBlockCheck 272 300 depthSevenTupleReplay272Rows300Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum272Rows300 (b : ℕ) (lo : 300 ≤ b) (hi : b < 303)
    (index : Fin (boundaryRowWidth 1180 272 b)) :
    canEmptyWithin 7 ![272, b, b + index.val, 1180 - 272 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 272 b 300 depthSevenTupleReplay272Rows300Rows index lo (by change b < 303; exact hi) depthSevenTupleReplay272Rows300Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum272 : boundaryRowsCovered 1180 7 272 272 := by
  intro x b lo hi row index
  have first : x = 272 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 272 b).mp row
  by_cases cut272 : b < 276
  · exact sevenTupleReplayMinimum272Rows272 b (by omega) cut272 index
  by_cases cut276 : b < 280
  · exact sevenTupleReplayMinimum272Rows276 b (by omega) cut276 index
  by_cases cut280 : b < 284
  · exact sevenTupleReplayMinimum272Rows280 b (by omega) cut280 index
  by_cases cut284 : b < 288
  · exact sevenTupleReplayMinimum272Rows284 b (by omega) cut284 index
  by_cases cut288 : b < 292
  · exact sevenTupleReplayMinimum272Rows288 b (by omega) cut288 index
  by_cases cut292 : b < 296
  · exact sevenTupleReplayMinimum272Rows292 b (by omega) cut292 index
  by_cases cut296 : b < 300
  · exact sevenTupleReplayMinimum272Rows296 b (by omega) cut296 index
  exact sevenTupleReplayMinimum272Rows300 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows273Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b77771007cb96018bbb20beb3420beb243007ed1700b861700bc2b10b97142000bde3b2b6641b2b64610b2b66100bb617000b62b00bb24307717820028ee700b6497b82b6610b9b617066616306661720014ddb06613420b6b2b10646172064416306171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b744410b776610beb3420be2b410b77441000b86300bd62b000b97206b99860b2b661006899200bb617000bb63000b62b000bb7200bb243b742b410771782b77764100b8b6300b862b00661630bb616b00661720b6b2b100641630bbb2430061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b771b2b666107db77100b7761003db820beb34200b7771007dccb06461720b776610b2b66106441630b7746100bb61706171420003ccb000b62b00661630b7777100bb243006617200b2183077178200641630bb616b069616300613420b6b2b1069617200019630007ecb0697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows273Checked : sevenTupleReplayBlockCheck 273 273 depthSevenTupleReplay273Rows273Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows273 (b : ℕ) (lo : 273 ≤ b) (hi : b < 277)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 273 depthSevenTupleReplay273Rows273Rows index lo (by change b < 277; exact hi) depthSevenTupleReplay273Rows273Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows277Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710777cb100b74410beb34200b77610be2b4100b77410beb24300b77710bbe62b00bb6170028986000bb630642eb1000b62b000b2b1000bb720b742b100bb2430bbb61700613420bb616b00bbb6307bb18600019630b6b2b10662b410bb2b4100006170bbb243000616b03ccb610000006,
  0x7cdb10077db10000b7107cdb71006ddc7077db710066163000b7710beb3420b2b661000b863006617200b77610beb24300bb617000b972006416300b77710771243000b62b0066dcb00613420b7766100b8b6300bb2430bb616b00019630b7746100bb79207717820b6b2b100006170b77761001c2cb019986300616970000006,
  0xb0007db1007db410000b7107db4410066172000b7410b2b6610beb342000b77107db741006416300b744100bb617002898600b7761000bb63006134200b7741000b62b026b64100b7771000bb7200019630b7444100bb2430662b410b77661b742b4100006170b6b2b10019963000616b0692b6169238610000006,
  0x7ddb100771630699e710000b710b2b661006416300b86170beb34200771720bbd716000b77100bb617006134200bc2b10beb24307161430b9b61700b7761000b62b00019630b9714207b881600077d607b818600b777100bb2430000617032bc4100bbe810b6b2b10028ee70b7766107717820000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows277Checked : sevenTupleReplayBlockCheck 273 277 depthSevenTupleReplay273Rows277Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows277 (b : ℕ) (lo : 277 ≤ b) (hi : b < 281)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 277 depthSevenTupleReplay273Rows277Rows index lo (by change b < 281; exact hi) depthSevenTupleReplay273Rows277Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows281Rows : Array ℕ := #[
  0xb007ccb10007cb10774db10000b7100beb630077cb10beb342000b74100be62b00bb6170be2b41000b77100beb72000bb630beb24300019630bbb617000b62b068e2b100b77610bb616b000bb7200bbb63000061707bb18600bb24300bb62b000616b0b6b2b100bb2b100bb7b20000006,
  0xb3e7710007db100bb6c300613420000b7100761720beb342007db7100bb617069617207db76100bbc720001963000b77100771630beb24300b8863000b62b000bec70003ccb00bb863000061700b77610077172001996300b978200bb2430692b610b6b2b100bb7820000006,
  0xb007cdb107cdb410077db1026b6410000b710beb34200bb61700289860001963000b7410076172000bb6300bc2b10662b41000b7710beb243000b62b0bb616b000061700b74410077163000bb720b97142000616b00b776100b82b100bb2430b6b2b10000006,
  0x738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows281Checked : sevenTupleReplayBlockCheck 273 281 depthSevenTupleReplay273Rows281Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows281 (b : ℕ) (lo : 281 ≤ b) (hi : b < 285)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 281 depthSevenTupleReplay273Rows281Rows index lo (by change b < 285; exact hi) depthSevenTupleReplay273Rows281Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows285Rows : Array ℕ := #[
  0xb007dcb10007db10007cb100bb6170beb3420000b7106999860b3e7710077cb1000bb630be2b41000b7410642eb100006170747cb1000b62b0beb243000b771000b2b1000616b0777cb1000bb72066444100b74410b742b10000006,
  0x114142011414201141420114142011414201141420114142011414201141420114142011414201141420114142011414201141420114142011414201141420114142011414201141420114142011414201141420114142,
  0xb00bb6170662b41000b8630beb34200071720bdd62b0000b71000bb63000061700bd62b0be2b410bb616b00b8b63000b741000b62b000616b000b9720beb243007416300b862b000b771000bb720000006,
  0xbe716007cdb10007db10beb3420077db1077196300006170000b710007172073dbb607cdb710019963007db710767917000b62b0b3e7710692b6107db76100616970003ccb00779170000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows285Checked : sevenTupleReplayBlockCheck 273 285 depthSevenTupleReplay273Rows285Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows285 (b : ℕ) (lo : 285 ≤ b) (hi : b < 289)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 285 depthSevenTupleReplay273Rows285Rows index lo (by change b < 289; exact hi) depthSevenTupleReplay273Rows285Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows289Rows : Array ℕ := #[
  0xb00bbe7200be7160beb34200006170bbe716000bb6300be62b0000b7100be2b10642eb10be2b41000616b00bbb63000b62b00beb72000b74107bb186000b2b10beb2430000006,
  0xb86300006170beb34200be7160be6d2b066d172076791702866610000b7100b8b63003cdcb00779170b98863000b62b007edcb00071720344471000b9720000006,
  0xb00007160beb3420007db1000bb6300be716007db410077917000616b0000b7103e74410be2b4107db441000b62b0244471007db71069e2b10000006,
  0x646d160beb3420077917000071600be97200b886300be71600bc71600749170000b71003cdcb00bc2b1000b62b07b818600bbc720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows289Checked : sevenTupleReplayBlockCheck 273 289 depthSevenTupleReplay273Rows289Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows289 (b : ℕ) (lo : 289 ≤ b) (hi : b < 293)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 289 depthSevenTupleReplay273Rows289Rows index lo (by change b < 293; exact hi) depthSevenTupleReplay273Rows289Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows293Rows : Array ℕ := #[
  0xb0beb342000bb630bb616b000616b0007cb10000716006666100be7160bbe7160000b710be2b41000b62b07bb1860000006,
  0x146461014646101464610146461014646101464610146461014646101464610146461014646101464610146461,
  0x719600071960007196000719600071960007196000719600071960007196000719600071960007196,
  0xbb24d30694d1600b8b6300bb863000bc7200798160066461007199602867610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows293Checked : sevenTupleReplayBlockCheck 273 293 depthSevenTupleReplay273Rows293Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows293 (b : ℕ) (lo : 293 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 293 depthSevenTupleReplay273Rows293Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay273Rows293Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows297Rows : Array ℕ := #[
  0xb07dccb1000be7200bbb630007db100be62b0007cb100bbe720000006,
  0x719960061697007cdb107199860066441006dc170000006,
  0x16464101646410164641016464101646410164641,
  0x24466107ccdb10bb24d30000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows297Checked : sevenTupleReplayBlockCheck 273 297 depthSevenTupleReplay273Rows297Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows297 (b : ℕ) (lo : 297 ≤ b) (hi : b < 301)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 297 depthSevenTupleReplay273Rows297Rows index lo (by change b < 301; exact hi) depthSevenTupleReplay273Rows297Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay273Rows301Rows : Array ℕ := #[
  0xb0642eb10000006,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay273Rows301Checked : sevenTupleReplayBlockCheck 273 301 depthSevenTupleReplay273Rows301Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum273Rows301 (b : ℕ) (lo : 301 ≤ b) (hi : b < 303)
    (index : Fin (boundaryRowWidth 1180 273 b)) :
    canEmptyWithin 7 ![273, b, b + index.val, 1180 - 273 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 273 b 301 depthSevenTupleReplay273Rows301Rows index lo (by change b < 303; exact hi) depthSevenTupleReplay273Rows301Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum273 : boundaryRowsCovered 1180 7 273 273 := by
  intro x b lo hi row index
  have first : x = 273 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 273 b).mp row
  by_cases cut273 : b < 277
  · exact sevenTupleReplayMinimum273Rows273 b (by omega) cut273 index
  by_cases cut277 : b < 281
  · exact sevenTupleReplayMinimum273Rows277 b (by omega) cut277 index
  by_cases cut281 : b < 285
  · exact sevenTupleReplayMinimum273Rows281 b (by omega) cut281 index
  by_cases cut285 : b < 289
  · exact sevenTupleReplayMinimum273Rows285 b (by omega) cut285 index
  by_cases cut289 : b < 293
  · exact sevenTupleReplayMinimum273Rows289 b (by omega) cut289 index
  by_cases cut293 : b < 297
  · exact sevenTupleReplayMinimum273Rows293 b (by omega) cut293 index
  by_cases cut297 : b < 301
  · exact sevenTupleReplayMinimum273Rows297 b (by omega) cut297 index
  exact sevenTupleReplayMinimum273Rows301 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows274Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b777710bbd7160beb6170be2b41be2b771007cddb00b934200b824307617820068992b2b64610b2b66100bb617000b62b00bb2430771782002c1c700669d700bed2b06661630007cdb0664163066134206161430bb2b4100b29e706171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b7444100beb6300be62b00beb720b774410b777610b777410b777710b2b661066134200bb617000bb63000b62b000bb7200bb2430007dcb077178206171420bebb7200661630b82b41006617200bb62b0064163662b4410061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b77100b9b8607db77100b77617db74610b6816300b7771000b86300b934200bc2b1000b97200bbbb600bb61769e2b61073dbb6000b62b07db2b17db2b4100bb243b682b6100b8b6300641630b682b100bb79200613420b8b243069617200019630071ee70697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows274Checked : sevenTupleReplayBlockCheck 274 274 depthSevenTupleReplay274Rows274Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows274 (b : ℕ) (lo : 274 ≤ b) (hi : b < 278)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 274 depthSevenTupleReplay274Rows274Rows index lo (by change b < 278; exact hi) depthSevenTupleReplay274Rows274Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows278Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710777cb100b7441bb6417200b77610b2b6610066163b642b6100b777100bb6170066172000bb630b77661000b62b000b2b1000bb720b7746100bb243006134200bed6b0b77761077178200019630743d960b777717718342000061707169d7000616b00b29e70000006,
  0x7cdb10077db10000b7107cdb710066163077db710b68163000b7710b2b66100661720be2b4100b934200b776100bb6170064163071714200b824300b7771000b62b006134207712430bbb6170b7766100bb24300019630b682b107bb1860b774610771782000061707771630bb2b410b7776100616970000006,
  0x7736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861773686177368617736861,
  0x74386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows278Checked : sevenTupleReplayBlockCheck 274 278 depthSevenTupleReplay274Rows278Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows278 (b : ℕ) (lo : 278 ≤ b) (hi : b < 282)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 278 depthSevenTupleReplay274Rows278Rows index lo (by change b < 282; exact hi) depthSevenTupleReplay274Rows278Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows282Rows : Array ℕ := #[
  0xb0b2b6610007cb10774db10000b71b642b610077cb1006ddd7000b74100bb61700771630b999b6000b771000bb6300019630642eb100b7441000b62b0077172000b2b100b7761000bb7200006170b742b100b774100bb243000616b000bde700b7771b742b410000006,
  0x7ccdb10007db1b82b66100b86170000b710bc7172000b86300bb6170b9988600b934200019630b9b61700bc2b1000b771b682b61000b972000b62b00b8b6300b8243000061707b81860b9714200b77610b682b1011cedb00bb24300bb7920077d960000006,
  0xb007cdb1026b6410077db10b3e7710000b7100bb617000196300be62b00b9342000b741000bb630662b4100beb720bc2b41000b771000b62b000061703e774100bbb6300b7441000bb72000616b007716300bb62b00b776100bb2430000006,
  0x7cddb100bb9b607d7db1000196300bb6170000b710b3e771007416300b9342007dddb0be2b410b9bbb6007ddd706646610000617000b62b000b77107b8816007417200b824307bb186be2b7710b682b1077196306646410000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows282Checked : sevenTupleReplayBlockCheck 274 282 depthSevenTupleReplay274Rows282Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows282 (b : ℕ) (lo : 282 ≤ b) (hi : b < 286)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 282 depthSevenTupleReplay274Rows282Rows index lo (by change b < 286; exact hi) depthSevenTupleReplay274Rows282Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows286Rows : Array ℕ := #[
  0x776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381077638107763810776381,
  0x7dcdb100bb6170bbe716000717207cbb920bbb6170000b7100b9342b682b6100006170be2b410b3e771077196302c1ce7000b62b07766710074163076791707bb186000b7710007ddb0b682b10000006,
  0x743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861,
  0x7dddb100be7160007db100bc7160000617b682b6100b93420000b71073dbb60019963000717200bc2b1007db71000b62b0692b6107b8186006169707db76107db2b10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows286Checked : sevenTupleReplayBlockCheck 274 286 depthSevenTupleReplay274Rows286Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows286 (b : ℕ) (lo : 286 ≤ b) (hi : b < 290)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 286 depthSevenTupleReplay274Rows286Rows index lo (by change b < 290; exact hi) depthSevenTupleReplay274Rows286Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows290Rows : Array ℕ := #[
  0xb07cccb1000061700be7160007cb1000bb6300b934207679170000b710642eb1000616b077d7c20077917000b62b0007172068e2b1000b741000b2b10000006,
  0x716064464100b8b9200be97200be71600b934200b886300779170000b71066d1720be2b410b98b63000b62b00bbc72024444100749170000006,
  0xb000bc720bd616b000bb630be6d2b00b9342000616b00b8b6300bd62b0000b712ee7cb100bc2b1000b62b07b81860bc2b410000006,
  0x2284710066d1600749170646d1600b93420000716003db8200be7160bbe7160000b710be2b41000b62b07bb1860000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows290Checked : sevenTupleReplayBlockCheck 274 290 depthSevenTupleReplay274Rows290Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows290 (b : ℕ) (lo : 290 ≤ b) (hi : b < 294)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 290 depthSevenTupleReplay274Rows290Rows index lo (by change b < 294; exact hi) depthSevenTupleReplay274Rows290Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows294Rows : Array ℕ := #[
  0xb000bb63000616b077dcb100b93420007cb10077db10646d16000071600be7160000b71000b62b0000006,
  0x71960007196000719600071960007196000719600071960007196000719600071960007196,
  0xb000be72003e74100b934200bbb6300be62b00bbe72007199607199860000006,
  0x6dc1706ec28300b934200719960779d1700664612b966610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows294Checked : sevenTupleReplayBlockCheck 274 294 depthSevenTupleReplay274Rows294Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows294 (b : ℕ) (lo : 294 ≤ b) (hi : b < 298)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 294 depthSevenTupleReplay274Rows294Rows index lo (by change b < 298; exact hi) depthSevenTupleReplay274Rows294Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows298Rows : Array ℕ := #[
  0xb073dbb6007dcb1000be720007db10be2cb10000006,
  0x717d600b9342007cdb100664410000006,
  0xb00b934207197d60000006,
  0xb93420000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows298Checked : sevenTupleReplayBlockCheck 274 298 depthSevenTupleReplay274Rows298Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows298 (b : ℕ) (lo : 298 ≤ b) (hi : b < 302)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 298 depthSevenTupleReplay274Rows298Rows index lo (by change b < 302; exact hi) depthSevenTupleReplay274Rows298Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay274Rows302Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay274Rows302Checked : sevenTupleReplayBlockCheck 274 302 depthSevenTupleReplay274Rows302Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum274Rows302 (b : ℕ) (lo : 302 ≤ b) (hi : b < 303)
    (index : Fin (boundaryRowWidth 1180 274 b)) :
    canEmptyWithin 7 ![274, b, b + index.val, 1180 - 274 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 274 b 302 depthSevenTupleReplay274Rows302Rows index lo (by change b < 303; exact hi) depthSevenTupleReplay274Rows302Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum274 : boundaryRowsCovered 1180 7 274 274 := by
  intro x b lo hi row index
  have first : x = 274 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 274 b).mp row
  by_cases cut274 : b < 278
  · exact sevenTupleReplayMinimum274Rows274 b (by omega) cut274 index
  by_cases cut278 : b < 282
  · exact sevenTupleReplayMinimum274Rows278 b (by omega) cut278 index
  by_cases cut282 : b < 286
  · exact sevenTupleReplayMinimum274Rows282 b (by omega) cut282 index
  by_cases cut286 : b < 290
  · exact sevenTupleReplayMinimum274Rows286 b (by omega) cut286 index
  by_cases cut290 : b < 294
  · exact sevenTupleReplayMinimum274Rows290 b (by omega) cut290 index
  by_cases cut294 : b < 298
  · exact sevenTupleReplayMinimum274Rows294 b (by omega) cut294 index
  by_cases cut298 : b < 302
  · exact sevenTupleReplayMinimum274Rows298 b (by omega) cut298 index
  exact sevenTupleReplayMinimum274Rows302 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows275Rows : Array ℕ := #[
  0x10000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b777710bbd2430beb3420beb243007dccb000b863000b972b2b6661b2b66410003ec70b2b66100bb617000b62b00bb2430771782024bed30b83942066616300b8b6300bb7920003dcb0bb616b0b6b2b10011ccb06171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710b744410b776610be2b410b77461002988600bc2b10b777410b2b661b642b6100bb617000bb63000b62b000bb7200bb243033c77107717820b9616b006616300b82b1006617202b664100641630bb2b410061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b7710bec2b107db77100b77610beb342b2b646100b77710beb2430b2b6610b77661061714200bb6170b774610066163000b62b07db2b1006617200bb2430b77771006416307717820bb616b00613420003dcb0b6b2b100019636926b610697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows275Checked : sevenTupleReplayBlockCheck 275 275 depthSevenTupleReplay275Rows275Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows275 (b : ℕ) (lo : 275 ≤ b) (hi : b < 279)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 275 depthSevenTupleReplay275Rows275Rows index lo (by change b < 279; exact hi) depthSevenTupleReplay275Rows275Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows279Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b77100beb6300b744100be62b00b776100beb7200b7741be2b74100bb617bbe2b41000bb630642eb1000b62b000b2b1000bb720b742b100bb243bb2b641026b64100bbb63000196300bb62b0b6b2b100bb7b20000617033cb92000616b26b28610000006,
  0x773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661773866177386617738661,
  0xb0007db1007db410000b7107db441007db71000b7410064163b642b61000b7710be2b4100bb61700b74410061342000bb6300b7761026b641000b62b00b77410001963000bb7200b77710662b4100bb2430b74441000061700bdeeb0019963000616b0692b610bb2b410000006,
  0x7ddb100641630b2b6610000b71002988600771630beb342000b863006134200bb617000b7710bbd24300771720beb243000b9720001963000b62b00b776100b8b630bb616b0b839420069ec7000061700bb24300b777100bb7920b6b2b10003dcb6992b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows279Checked : sevenTupleReplayBlockCheck 275 279 depthSevenTupleReplay275Rows279Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows279 (b : ℕ) (lo : 279 ≤ b) (hi : b < 283)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 279 depthSevenTupleReplay275Rows279Rows index lo (by change b < 283; exact hi) depthSevenTupleReplay275Rows279Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows283Rows : Array ℕ := #[
  0x74368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861743686174368617436861,
  0x741630007db10b3e7710777db10000b710beb34200bb617007db710001963007617207db7616926b61073dbb6000b7710beb243000b62b0bb616b0000617007716307db77100199637db2b4100b77610692b6100bb2430b6b2b10000006,
  0x7386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
  0x146646114664611466461146646114664611466461146646114664611466461146646114664611466461146646114664611466461146646114664611466461146646114664611466461146646114664611466461,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows283Checked : sevenTupleReplayBlockCheck 275 283 depthSevenTupleReplay275Rows283Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows283 (b : ℕ) (lo : 283 ≤ b) (hi : b < 287)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 283 depthSevenTupleReplay275Rows283Rows index lo (by change b < 287; exact hi) depthSevenTupleReplay275Rows283Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows287Rows : Array ℕ := #[
  0xb00beb6300bb6170007cb1007db4107d7cb10000b7100be62b000bb630077cb100006170642eb1000b74100beb72000b62b00bbb63000616b000b2b1000b771007ddc7000bb7200bb62b0000006,
  0xbb617077ddb1000b8630beb3420be6d2b00071720000b710000617077196306466610bb616b00b8b630b3e771000b62b0767917000b9720beb2430b839420074163000b7710000006,
  0xb00be71607ddb4100bc7160bbe7160000617000bb630000b710b9616b00071720be2b4100bc2b1000616b000b62b000b7410b3e77107bb1860077917077916b0000006,
  0x7d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d738617d73861,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows287Checked : sevenTupleReplayBlockCheck 275 287 depthSevenTupleReplay275Rows287Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows287 (b : ℕ) (lo : 287 ≤ b) (hi : b < 291)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 287 depthSevenTupleReplay275Rows287Rows index lo (by change b < 291; exact hi) depthSevenTupleReplay275Rows287Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows291Rows : Array ℕ := #[
  0x7663810766381076638107663810766381076638107663810766381076638107663810766381076638107663810766381076638107663810766381,
  0x6446410beb342000071600779170bb616b00be71600bc716067d1720000b71007491700bc2b1000b62b003dccb066d1720000006,
  0xb0019963000bb630007db1000616b0000716007db4100be7160bbe7160000b710be2b41000b62b07db4410000006,
  0xbeb3420bb616b000bc720064d1600b8b6300bb86300bb9b2000071600be7160000b71000b62b0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows291Checked : sevenTupleReplayBlockCheck 275 291 depthSevenTupleReplay275Rows291Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows291 (b : ℕ) (lo : 291 ≤ b) (hi : b < 295)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 291 depthSevenTupleReplay275Rows291Rows index lo (by change b < 295; exact hi) depthSevenTupleReplay275Rows291Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows295Rows : Array ℕ := #[
  0x71960007196000719600071960007196000719600071960007196000719600071960007196,
  0x797646179764617976461797646179764617976461797646179764617976461,
  0x1466410146641014664101466410146641014664101466410146641,
  0x6dd170bb24d30719986071999600664610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows295Checked : sevenTupleReplayBlockCheck 275 295 depthSevenTupleReplay275Rows295Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows295 (b : ℕ) (lo : 295 ≤ b) (hi : b < 299)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 295 depthSevenTupleReplay275Rows295Rows index lo (by change b < 299; exact hi) depthSevenTupleReplay275Rows295Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay275Rows299Rows : Array ℕ := #[
  0x692c741692c741692c741692c741692c741,
  0x16446101644610164461,
  0xb0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay275Rows299Checked : sevenTupleReplayBlockCheck 275 299 depthSevenTupleReplay275Rows299Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum275Rows299 (b : ℕ) (lo : 299 ≤ b) (hi : b < 302)
    (index : Fin (boundaryRowWidth 1180 275 b)) :
    canEmptyWithin 7 ![275, b, b + index.val, 1180 - 275 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 275 b 299 depthSevenTupleReplay275Rows299Rows index lo (by change b < 302; exact hi) depthSevenTupleReplay275Rows299Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum275 : boundaryRowsCovered 1180 7 275 275 := by
  intro x b lo hi row index
  have first : x = 275 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 275 b).mp row
  by_cases cut275 : b < 279
  · exact sevenTupleReplayMinimum275Rows275 b (by omega) cut275 index
  by_cases cut279 : b < 283
  · exact sevenTupleReplayMinimum275Rows279 b (by omega) cut279 index
  by_cases cut283 : b < 287
  · exact sevenTupleReplayMinimum275Rows283 b (by omega) cut283 index
  by_cases cut287 : b < 291
  · exact sevenTupleReplayMinimum275Rows287 b (by omega) cut287 index
  by_cases cut291 : b < 295
  · exact sevenTupleReplayMinimum275Rows291 b (by omega) cut291 index
  by_cases cut295 : b < 299
  · exact sevenTupleReplayMinimum275Rows295 b (by omega) cut295 index
  exact sevenTupleReplayMinimum275Rows299 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows276Rows : Array ℕ := #[
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b77761003db820beb6170be2b4100bb99200b861700bc2b1002899600797d6b2b64610b2b66100bb617000b62b00bb24307717820193ce700b21830666172066416306613420bbb61706461720bb2b4106171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b777100beb630b7766100beb72000b86300bd62b000b9720b2b6610b7777100bb617000bb63000b62b000bb7200bb24306171420771782006616300b862b006617200bbb63006416300bb7b20061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b771077716307db77100b776100bbc720be2b4100b77710b2b66106171420b7766100bb61700661630b77461000b62b00661720b7776100bb24300641630b7777100bb863006134207bb186069617200019630bb2b410697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows276Checked : sevenTupleReplayBlockCheck 276 276 depthSevenTupleReplay276Rows276Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows276 (b : ℕ) (lo : 276 ≤ b) (hi : b < 280)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 276 depthSevenTupleReplay276Rows276Rows index lo (by change b < 280; exact hi) depthSevenTupleReplay276Rows276Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows280Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710777cb100661630b2b66100b7761000bee7006617200bb61700b7771000bb630064163000b62b000b2b1000bb72006134200bb2430b774610003cdb000196307717820b7776100bb2b1000061700be2cb000616b0028ee70000006,
  0x661630077db10000b7107cdb710beb61700661720b2b661000b771000b8630be2b41006416300bb61700b7761000b97207471630061342000b62b00b77710bbb61700b8b63000196300bb2430b7766107bb18600bb792000061707717820b774610bb2b4100616970000006,
  0xb0007db1007db410000b710b2b661007db71000b741007717200be62b000b77100bb617006134200b7441000bb63026b64100b7761000b62b000196300b7741000bb720662b4100b777100bb243000061700bb62b0019963000616b0692b6107717820000006,
  0x7ddb10b2b6610699e710000b7100b8617007cb960061342007716300bb6170be2b41000b77100bc2b10b9b61700019630077172000b62b00b649700b77610b9714207b8186000061707bb18600bb2430337c6100b777101999636992b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows280Checked : sevenTupleReplayBlockCheck 276 280 depthSevenTupleReplay276Rows280Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows280 (b : ℕ) (lo : 280 ≤ b) (hi : b < 284)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 280 depthSevenTupleReplay276Rows280Rows index lo (by change b < 284; exact hi) depthSevenTupleReplay276Rows280Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows284Rows : Array ℕ := #[
  0xb007ccb10007cb100289960000b7100bbbb6000b86300bb617000b7410bdeb720001963000bb63000b7710642eb10077163000b62b00b7441000b2b10000617000bb7200b77610b742b1000616b00bb24300b77410b8b62b0000006,
  0x7ccdb10007db100741630b3e7710000b7100bb6170001963007db710bbd7160be2b4107db76100761720697163000b771000b62b000061707b881607db2b1001996307db77100771630692b6100b776100bb2430000006,
  0xb007cdb100beb63000196300bb6170000b710b3e77100741630662b41000bb63000b74100bc2b100beb720000617000b62b000b77100bbb630074172000616b000bb7200b7441006169700b82b10000006,
  0x71720bbe71600bb617000b8630be6d2b0000b71003db8238386610b3e7710be2b410000617007416300b8b63000b62b000b9720771963000b77107bb186076791700b21830007ddb0000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows284Checked : sevenTupleReplayBlockCheck 276 284 depthSevenTupleReplay276Rows284Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows284 (b : ℕ) (lo : 284 ≤ b) (hi : b < 288)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 284 depthSevenTupleReplay276Rows284Rows index lo (by change b < 288; exact hi) depthSevenTupleReplay276Rows284Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows288Rows : Array ℕ := #[
  0x164446116444611644461164446116444611644461164446116444611644461164446116444611644461164446116444611644461164446116444611644461164446116444611644461,
  0xbe71600be97200bc7160bbe7160bec2b100006170000b71000717200b88630be2b4100bc2b100bbc72000b62b0b3e77107b818607bb1860beb79200779170000006,
  0xb007ddb100be716000061703e7441000bb6300be62b0000b7100bd62b00b8b63000616b00bbb63000b62b0077917000b741000b9720b3e7710000006,
  0x617007cdb10007db100be7160077db10019963073dbb60000b7100779170be2b410692b61000b62b007db7107bb18600071720000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows288Checked : sevenTupleReplayBlockCheck 276 288 depthSevenTupleReplay276Rows288Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows288 (b : ℕ) (lo : 288 ≤ b) (hi : b < 292)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 288 depthSevenTupleReplay276Rows288Rows index lo (by change b < 292; exact hi) depthSevenTupleReplay276Rows288Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows292Rows : Array ℕ := #[
  0xb07679170000716000bb630007cb100be716000616b0642eb10000b7100bbbb200bc2b1000b62b0077cb1068e2b10000006,
  0x66d16000bc7202866610074917000071600b8b6300be7160bbe7160000b710be2b41000b62b003cddb0000006,
  0xb000bb63000616b0007db100bbe720692b6100bbb63000071600be7160000b71000b62b0000006,
  0x7196000719600071960007196000719600071960007196000719600071960007196,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows292Checked : sevenTupleReplayBlockCheck 276 292 depthSevenTupleReplay276Rows292Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows292 (b : ℕ) (lo : 292 ≤ b) (hi : b < 296)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 292 depthSevenTupleReplay276Rows292Rows index lo (by change b < 296; exact hi) depthSevenTupleReplay276Rows292Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows296Rows : Array ℕ := #[
  0xb000be72007cdb1077dcb100616970007cb10077db100be2b10000006,
  0x286641007ddb100719960007db1077cdb1003db820000006,
  0xb00bbb630719986000be7200be62b0000006,
  0x146661014666101466610146661,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows296Checked : sevenTupleReplayBlockCheck 276 296 depthSevenTupleReplay276Rows296Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows296 (b : ℕ) (lo : 296 ≤ b) (hi : b < 300)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 296 depthSevenTupleReplay276Rows296Rows index lo (by change b < 300; exact hi) depthSevenTupleReplay276Rows296Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay276Rows300Rows : Array ℕ := #[
  0x16444101644410164441,
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay276Rows300Checked : sevenTupleReplayBlockCheck 276 300 depthSevenTupleReplay276Rows300Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum276Rows300 (b : ℕ) (lo : 300 ≤ b) (hi : b < 302)
    (index : Fin (boundaryRowWidth 1180 276 b)) :
    canEmptyWithin 7 ![276, b, b + index.val, 1180 - 276 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 276 b 300 depthSevenTupleReplay276Rows300Rows index lo (by change b < 302; exact hi) depthSevenTupleReplay276Rows300Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum276 : boundaryRowsCovered 1180 7 276 276 := by
  intro x b lo hi row index
  have first : x = 276 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 276 b).mp row
  by_cases cut276 : b < 280
  · exact sevenTupleReplayMinimum276Rows276 b (by omega) cut276 index
  by_cases cut280 : b < 284
  · exact sevenTupleReplayMinimum276Rows280 b (by omega) cut280 index
  by_cases cut284 : b < 288
  · exact sevenTupleReplayMinimum276Rows284 b (by omega) cut284 index
  by_cases cut288 : b < 292
  · exact sevenTupleReplayMinimum276Rows288 b (by omega) cut288 index
  by_cases cut292 : b < 296
  · exact sevenTupleReplayMinimum276Rows292 b (by omega) cut292 index
  by_cases cut296 : b < 300
  · exact sevenTupleReplayMinimum276Rows296 b (by omega) cut296 index
  exact sevenTupleReplayMinimum276Rows300 b (by omega) (by omega) index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows277Rows : Array ℕ := #[
  0x1000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0xb71000b77100b776100b77710b776610b774610b777610b777710beb3420beb2430b6816300b934200b824307617820beb7920b2b66100bb617000b62b00bb243077178200b8863066617206641630b682b100bb86306461720b6b2b106171420066163006617200641630061342000196300006170000006,
  0xb0000b71000b741000b77100b744100b776100b774100b77710beb3420be2b410b776410b774610b774410b2b6610b7774100bb617000bb63000b62b000bb7200bb2430069ec7006616362b644100661720bb616b00641630b6b2b10061342026b64100019630662b410000617000616b0000006,
  0x7db10000b71007db7107db761000b7710be6d2b07db77100b776100b8617000b86300b777100bc2b1000b97200bb6170b97142073dbb6000b62b07db2b10b9b61700bb24300b8b6307b8186006134200bb792069617200019636926b610697163000061700199630692b610000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows277Checked : sevenTupleReplayBlockCheck 277 277 depthSevenTupleReplay277Rows277Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows277 (b : ℕ) (lo : 277 ≤ b) (hi : b < 281)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 277 depthSevenTupleReplay277Rows277Rows index lo (by change b < 281; exact hi) depthSevenTupleReplay277Rows277Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows281Rows : Array ℕ := #[
  0xb0007cb10000b710077cb1000b7410747cb1000b7710beb34200b74410be2b4100b77610beb24300bb617be2b771000bb630642eb1000b62b000b2b1000bb720b742b100bb2430bb616b000196307bb18600bb62b0b6b2b100006170bb2b41000616b0bbb2430000006,
  0x7cdb10077db10000b7100661720b681630b2b6610beb342000b771006416300b934200bb6170beb24300b7761006134200b8243000b62b074716300b777100019630bb616b00bb2430b682b10b7766100006170b6b2b10771782019986300616970000006,
  0x7438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661743866174386617438661,
  0x7ddb1077cdb100761720000b7100613420beb342003db8200bb61700b93420077163000b77100019630beb243b682b61000b62b00b8243007717200b7761000061700b21830b682b100bb2430012ccb0b6b2b100b77710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows281Checked : sevenTupleReplayBlockCheck 277 281 depthSevenTupleReplay277Rows281Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows281 (b : ℕ) (lo : 281 ≤ b) (hi : b < 285)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 281 depthSevenTupleReplay277Rows281Rows index lo (by change b < 285; exact hi) depthSevenTupleReplay277Rows281Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows285Rows : Array ℕ := #[
  0x7366681736668173666817366681736668173666817366681736668173666817366681736668173666817366681736668173666817366681736668173666817366681736668173666817366681736668173666817366681,
  0x7386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661073866107386610738661,
  0xb000196307cdb4100bb6170beb3420000b710662b410b3e771000bb630be2b41000b74100006170bb616b000b62b0beb243000b771000616b00b8243000bb72006169700b74410000006,
  0xbe97200bb61700071720beb34200bb9920000b7100b934203cbb8200006170b3e77100bbc720771963000b62b00741630beb2430767917000b77100b82430b682b10000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows285Checked : sevenTupleReplayBlockCheck 277 285 depthSevenTupleReplay277Rows285Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows285 (b : ℕ) (lo : 285 ≤ b) (hi : b < 289)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 285 depthSevenTupleReplay277Rows285Rows index lo (by change b < 289; exact hi) depthSevenTupleReplay277Rows285Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows289Rows : Array ℕ := #[
  0x743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861074386107438610743861,
  0x7dcdb100be7160beb34200006170be971600b93420000b710bb616b076791700071720741963000b62b07b881600779170b3e7710beb2430000006,
  0xb00006170beb34200be716000bb6300b93420bb616b0000b71000616b007791766d62b1000b62b0bc2b410007172000b7410000006,
  0xbc7200007160007db1001996300be71600bc71600b8b630000b710692b6100bc2b1000b62b07b8186007db710000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows289Checked : sevenTupleReplayBlockCheck 277 289 depthSevenTupleReplay277Rows289Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows289 (b : ℕ) (lo : 289 ≤ b) (hi : b < 293)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 289 depthSevenTupleReplay277Rows289Rows index lo (by change b < 293; exact hi) depthSevenTupleReplay277Rows289Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows293Rows : Array ℕ := #[
  0xb0beb342000bb6300bbe72000616b00be62b00be71600bbb630000b710be2b41000b62b07bb1860000006,
  0xbeb3420bb616b0064d1600b93420066d16003db82000071600be7160000b71000b62b0000006,
  0x7196000719600071960007196000719600071960007196000719600071960007196,
  0xbb24d3066d19600b9342007981600bbb92007199607199860000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows293Checked : sevenTupleReplayBlockCheck 277 293 depthSevenTupleReplay277Rows293Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows293 (b : ℕ) (lo : 293 ≤ b) (hi : b < 297)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 293 depthSevenTupleReplay277Rows293Rows index lo (by change b < 297; exact hi) depthSevenTupleReplay277Rows293Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows297Rows : Array ℕ := #[
  0xb07cdcb100bbb63006666100be62b0007cb10000006,
  0x73dbb6007ddb107d3e710007db10000006,
  0xb00b93420bd77710000006,
  0xb93420000006,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows297Checked : sevenTupleReplayBlockCheck 277 297 depthSevenTupleReplay277Rows297Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows297 (b : ℕ) (lo : 297 ≤ b) (hi : b < 301)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 297 depthSevenTupleReplay277Rows297Rows index lo (by change b < 301; exact hi) depthSevenTupleReplay277Rows297Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSevenTupleReplay277Rows301Rows : Array ℕ := #[
  0x6,
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSevenTupleReplay277Rows301Checked : sevenTupleReplayBlockCheck 277 301 depthSevenTupleReplay277Rows301Rows = true := by decide +kernel

theorem sevenTupleReplayMinimum277Rows301 (b : ℕ) (lo : 301 ≤ b) (hi : b < 302)
    (index : Fin (boundaryRowWidth 1180 277 b)) :
    canEmptyWithin 7 ![277, b, b + index.val, 1180 - 277 - b - (b + index.val)] :=
  sevenTupleReplayBlock_sound 277 b 301 depthSevenTupleReplay277Rows301Rows index lo (by change b < 302; exact hi) depthSevenTupleReplay277Rows301Checked

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthSevenBoundaryMinimum277 : boundaryRowsCovered 1180 7 277 277 := by
  intro x b lo hi row index
  have first : x = 277 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 1180 277 b).mp row
  by_cases cut277 : b < 281
  · exact sevenTupleReplayMinimum277Rows277 b (by omega) cut277 index
  by_cases cut281 : b < 285
  · exact sevenTupleReplayMinimum277Rows281 b (by omega) cut281 index
  by_cases cut285 : b < 289
  · exact sevenTupleReplayMinimum277Rows285 b (by omega) cut285 index
  by_cases cut289 : b < 293
  · exact sevenTupleReplayMinimum277Rows289 b (by omega) cut289 index
  by_cases cut293 : b < 297
  · exact sevenTupleReplayMinimum277Rows293 b (by omega) cut293 index
  by_cases cut297 : b < 301
  · exact sevenTupleReplayMinimum277Rows297 b (by omega) cut297 index
  exact sevenTupleReplayMinimum277Rows301 b (by omega) (by omega) index

end OMA.S_oeis_a383586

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

theorem depthSevenBoundaryHigh : boundaryRowsCovered 1180 7 270 295 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthSevenBoundaryMinimum270 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum271 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum272 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum273 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum274 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum275 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum276 _ b (by decide) (by decide) row index
  · exact depthSevenBoundaryMinimum277 _ b (by decide) (by decide) row index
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
