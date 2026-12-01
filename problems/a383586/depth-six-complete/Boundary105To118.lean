import BoundaryCore

namespace OMA.S_oeis_a383586

private def rowMoves0 : Array ℕ := #[
  0x2000006, 0x2000617, 0x1001963, 0x2061342, 0x2064163, 0x2066172, 0x2066163, 0x30003cb, 0x30be297, 0x30b9782, 0x30b8863, 0x30bb243, 0x300b62b, 0x30bb617, 0x3003dcb, 0x2002886, 0x30bc2b1, 0x3003ccb, 0x300bdc7, 0x30bbc72, 0x2002281, 0x30b7771, 0x30b7761, 0x300b771, 0x3000b71, 0x200616b, 0x2662b41, 0x30bb62b, 0x2028886, 0x300bb72, 0x300bb63, 0x300b972
]

private def rowMoves1 : Array ℕ := #[
  0x30b7741, 0x30b7441, 0x300b741, 0x300000b, 0x2692b61, 0x1019963, 0x2069e43, 0x3007ecb, 0x10149b2, 0x307db71, 0x3007db1, 0x10143d6, 0x2666441, 0x3077cb1, 0x3007cb1, 0x30beb72, 0x300b2b1, 0x2066661, 0x3774db1, 0x3077917, 0x2066461, 0x3007172, 0x2006982, 0x2066641, 0x3077441, 0x2064661, 0x30be716, 0x3000716, 0x300bc72, 0x2064641, 0x1014992, 0x3000be7
]

private def rowMoves2 : Array ℕ := #[
  0x20696d3, 0x3007d17, 0x3b2b661, 0x2006dd7, 0x30b9342, 0x3b77761, 0x3b77461, 0x307cb96, 0x30007db, 0x226b641, 0x3b77741, 0x3b74441, 0x300be6b, 0x3b682b1, 0x30b8b63, 0x37db2b1, 0x30b9243, 0x300b863, 0x2069916, 0x30bb7b2, 0x30bbb63, 0x2002cc3, 0x30b6e2b, 0x2061697, 0x3077172, 0x3077163, 0x3076172, 0x3077db1, 0x307cdb1, 0x1001cc3, 0x3b86661, 0x3074163
]

private def rowMoves3 : Array ℕ := #[
  0x2244461, 0x3beb342, 0x30bc716, 0x1012ccb, 0x3be2b41, 0x2066d16, 0x3076917, 0x303db82, 0x2024441, 0x2006992, 0x300be72, 0x307ddb1, 0x2024471, 0x30be2cb, 0x3b77661, 0x300beeb, 0x3000be3, 0x30bb2b1, 0x30bbe81, 0x3007dcb, 0x2066441, 0x1011482, 0x3034441, 0x1197142, 0x30b9617, 0x3003ddb, 0x3003ee7, 0x2247eb1, 0x307eccb, 0x307db41, 0x3b3e771, 0x307ed17
]

private def rowMoves4 : Array ℕ := #[
  0x30b82b1, 0x30bb863, 0x1000001, 0x1114142, 0x1144461, 0x1164641, 0x3007196, 0x1014441, 0x1014461, 0x3738661, 0x3743861, 0x1146441, 0x1146661, 0x1176461, 0x1164461, 0x3776381, 0x3736681
]

private def rangeDictionary : Array (Array ℕ) := #[
  rowMoves0, rowMoves1, rowMoves2, rowMoves3, rowMoves4,
]

private def rows105_105 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (25, 0x1801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000),
  (24, 0x2301802201702101602001500f01f00d01e00c01d00b00401c00301b00201a001019000),
  (22, 0x2a01802900601702800f01600d00401500c00302700b002026007001025024000),
  (21, 0x2302e01802d02200f01700d01001e01600c00201d01500b00102c01902b000),
  (1, 0x83),
  (18, 0x2302a00f01800d00202201e02f01700c00102101d01901600b000),
  (1, 0x84),
  (15, 0x2300d02e03201801e00103102200c01903001701d000),
  (13, 0x3702a03600101803502502900c03400e033000),
  (1, 0x85),
  (10, 0x3c03b03303a03901803800c013000),
  (9, 0x2301e01902e03b03d01800c000),
  (1, 0x86),
  (1, 0x87),
  (1, 0x88),
  (3, 0x2303e000),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows105_105_checked : packedInferredBlockCheck 472 105 6 105
    rangeDictionary rows105_105 = true := by decide +kernel

private theorem first105_covered : boundaryRowsCovered 472 6 105 105 := by
  intro x b lo hi row index
  have exactFirst : x = 105 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 105 b).mp row
  exact packedInferredBlock_sound 472 105 b 6 105 rangeDictionary rows105_105
    row index (by omega) (by change b < 123; omega) rows105_105_checked

private def rows106_106 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (23, 0x1801701601504704604504404304200d00c00b04104003f006005004003002001000),
  (22, 0x2301802201702101602001504b00d01e00c01d00404a003049002048001019000),
  (20, 0x2a01802905201705104401601f05000c04f04e00204d04300103f04c000),
  (19, 0x2302e01802d02205601702f01e05500c03001d05400101b019053000),
  (17, 0x5c05b01805a00d04400201705900c05000101605800b057000),
  (1, 0x89),
  (14, 0x3500d06101804406000105f00c05e01705005d000),
  (1, 0x8a),
  (11, 0x5100106204401804e01000c03401f000),
  (10, 0x2303b01e05b01901806400c063000),
  (8, 0x6606504403b03a01800c000),
  (1, 0x86),
  (5, 0x69044068067000),
  (4, 0x2306b06a000),
  (2, 0x6c000),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows106_106_checked : packedInferredBlockCheck 472 106 6 106
    rangeDictionary rows106_106 = true := by decide +kernel

private theorem first106_covered : boundaryRowsCovered 472 6 106 106 := by
  intro x b lo hi row index
  have exactFirst : x = 106 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 106 b).mp row
  exact packedInferredBlock_sound 472 106 b 6 106 rangeDictionary rows106_106
    row index (by omega) (by change b < 123; omega) rows106_106_checked

private def rows107_107 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (21, 0x1801701601506e06405101f04200d00c00b06d027006005004003002001000),
  (20, 0x2301802201702101602001500d01e00c01d00b00305400206f001019000),
  (18, 0x2a01802904701700400d01600300c01500200b06e001025070000),
  (17, 0x2302e01802d02200d01701e00200c01601d00100b019071000),
  (15, 0x5c05b01800d00205a01001700c00105907201600b000),
  (14, 0x2302a00d01805601e02200100c01701901d021000),
  (12, 0xd05103501800100a04e00c01f073017000),
  (11, 0x2303a00101e01803101900c022030000),
  (9, 0x3b02a03a06701806400c029000),
  (8, 0x2301e01903b07401800c000),
  (1, 0x86),
  (5, 0x2306a02a02e000),
  (3, 0x76075000),
  (2, 0x23000),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows107_107_checked : packedInferredBlockCheck 472 107 6 107
    rangeDictionary rows107_107 = true := by decide +kernel

private theorem first107_covered : boundaryRowsCovered 472 6 107 107 := by
  intro x b lo hi row index
  have exactFirst : x = 107 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 107 b).mp row
  exact packedInferredBlock_sound 472 107 b 6 107 rangeDictionary rows107_107
    row index (by omega) (by change b < 122; omega) rows107_107_checked

private def rows108_108 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (19, 0x1801701601506e07801004200d00c00b077006005004003002001000),
  (18, 0x2301802201702101602001501e00c01d00304900201a001019000),
  (16, 0x2a01802900401700d00301600c00201500b001079024000),
  (15, 0x2302e01802d02206401707c00c03000107b01907a000),
  (1, 0x89),
  (12, 0x2302a07d01801e00102200c01901701d000),
  (10, 0x6b06200101803501000c07e033000),
  (1, 0x8b),
  (1, 0x8c),
  (1, 0x86),
  (4, 0x4e03903c000),
  (1, 0x8d),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows108_108_checked : packedInferredBlockCheck 472 108 6 108
    rangeDictionary rows108_108 = true := by decide +kernel

private theorem first108_covered : boundaryRowsCovered 472 6 108 108 := by
  intro x b lo hi row index
  have exactFirst : x = 108 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 108 b).mp row
  exact packedInferredBlock_sound 472 108 b 6 108 rangeDictionary rows108_108
    row index (by omega) (by change b < 122; omega) rows108_108_checked

private def rows109_109 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (17, 0x1801701601506404405000d00c00b006005004003002001000),
  (16, 0x2301802201702101602001e00c01d00b00201b001019000),
  (14, 0x2a01802905101701001f00c04e07f001025024000),
  (13, 0x2302e01800d02201e01700c00101d01900b000),
  (11, 0x205b01804405f00100c017050073000),
  (1, 0x8a),
  (8, 0x103a04401803300c035000),
  (7, 0x2301e01903101800c000),
  (1, 0x86),
  (4, 0x2306a074000),
  (2, 0x39000),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows109_109_checked : packedInferredBlockCheck 472 109 6 109
    rangeDictionary rows109_109 = true := by decide +kernel

private theorem first109_covered : boundaryRowsCovered 472 6 109 109 := by
  intro x b lo hi row index
  have exactFirst : x = 109 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 109 b).mp row
  exact packedInferredBlock_sound 472 109 b 6 109 rangeDictionary rows109_109
    row index (by omega) (by change b < 122; omega) rows109_109_checked

private def rows110_110 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (15, 0x1801701601505101f00d00c006005004003002001000),
  (14, 0x2301802201702101601e00c01d002080001019000),
  (12, 0x2a01802900d01700200c01600100b015000),
  (1, 0x89),
  (9, 0xd03501800101000c05f017000),
  (8, 0x2300101e01801900c022000),
  (6, 0x6b03b03a01800c000),
  (1, 0x86),
  (3, 0x8102a000),
  (1, 0x8e),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows110_110_checked : packedInferredBlockCheck 472 110 6 110
    rangeDictionary rows110_110 = true := by decide +kernel

private theorem first110_covered : boundaryRowsCovered 472 6 110 110 := by
  intro x b lo hi row index
  have exactFirst : x = 110 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 110 b).mp row
  exact packedInferredBlock_sound 472 110 b 6 110 rangeDictionary rows110_110
    row index (by omega) (by change b < 121; omega) rows110_110_checked

private def rows111_111 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (13, 0x1801701601501000d00c005004003002001000),
  (12, 0x2301802201702101e00c00200b001019000),
  (10, 0x2a01802900201700c00101600b000),
  (1, 0x8f),
  (7, 0x5100101803500c01f000),
  (6, 0x2301e01901800c000),
  (1, 0x86),
  (3, 0x2306a000),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows111_111_checked : packedInferredBlockCheck 472 111 6 111
    rangeDictionary rows111_111 = true := by decide +kernel

private theorem first111_covered : boundaryRowsCovered 472 6 111 111 := by
  intro x b lo hi row index
  have exactFirst : x = 111 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 111 b).mp row
  exact packedInferredBlock_sound 472 111 b 6 111 rangeDictionary rows111_111
    row index (by omega) (by change b < 121; omega) rows111_111_checked

private def rows112_112 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (11, 0x1801701601500d00c004003002001000),
  (10, 0x2301802201701e00c01d001019000),
  (1, 0x89),
  (1, 0x8a),
  (5, 0x3b05b01800c000),
  (1, 0x86),
  (2, 0x6b000),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows112_112_checked : packedInferredBlockCheck 472 112 6 112
    rangeDictionary rows112_112 = true := by decide +kernel

private theorem first112_covered : boundaryRowsCovered 472 6 112 112 := by
  intro x b lo hi row index
  have exactFirst : x = 112 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 112 b).mp row
  exact packedInferredBlock_sound 472 112 b 6 112 rangeDictionary rows112_112
    row index (by omega) (by change b < 121; omega) rows112_112_checked

private def rows113_113 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (9, 0x1801701601500c003002001000),
  (8, 0x2301802201700c001019000),
  (6, 0x2a01800100c017000),
  (1, 0x90),
  (1, 0x86),
  (2, 0x23000),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows113_113_checked : packedInferredBlockCheck 472 113 6 113
    rangeDictionary rows113_113 = true := by decide +kernel

private theorem first113_covered : boundaryRowsCovered 472 6 113 113 := by
  intro x b lo hi row index
  have exactFirst : x = 113 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 113 b).mp row
  exact packedInferredBlock_sound 472 113 b 6 113 rangeDictionary rows113_113
    row index (by omega) (by change b < 120; omega) rows113_113_checked

private def rows114_114 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (7, 0x1801701600c002001000),
  (1, 0x89),
  (4, 0x101800c000),
  (1, 0x86),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows114_114_checked : packedInferredBlockCheck 472 114 6 114
    rangeDictionary rows114_114 = true := by decide +kernel

private theorem first114_covered : boundaryRowsCovered 472 6 114 114 := by
  intro x b lo hi row index
  have exactFirst : x = 114 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 114 b).mp row
  exact packedInferredBlock_sound 472 114 b 6 114 rangeDictionary rows114_114
    row index (by omega) (by change b < 120; omega) rows114_114_checked

private def rows115_115 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (5, 0x1801700c001000),
  (1, 0x8a),
  (1, 0x86),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows115_115_checked : packedInferredBlockCheck 472 115 6 115
    rangeDictionary rows115_115 = true := by decide +kernel

private theorem first115_covered : boundaryRowsCovered 472 6 115 115 := by
  intro x b lo hi row index
  have exactFirst : x = 115 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 115 b).mp row
  exact packedInferredBlock_sound 472 115 b 6 115 rangeDictionary rows115_115
    row index (by omega) (by change b < 120; omega) rows115_115_checked

private def rows116_116 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (1, 0x89),
  (1, 0x86),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows116_116_checked : packedInferredBlockCheck 472 116 6 116
    rangeDictionary rows116_116 = true := by decide +kernel

private theorem first116_covered : boundaryRowsCovered 472 6 116 116 := by
  intro x b lo hi row index
  have exactFirst : x = 116 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 116 b).mp row
  exact packedInferredBlock_sound 472 116 b 6 116 rangeDictionary rows116_116
    row index (by omega) (by change b < 119; omega) rows116_116_checked

private def rows117_117 : Array (ℕ × ℕ) := #[
  (1, 0x82),
  (1, 0x0),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows117_117_checked : packedInferredBlockCheck 472 117 6 117
    rangeDictionary rows117_117 = true := by decide +kernel

private theorem first117_covered : boundaryRowsCovered 472 6 117 117 := by
  intro x b lo hi row index
  have exactFirst : x = 117 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 117 b).mp row
  exact packedInferredBlock_sound 472 117 b 6 117 rangeDictionary rows117_117
    row index (by omega) (by change b < 119; omega) rows117_117_checked

private def rows118_118 : Array (ℕ × ℕ) := #[
  (1, 0x82),
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows118_118_checked : packedInferredBlockCheck 472 118 6 118
    rangeDictionary rows118_118 = true := by decide +kernel

private theorem first118_covered : boundaryRowsCovered 472 6 118 118 := by
  intro x b lo hi row index
  have exactFirst : x = 118 := by omega
  subst x
  obtain ⟨ab, totalBound⟩ := (mem_boundaryRows_iff 472 118 b).mp row
  exact packedInferredBlock_sound 472 118 b 6 118 rangeDictionary rows118_118
    row index (by omega) (by change b < 119; omega) rows118_118_checked

theorem depth472Range105_118_covered : boundaryRowsCovered 472 6 105 118 := by
  intro a b lo hi row index
  interval_cases a
  · exact first105_covered 105 b (by decide) (by decide) row index
  · exact first106_covered 106 b (by decide) (by decide) row index
  · exact first107_covered 107 b (by decide) (by decide) row index
  · exact first108_covered 108 b (by decide) (by decide) row index
  · exact first109_covered 109 b (by decide) (by decide) row index
  · exact first110_covered 110 b (by decide) (by decide) row index
  · exact first111_covered 111 b (by decide) (by decide) row index
  · exact first112_covered 112 b (by decide) (by decide) row index
  · exact first113_covered 113 b (by decide) (by decide) row index
  · exact first114_covered 114 b (by decide) (by decide) row index
  · exact first115_covered 115 b (by decide) (by decide) row index
  · exact first116_covered 116 b (by decide) (by decide) row index
  · exact first117_covered 117 b (by decide) (by decide) row index
  · exact first118_covered 118 b (by decide) (by decide) row index

end OMA.S_oeis_a383586
