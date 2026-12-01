import SymbolicAssemblyCore
import SymbolicFamily0
import SymbolicFamily1Checkpoint
import SymbolicFamily2
import SymbolicFamily3
import SymbolicFamily4
import SymbolicFamily5
import SymbolicFamily6
import SymbolicFamily7
import SymbolicFamily8
import SymbolicFamily9
import SymbolicFamily10
import SymbolicFamily11
import SymbolicFamily12
import SymbolicFamily13
import SymbolicFamily14
import SymbolicFamily15
import SymbolicFamily16
import SymbolicFamily17
import SymbolicFamily18
import SymbolicFamily19
import SymbolicFamily20
import SymbolicFamily21
import SymbolicFamily22
import SymbolicFamily23
import SymbolicFamily24
import SymbolicFamily25
import SymbolicFamily26
import SymbolicFamily27
import SymbolicFamily28
import SymbolicFamily29
import SymbolicFamily30
import SymbolicFamily31
import SymbolicFamily32
import SymbolicFamily33
import SymbolicFamily34
import SymbolicFamily35
import SymbolicFamily36
import SymbolicFamily37
import SymbolicFamily38
import SymbolicFamily39
import SymbolicFamily40
import SymbolicFamily41
import SymbolicFamily42
import SymbolicFamily43
import SymbolicFamily44
import SymbolicFamily45
import SymbolicFamily46
import SymbolicFamily47
import SymbolicFamily48
import SymbolicFamily49
import SymbolicFamily50
import SymbolicFamily51
import SymbolicFamily52
import SymbolicFamily53
import SymbolicFamily54
import SymbolicFamily55
import SymbolicFamily56
import SymbolicFamily57
import SymbolicFamily58
import SymbolicFamily59
import SymbolicFamily60
import SymbolicFamily61
import SymbolicFamily62
import SymbolicFamily63
import SymbolicFamily64
import SymbolicFamily65
import SymbolicFamily66
import SymbolicFamily67
import SymbolicFamily68
import SymbolicFamily69
import SymbolicFamily70
import SymbolicFamily71
import SymbolicFamily72
import SymbolicFamily73
import SymbolicFamily74
import SymbolicFamily75
import SymbolicFamily76
import SymbolicFamily77
import SymbolicFamily78
import SymbolicFamily79
import SymbolicFamily80
import SymbolicFamily81
import SymbolicFamily82
import SymbolicFamily83
import SymbolicFamily84
import SymbolicFamily85
import SymbolicFamily86
import SymbolicFamily87
import SymbolicFamily88
import SymbolicFamily89
import SymbolicFamily90
import SymbolicFamily91
import SymbolicFamily92
import SymbolicFamily93
import SymbolicFamily94
import SymbolicFamily95
import SymbolicFamily96
import SymbolicFamily97
import SymbolicFamily98
import SymbolicFamily99
import SymbolicFamily100
import SymbolicFamily101
import SymbolicFamily102
import SymbolicFamily103
import SymbolicFamily104

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem depthSixFiniteObstructions_verified (S : ℕ) (lower : 473 ≤ S) (upper : S ≤ 3465) :
    ¬ diameterAtMost S 6 := by
  apply depthSixFiniteObstructionsOfValid _ S lower upper
  intro family member
  simp only [depthSixFamilies, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact depthSixFamilyObstruction0
  · exact depthSixFamilyObstruction1
  · exact depthSixFamilyObstruction2
  · exact depthSixFamilyObstruction3
  · exact depthSixFamilyObstruction4
  · exact depthSixFamilyObstruction5
  · exact depthSixFamilyObstruction6
  · exact depthSixFamilyObstruction7
  · exact depthSixFamilyObstruction8
  · exact depthSixFamilyObstruction9
  · exact depthSixFamilyObstruction10
  · exact depthSixFamilyObstruction11
  · exact depthSixFamilyObstruction12
  · exact depthSixFamilyObstruction13
  · exact depthSixFamilyObstruction14
  · exact depthSixFamilyObstruction15
  · exact depthSixFamilyObstruction16
  · exact depthSixFamilyObstruction17
  · exact depthSixFamilyObstruction18
  · exact depthSixFamilyObstruction19
  · exact depthSixFamilyObstruction20
  · exact depthSixFamilyObstruction21
  · exact depthSixFamilyObstruction22
  · exact depthSixFamilyObstruction23
  · exact depthSixFamilyObstruction24
  · exact depthSixFamilyObstruction25
  · exact depthSixFamilyObstruction26
  · exact depthSixFamilyObstruction27
  · exact depthSixFamilyObstruction28
  · exact depthSixFamilyObstruction29
  · exact depthSixFamilyObstruction30
  · exact depthSixFamilyObstruction31
  · exact depthSixFamilyObstruction32
  · exact depthSixFamilyObstruction33
  · exact depthSixFamilyObstruction34
  · exact depthSixFamilyObstruction35
  · exact depthSixFamilyObstruction36
  · exact depthSixFamilyObstruction37
  · exact depthSixFamilyObstruction38
  · exact depthSixFamilyObstruction39
  · exact depthSixFamilyObstruction40
  · exact depthSixFamilyObstruction41
  · exact depthSixFamilyObstruction42
  · exact depthSixFamilyObstruction43
  · exact depthSixFamilyObstruction44
  · exact depthSixFamilyObstruction45
  · exact depthSixFamilyObstruction46
  · exact depthSixFamilyObstruction47
  · exact depthSixFamilyObstruction48
  · exact depthSixFamilyObstruction49
  · exact depthSixFamilyObstruction50
  · exact depthSixFamilyObstruction51
  · exact depthSixFamilyObstruction52
  · exact depthSixFamilyObstruction53
  · exact depthSixFamilyObstruction54
  · exact depthSixFamilyObstruction55
  · exact depthSixFamilyObstruction56
  · exact depthSixFamilyObstruction57
  · exact depthSixFamilyObstruction58
  · exact depthSixFamilyObstruction59
  · exact depthSixFamilyObstruction60
  · exact depthSixFamilyObstruction61
  · exact depthSixFamilyObstruction62
  · exact depthSixFamilyObstruction63
  · exact depthSixFamilyObstruction64
  · exact depthSixFamilyObstruction65
  · exact depthSixFamilyObstruction66
  · exact depthSixFamilyObstruction67
  · exact depthSixFamilyObstruction68
  · exact depthSixFamilyObstruction69
  · exact depthSixFamilyObstruction70
  · exact depthSixFamilyObstruction71
  · exact depthSixFamilyObstruction72
  · exact depthSixFamilyObstruction73
  · exact depthSixFamilyObstruction74
  · exact depthSixFamilyObstruction75
  · exact depthSixFamilyObstruction76
  · exact depthSixFamilyObstruction77
  · exact depthSixFamilyObstruction78
  · exact depthSixFamilyObstruction79
  · exact depthSixFamilyObstruction80
  · exact depthSixFamilyObstruction81
  · exact depthSixFamilyObstruction82
  · exact depthSixFamilyObstruction83
  · exact depthSixFamilyObstruction84
  · exact depthSixFamilyObstruction85
  · exact depthSixFamilyObstruction86
  · exact depthSixFamilyObstruction87
  · exact depthSixFamilyObstruction88
  · exact depthSixFamilyObstruction89
  · exact depthSixFamilyObstruction90
  · exact depthSixFamilyObstruction91
  · exact depthSixFamilyObstruction92
  · exact depthSixFamilyObstruction93
  · exact depthSixFamilyObstruction94
  · exact depthSixFamilyObstruction95
  · exact depthSixFamilyObstruction96
  · exact depthSixFamilyObstruction97
  · exact depthSixFamilyObstruction98
  · exact depthSixFamilyObstruction99
  · exact depthSixFamilyObstruction100
  · exact depthSixFamilyObstruction101
  · exact depthSixFamilyObstruction102
  · exact depthSixFamilyObstruction103
  · exact depthSixFamilyObstruction104

end OMA.S_oeis_a383586
