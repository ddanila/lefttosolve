namespace OMA.S_oeis_a383586

private def eightReplayRows710 : Array ℕ := #[0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001, 0xb286644177ccb441b2864641777c2b41b2864441b6428641b4286441b6428441b6284441b4428441b4284441b7428441b2844441bc2b2841b286284162b286412b428641, 0xb4444441386644413866444138664441386644413866444138664441386644417cb4444138664441386644413866444138664441386644413866444138664441, 0x7dccb441b42864416988e741b2be8441b3c744417db2864169e62841b62844417db6284169e28441b44284417db2844177423841b4284441, 0xb4444441b3e8744132c74441b64284417ccb44417cb286412b466441b62844417c2b4441b3c74441bc2b4441b44284417ccb7441, 0x382c7641b64284417cc2b441b3e87441be82384162b28641b628444177ccb441b743c741382864412b428641, 0xb44444417c3864417c3864417c3864417dcb444166664441b62844417c38644169e74441be2b4441, 0x62b28641b743c4413828644177474441be823841b6284441b77d2b412b428641, 0xb4444441382c744166238441b743c441318b6441b62844413e477441, 0x77c3844177c3844177c3844164644441b6284441, 0xb44444417118b641be62b44164464441, 0x382c7412b428641, 0xb4444441]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked710 : eightTupleReplayBlockCheck 710 710 eightReplayRows710 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum710 : boundaryRowsCovered 2876 8 710 710 := by
  intro x b lo hi row index
  have eq : x = 710 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 710 b).mp row
  exact eightTupleReplayBlock_sound 710 b 710 eightReplayRows710 index ordered
    (by change b < 723; omega) eightReplayChecked710


private def eightReplayRows711 : Array ℕ := #[0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001, 0xb3c7744177ccb441b3c77741b2864441b6428641b4286441b6428441b6284441b4428441b4284441b7428441b28444416662384162b286412b428641, 0xb4444441b3c744413e744441b42864417c2b4441b642844123864441b62844417cb44441b3c774412b466441b428444177cb4441b7428441, 0xb42864417cc2b44169e28641b642844177ccb441b3c74441b62844417792b64169e28441b44284417db284412b428641, 0xb4444441bb2b6441b3e87441be62b44132c74441bb3e7441b6284441be2b44417c2b4441bb62b441b3c74441, 0xb6428441be642b417cc2b441b2be8441b3e87441b62844413828644177ccb4412b428641, 0xb44444417dccb4413e4774413828644166664441b62844417ccb4441b3e87441, 0x382c74417c32c741b743c4417cc2b441774744412b428641, 0xb444444177c3844177c3844177c38441b6284441, 0x3c7776417dccb44164644441, 0xb44444412b428641]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked711 : eightTupleReplayBlockCheck 711 711 eightReplayRows711 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum711 : boundaryRowsCovered 2876 8 711 711 := by
  intro x b lo hi row index
  have eq : x = 711 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 711 b).mp row
  exact eightTupleReplayBlock_sound 711 b 711 eightReplayRows711 index ordered
    (by change b < 722; omega) eightReplayChecked711


private def eightReplayRows712 : Array ℕ := #[0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001, 0x7cc2b441b3c77441b2864441b6428641b4286441b6428441b6284441b4428441b4284441b7428441b284444162b28641b2828441, 0xb4444441bb3e7441b3c74441744384413e744441be2b4441b6284441be2b74417cb444417cb28441b428444174438441, 0xb3e874417cc2b441b64284417db2864177ccb441b6284441b3c7444169e28441b44284417db28441, 0xb4444441b64284412b466441b3e874417ccb4441b628444132c74441382864417c2b4441, 0xb743c44162b286417cc2b44138286441b6284441b3e87441383c7641, 0xb44444417d3864417d38644166664441b62844417d386441, 0x77c3844177c3844177c38441b6284441, 0xb444444103828641bc62b441, 0x2b428641]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked712 : eightTupleReplayBlockCheck 712 712 eightReplayRows712 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum712 : boundaryRowsCovered 2876 8 712 712 := by
  intro x b lo hi row index
  have eq : x = 712 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 712 b).mp row
  exact eightTupleReplayBlock_sound 712 b 712 eightReplayRows712 index ordered
    (by change b < 722; omega) eightReplayChecked712


private def eightReplayRows713 : Array ℕ := #[0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001, 0x7cc2b441b2864441b3c77441b4286441b6428441b6284441b4428441b4284441b7428441b284444138286641, 0xb4444441b428644123864441b3c744417c2b4441b62844413e744441b44284417cb44441b4284441, 0x7dccb441b3e87441b2be844177c38641b628444177c3864169e28441b3c74441, 0xb44444417c3864417c3864417c386441b62844417c386441be2b4441, 0x38286441b743c4417cc2b441b62844412b428641, 0xb444444177c3844166664441b6284441, 0x38286412b428641, 0xb4444441]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked713 : eightTupleReplayBlockCheck 713 713 eightReplayRows713 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum713 : boundaryRowsCovered 2876 8 713 713 := by
  intro x b lo hi row index
  have eq : x = 713 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 713 b).mp row
  exact eightTupleReplayBlock_sound 713 b 713 eightReplayRows713 index ordered
    (by change b < 722; omega) eightReplayChecked713


private def eightReplayRows714 : Array ℕ := #[0x100000001000000010000000100000001000000010000000100000001000000010000000100000001, 0xb286444177ccb441b4286441b3c77441b6284441b4428441b4284441b7428441b2844441, 0xb4444441743844417438444174384441b3c74441743844417438444174384441, 0xb64284417cc2b441b3e87441b62844413828644169e28441, 0xb4444441382864413e477441b62844417ccb4441, 0x77c3844177c38441b6284441, 0xb444444166664441]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked714 : eightTupleReplayBlockCheck 714 714 eightReplayRows714 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum714 : boundaryRowsCovered 2876 8 714 714 := by
  intro x b lo hi row index
  have eq : x = 714 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 714 b).mp row
  exact eightTupleReplayBlock_sound 714 b 714 eightReplayRows714 index ordered
    (by change b < 721; omega) eightReplayChecked714


private def eightReplayRows715 : Array ℕ := #[0x10000000100000001000000010000000100000001000000010000000100000001, 0xb3c74441b4286441b6428441b6284441b3c77441b4284441b7428441, 0xb4444441b3e8744132c74441b62844417c2b4441b3c74441, 0x7dccb44138286441b6284441b3e87441, 0xb444444177c38441b6284441, 0x2b428641]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked715 : eightTupleReplayBlockCheck 715 715 eightReplayRows715 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum715 : boundaryRowsCovered 2876 8 715 715 := by
  intro x b lo hi row index
  have eq : x = 715 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 715 b).mp row
  exact eightTupleReplayBlock_sound 715 b 715 eightReplayRows715 index ordered
    (by change b < 721; omega) eightReplayChecked715


private def eightReplayRows716 : Array ℕ := #[0x1000000010000000100000001000000010000000100000001, 0xb4286441b3c74441b6284441b4428441b4284441, 0xb44444417c386441b6284441be2b4441, 0x77c38441b6284441, 0xb4444441]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked716 : eightTupleReplayBlockCheck 716 716 eightReplayRows716 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum716 : boundaryRowsCovered 2876 8 716 716 := by
  intro x b lo hi row index
  have eq : x = 716 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 716 b).mp row
  exact eightTupleReplayBlock_sound 716 b 716 eightReplayRows716 index ordered
    (by change b < 721; omega) eightReplayChecked716


private def eightReplayRows717 : Array ℕ := #[0x100000001000000010000000100000001, 0xb3e87441b6284441b3c74441, 0xb4444441b6284441]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked717 : eightTupleReplayBlockCheck 717 717 eightReplayRows717 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum717 : boundaryRowsCovered 2876 8 717 717 := by
  intro x b lo hi row index
  have eq : x = 717 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 717 b).mp row
  exact eightTupleReplayBlock_sound 717 b 717 eightReplayRows717 index ordered
    (by change b < 720; omega) eightReplayChecked717


private def eightReplayRows718 : Array ℕ := #[0x10000000100000001, 0xb6284441]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightReplayChecked718 : eightTupleReplayBlockCheck 718 718 eightReplayRows718 = true :=
  by decide +kernel

theorem depthEightBoundaryMinimum718 : boundaryRowsCovered 2876 8 718 718 := by
  intro x b lo hi row index
  have eq : x = 718 := by omega
  subst x
  obtain ⟨ordered, bound⟩ := (mem_boundaryRows_iff 2876 718 b).mp row
  exact eightTupleReplayBlock_sound 718 b 718 eightReplayRows718 index ordered
    (by change b < 720; omega) eightReplayChecked718


theorem depthEightBoundaryHigh : boundaryRowsCovered 2876 8 710 719 := by
  intro a b lo hi row index
  interval_cases a
  · exact depthEightBoundaryMinimum710 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum711 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum712 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum713 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum714 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum715 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum716 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum717 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum718 _ b (by decide) (by decide) row index
  · exact depthEightBoundaryMinimum719 _ b (by decide) (by decide) row index

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthEightUpper_of_remaining
    (remaining : boundaryRowsCovered 2876 8 1 709) : diameterAtMost 2876 8 := by
  apply depthEightUpper_of_rows
  intro a b lo hi row index
  by_cases lower : a ≤ 709
  · exact remaining a b lo lower row index
  · exact depthEightBoundaryHigh a b (by omega) hi row index

#print axioms depthEightUpper_of_remaining

end OMA.S_oeis_a383586
