namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem residual2928Depth6State56_244_817_1811 : canEmptyFour 6 56 244 817 1811 = false := by decide +kernel

theorem residual2928Depth6State89_211_640_1988 : canEmptyFour 6 89 211 640 1988 = false := by decide +kernel

theorem residual2928Depth6State89_422_1212_1205 : canEmptyFour 6 89 422 1212 1205 = false := by decide +kernel

theorem residual2928Depth6State89_422_1423_994 : canEmptyFour 6 89 422 1423 994 = false := by decide +kernel

theorem residual2928Depth6State89_422_1634_783 : canEmptyFour 6 89 422 1634 783 = false := by decide +kernel

theorem residual2928Depth6State89_844_184_1811 : canEmptyFour 6 89 844 184 1811 = false := by decide +kernel

theorem residual2928Depth6State89_844_395_1600 : canEmptyFour 6 89 844 395 1600 = false := by decide +kernel

theorem residual2928Depth6State89_844_606_1389 : canEmptyFour 6 89 844 606 1389 = false := by decide +kernel

theorem residual2928Depth6State89_844_817_1178 : canEmptyFour 6 89 844 817 1178 = false := by decide +kernel

theorem residual2928Depth6State178_122_1634_994 : canEmptyFour 6 178 122 1634 994 = false := by decide +kernel

theorem residual2928Depth6State178_211_1456_1083 : canEmptyFour 6 178 211 1456 1083 = false := by decide +kernel

theorem residual2928Depth6State178_211_1545_994 : canEmptyFour 6 178 211 1545 994 = false := by decide +kernel

theorem residual2928Depth6State178_211_1634_905 : canEmptyFour 6 178 211 1634 905 = false := by decide +kernel

theorem residual2928Depth6State178_244_695_1811 : canEmptyFour 6 178 244 695 1811 = false := by decide +kernel

theorem residual2928Depth6State178_244_817_1689 : canEmptyFour 6 178 244 817 1689 = false := by decide +kernel

theorem residual2928Depth6State178_333_606_1811 : canEmptyFour 6 178 333 606 1811 = false := by decide +kernel

theorem residual2928Depth6State178_333_817_1600 : canEmptyFour 6 178 333 817 1600 = false := by decide +kernel

theorem residual2928Depth6State178_422_517_1811 : canEmptyFour 6 178 422 517 1811 = false := by decide +kernel

theorem residual2928Depth6State178_422_606_1722 : canEmptyFour 6 178 422 606 1722 = false := by decide +kernel

theorem residual2928Depth6State178_422_728_1600 : canEmptyFour 6 178 422 728 1600 = false := by decide +kernel

theorem residual2928Depth6State178_422_817_1511 : canEmptyFour 6 178 422 817 1511 = false := by decide +kernel

theorem residual2928Depth6State356_33_728_1811 : canEmptyFour 6 356 33 728 1811 = false := by decide +kernel

theorem residual2928Depth6State356_33_817_1722 : canEmptyFour 6 356 33 817 1722 = false := by decide +kernel

theorem residual2928Depth6State356_122_639_1811 : canEmptyFour 6 356 122 639 1811 = false := by decide +kernel

theorem residual2928Depth6State356_122_817_1633 : canEmptyFour 6 356 122 817 1633 = false := by decide +kernel

theorem residual2928Depth6State356_211_550_1811 : canEmptyFour 6 356 211 550 1811 = false := by decide +kernel

theorem residual2928Depth6State356_211_639_1722 : canEmptyFour 6 356 211 639 1722 = false := by decide +kernel

theorem residual2928Depth6State356_211_728_1633 : canEmptyFour 6 356 211 728 1633 = false := by decide +kernel

theorem residual2928Depth6State356_211_817_1544 : canEmptyFour 6 356 211 817 1544 = false := by decide +kernel

theorem residual2928Depth7State89_211_1634_994 : canEmptyFour 7 89 211 1634 994 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth6State178_122_1634_994, residual2928Depth6State178_211_1545_994, residual2928Depth6State178_211_1634_905, residual2928Depth6State89_422_1423_994, residual2928Depth6State89_422_1634_783, residual2928Depth6State89_211_640_1988]

theorem residual2928Depth7State89_422_606_1811 : canEmptyFour 7 89 422 606 1811 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth6State178_333_606_1811, residual2928Depth6State178_422_517_1811, residual2928Depth6State178_422_606_1722, residual2928Depth6State89_844_184_1811, residual2928Depth6State89_844_606_1389, residual2928Depth6State89_422_1212_1205]

theorem residual2928Depth7State89_422_817_1600 : canEmptyFour 7 89 422 817 1600 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth6State178_333_817_1600, residual2928Depth6State178_422_728_1600, residual2928Depth6State178_422_817_1511, residual2928Depth6State89_844_395_1600, residual2928Depth6State89_844_817_1178, residual2928Depth6State89_422_1634_783]

theorem residual2928Depth7State178_122_817_1811 : canEmptyFour 7 178 122 817 1811 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth6State356_122_639_1811, residual2928Depth6State356_122_817_1633, residual2928Depth6State56_244_817_1811, residual2928Depth6State178_244_695_1811, residual2928Depth6State178_244_817_1689, residual2928Depth6State178_122_1634_994]

theorem residual2928Depth7State178_211_728_1811 : canEmptyFour 7 178 211 728 1811 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth6State356_33_728_1811, residual2928Depth6State356_211_550_1811, residual2928Depth6State356_211_728_1633, residual2928Depth6State178_422_517_1811, residual2928Depth6State178_422_728_1600, residual2928Depth6State178_211_1456_1083]

theorem residual2928Depth7State178_211_817_1722 : canEmptyFour 7 178 211 817 1722 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth6State356_33_817_1722, residual2928Depth6State356_211_639_1722, residual2928Depth6State356_211_817_1544, residual2928Depth6State178_422_606_1722, residual2928Depth6State178_422_817_1511, residual2928Depth6State178_211_1634_905]

theorem residual2928Depth8State89_211_817_1811 : canEmptyFour 8 89 211 817 1811 = false := by
  rw [canEmptyFour]
  norm_num [residual2928Depth7State178_122_817_1811, residual2928Depth7State178_211_728_1811, residual2928Depth7State178_211_817_1722, residual2928Depth7State89_422_606_1811, residual2928Depth7State89_422_817_1600, residual2928Depth7State89_211_1634_994]

theorem depthEightResidual2928 : ¬ diameterAtMost 2928 8 := by
  intro upper
  have reached := upper ![89, 211, 817, 1811] (by decide)
  have accepted := (canEmptyCheckFast_spec 8 _).mpr reached
  rw [← canEmptyFour_spec] at accepted
  simp [residual2928Depth8State89_211_817_1811] at accepted

end OMA.S_oeis_a383586
