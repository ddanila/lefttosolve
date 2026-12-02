namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch0Branch0 : auxiliarySafe 3 5 ![4856, 8, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch0Branch1 : auxiliarySafe 3 5 ![2420, 16, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch0Branch2 : auxiliarySafe 3 5 ![2428, 16, 633, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch0Branch3 : auxiliarySafe 3 5 ![2428, 16, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch0Branch4 : auxiliarySafe 3 5 ![1787, 8, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch0Branch5 : auxiliarySafe 3 5 ![2428, 8, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch0Branch0 : auxiliarySafe 3 6 ![2428, 8, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch1Branch0 : auxiliarySafe 3 5 ![2412, 16, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch1Branch1 : auxiliarySafe 3 5 ![1190, 32, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch1Branch2 : auxiliarySafe 3 5 ![1206, 32, 625, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch1Branch3 : auxiliarySafe 3 5 ![1206, 32, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch1Branch4 : auxiliarySafe 3 5 ![565, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch1Branch5 : auxiliarySafe 3 5 ![1206, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch0Branch1 : auxiliarySafe 3 6 ![1206, 16, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch2Branch0 : auxiliarySafe 3 5 ![2428, 16, 633, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch2Branch1 : auxiliarySafe 3 5 ![1198, 32, 633, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch2Branch2 : auxiliarySafe 3 5 ![1214, 32, 617, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch2Branch3 : auxiliarySafe 3 5 ![1214, 32, 633, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch2Branch4 : auxiliarySafe 3 5 ![581, 16, 1266, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch2Branch5 : auxiliarySafe 3 5 ![1214, 16, 1266, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch0Branch2 : auxiliarySafe 3 6 ![1214, 16, 633, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch3Branch0 : auxiliarySafe 3 5 ![2428, 16, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch3Branch1 : auxiliarySafe 3 5 ![1198, 32, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch3Branch2 : auxiliarySafe 3 5 ![1214, 32, 625, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch3Branch3 : auxiliarySafe 3 5 ![1214, 32, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch3Branch4 : auxiliarySafe 3 5 ![573, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch3Branch5 : auxiliarySafe 3 5 ![1214, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch0Branch3 : auxiliarySafe 3 6 ![1214, 16, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch4Branch0 : auxiliarySafe 3 5 ![1146, 8, 709, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch4Branch1 : auxiliarySafe 3 5 ![1146, 8, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch4Branch2 : auxiliarySafe 3 5 ![565, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch4Branch3 : auxiliarySafe 3 5 ![573, 16, 1274, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch4Branch4 : auxiliarySafe 3 5 ![573, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch4Branch5 : auxiliarySafe 3 5 ![573, 8, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch0Branch4 : auxiliarySafe 3 6 ![573, 8, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch5Branch0 : auxiliarySafe 3 5 ![2428, 8, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch5Branch1 : auxiliarySafe 3 5 ![2428, 8, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch5Branch2 : auxiliarySafe 3 5 ![1206, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch5Branch3 : auxiliarySafe 3 5 ![1214, 16, 1274, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch5Branch4 : auxiliarySafe 3 5 ![1214, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch0Branch5Branch5 : auxiliarySafe 3 5 ![1214, 8, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch0Branch5 : auxiliarySafe 3 6 ![1214, 8, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch0Branch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTailBranch0 : auxiliarySafe 3 7 ![1214, 8, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch0Branch5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch0Branch0 : auxiliarySafe 3 5 ![4856, 615, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch0Branch1 : auxiliarySafe 3 5 ![1813, 1230, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch0Branch2 : auxiliarySafe 3 5 ![2428, 1230, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch0Branch3 : auxiliarySafe 3 5 ![2394, 615, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch0Branch4 : auxiliarySafe 3 5 ![2428, 581, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch0Branch5 : auxiliarySafe 3 5 ![2428, 615, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch1Branch0 : auxiliarySafe 3 6 ![2428, 615, 34, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch1Branch0 : auxiliarySafe 3 5 ![1198, 631, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch1Branch1 : auxiliarySafe 3 5 ![1198, 1230, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch1Branch2 : auxiliarySafe 3 5 ![599, 2460, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch1Branch3 : auxiliarySafe 3 5 ![565, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch1Branch4 : auxiliarySafe 3 5 ![599, 1196, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch1Branch5 : auxiliarySafe 3 5 ![599, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch1Branch1 : auxiliarySafe 3 6 ![599, 1230, 34, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch2Branch0 : auxiliarySafe 3 5 ![2428, 16, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch2Branch1 : auxiliarySafe 3 5 ![2428, 1230, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch2Branch2 : auxiliarySafe 3 5 ![1214, 2460, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch2Branch3 : auxiliarySafe 3 5 ![1180, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch2Branch4 : auxiliarySafe 3 5 ![1214, 1196, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch2Branch5 : auxiliarySafe 3 5 ![1214, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch1Branch2 : auxiliarySafe 3 6 ![1214, 1230, 34, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch3Branch0 : auxiliarySafe 3 5 ![2360, 615, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch3Branch1 : auxiliarySafe 3 5 ![565, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch3Branch2 : auxiliarySafe 3 5 ![1180, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch3Branch3 : auxiliarySafe 3 5 ![1112, 615, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch3Branch4 : auxiliarySafe 3 5 ![1180, 547, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch3Branch5 : auxiliarySafe 3 5 ![1180, 615, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch1Branch3 : auxiliarySafe 3 6 ![1180, 615, 68, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch4Branch0 : auxiliarySafe 3 5 ![2428, 581, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch4Branch1 : auxiliarySafe 3 5 ![633, 1162, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch4Branch2 : auxiliarySafe 3 5 ![1214, 1162, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch4Branch3 : auxiliarySafe 3 5 ![1146, 581, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch4Branch4 : auxiliarySafe 3 5 ![1214, 513, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch4Branch5 : auxiliarySafe 3 5 ![1214, 581, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch1Branch4 : auxiliarySafe 3 6 ![1214, 581, 68, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch5Branch0 : auxiliarySafe 3 5 ![2428, 615, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch5Branch1 : auxiliarySafe 3 5 ![599, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch5Branch2 : auxiliarySafe 3 5 ![1214, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch5Branch3 : auxiliarySafe 3 5 ![1146, 615, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch5Branch4 : auxiliarySafe 3 5 ![1214, 547, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch1Branch5Branch5 : auxiliarySafe 3 5 ![1214, 615, 136, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch1Branch5 : auxiliarySafe 3 6 ![1214, 615, 68, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch1Branch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTailBranch1 : auxiliarySafe 3 7 ![1214, 615, 34, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch1Branch5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch0Branch0 : auxiliarySafe 3 5 ![4856, 615, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch0Branch1 : auxiliarySafe 3 5 ![1813, 1230, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch0Branch2 : auxiliarySafe 3 5 ![2428, 1230, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch0Branch3 : auxiliarySafe 3 5 ![2428, 1230, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch0Branch4 : auxiliarySafe 3 5 ![1787, 615, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch0Branch5 : auxiliarySafe 3 5 ![2428, 615, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch2Branch0 : auxiliarySafe 3 6 ![2428, 615, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch1Branch0 : auxiliarySafe 3 5 ![1198, 631, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch1Branch1 : auxiliarySafe 3 5 ![1198, 1230, 42, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch1Branch2 : auxiliarySafe 3 5 ![1198, 1230, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch1Branch3 : auxiliarySafe 3 5 ![599, 2460, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch1Branch4 : auxiliarySafe 3 5 ![599, 589, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch1Branch5 : auxiliarySafe 3 5 ![599, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch2Branch1 : auxiliarySafe 3 6 ![599, 1230, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch2Branch0 : auxiliarySafe 3 5 ![2428, 16, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch2Branch1 : auxiliarySafe 3 5 ![2428, 1230, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch2Branch2 : auxiliarySafe 3 5 ![1214, 2460, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch2Branch3 : auxiliarySafe 3 5 ![1188, 1230, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch2Branch4 : auxiliarySafe 3 5 ![1214, 1204, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch2Branch5 : auxiliarySafe 3 5 ![1214, 1230, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch2Branch2 : auxiliarySafe 3 6 ![1214, 1230, 26, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch3Branch0 : auxiliarySafe 3 5 ![2428, 16, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch3Branch1 : auxiliarySafe 3 5 ![2428, 1230, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch3Branch2 : auxiliarySafe 3 5 ![1214, 2460, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch3Branch3 : auxiliarySafe 3 5 ![573, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch3Branch4 : auxiliarySafe 3 5 ![1214, 589, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch3Branch5 : auxiliarySafe 3 5 ![1214, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch2Branch3 : auxiliarySafe 3 6 ![1214, 1230, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch4Branch0 : auxiliarySafe 3 5 ![1146, 42, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch4Branch1 : auxiliarySafe 3 5 ![1146, 615, 709, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch4Branch2 : auxiliarySafe 3 5 ![1146, 615, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch4Branch3 : auxiliarySafe 3 5 ![573, 1230, 667, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch4Branch4 : auxiliarySafe 3 5 ![573, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch4Branch5 : auxiliarySafe 3 5 ![573, 615, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch2Branch4 : auxiliarySafe 3 6 ![573, 615, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch5Branch0 : auxiliarySafe 3 5 ![2428, 615, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch5Branch1 : auxiliarySafe 3 5 ![2428, 615, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch5Branch2 : auxiliarySafe 3 5 ![599, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch5Branch3 : auxiliarySafe 3 5 ![1214, 1230, 667, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch5Branch4 : auxiliarySafe 3 5 ![1214, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch2Branch5Branch5 : auxiliarySafe 3 5 ![1214, 615, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch2Branch5 : auxiliarySafe 3 6 ![1214, 615, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch2Branch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTailBranch2 : auxiliarySafe 3 7 ![1214, 615, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch2Branch5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch0Branch0 : auxiliarySafe 3 5 ![2428, 623, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch0Branch1 : auxiliarySafe 3 5 ![591, 1246, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch0Branch2 : auxiliarySafe 3 5 ![1214, 1246, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch0Branch3 : auxiliarySafe 3 5 ![1188, 623, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch0Branch4 : auxiliarySafe 3 5 ![1214, 597, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch0Branch5 : auxiliarySafe 3 5 ![1214, 623, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch3Branch0 : auxiliarySafe 3 6 ![1214, 623, 26, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch1Branch0 : auxiliarySafe 3 5 ![2428, 16, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch1Branch1 : auxiliarySafe 3 5 ![2428, 1230, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch1Branch2 : auxiliarySafe 3 5 ![1214, 2460, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch1Branch3 : auxiliarySafe 3 5 ![1188, 1230, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch1Branch4 : auxiliarySafe 3 5 ![1214, 1204, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch1Branch5 : auxiliarySafe 3 5 ![1214, 1230, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch3Branch1 : auxiliarySafe 3 6 ![1214, 1230, 26, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch2Branch0 : auxiliarySafe 3 5 ![1214, 1853, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch2Branch1 : auxiliarySafe 3 5 ![1214, 2460, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch2Branch2 : auxiliarySafe 3 5 ![607, 4920, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch2Branch3 : auxiliarySafe 3 5 ![581, 2460, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch2Branch4 : auxiliarySafe 3 5 ![607, 2434, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch2Branch5 : auxiliarySafe 3 5 ![607, 2460, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch3Branch2 : auxiliarySafe 3 6 ![607, 2460, 26, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch3Branch0 : auxiliarySafe 3 5 ![1162, 649, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch3Branch1 : auxiliarySafe 3 5 ![1162, 1230, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch3Branch2 : auxiliarySafe 3 5 ![581, 2460, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch3Branch3 : auxiliarySafe 3 5 ![529, 1230, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch3Branch4 : auxiliarySafe 3 5 ![581, 1178, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch3Branch5 : auxiliarySafe 3 5 ![581, 1230, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch3Branch3 : auxiliarySafe 3 6 ![581, 1230, 52, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch4Branch0 : auxiliarySafe 3 5 ![1214, 597, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch4Branch1 : auxiliarySafe 3 5 ![1214, 1204, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch4Branch2 : auxiliarySafe 3 5 ![607, 2408, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch4Branch3 : auxiliarySafe 3 5 ![555, 1204, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch4Branch4 : auxiliarySafe 3 5 ![607, 1152, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch4Branch5 : auxiliarySafe 3 5 ![607, 1204, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch3Branch4 : auxiliarySafe 3 6 ![607, 1204, 52, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch5Branch0 : auxiliarySafe 3 5 ![1214, 623, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch5Branch1 : auxiliarySafe 3 5 ![1214, 1230, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch5Branch2 : auxiliarySafe 3 5 ![607, 2460, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch5Branch3 : auxiliarySafe 3 5 ![555, 1230, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch5Branch4 : auxiliarySafe 3 5 ![607, 1178, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch3Branch5Branch5 : auxiliarySafe 3 5 ![607, 1230, 104, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch3Branch5 : auxiliarySafe 3 6 ![607, 1230, 52, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch3Branch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTailBranch3 : auxiliarySafe 3 7 ![607, 1230, 26, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch3Branch5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch0Branch0 : auxiliarySafe 3 5 ![2428, 623, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch0Branch1 : auxiliarySafe 3 5 ![591, 1246, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch0Branch2 : auxiliarySafe 3 5 ![1214, 1246, 18, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch0Branch3 : auxiliarySafe 3 5 ![1214, 1246, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch0Branch4 : auxiliarySafe 3 5 ![573, 623, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch0Branch5 : auxiliarySafe 3 5 ![1214, 623, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch4Branch0 : auxiliarySafe 3 6 ![1214, 623, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch1Branch0 : auxiliarySafe 3 5 ![2428, 16, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch1Branch1 : auxiliarySafe 3 5 ![2428, 1230, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch1Branch2 : auxiliarySafe 3 5 ![1214, 2460, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch1Branch3 : auxiliarySafe 3 5 ![1180, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch1Branch4 : auxiliarySafe 3 5 ![1214, 1196, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch1Branch5 : auxiliarySafe 3 5 ![1214, 1230, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch4Branch1 : auxiliarySafe 3 6 ![1214, 1230, 34, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch2Branch0 : auxiliarySafe 3 5 ![2428, 16, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch2Branch1 : auxiliarySafe 3 5 ![2428, 1230, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch2Branch2 : auxiliarySafe 3 5 ![1214, 2460, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch2Branch3 : auxiliarySafe 3 5 ![573, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch2Branch4 : auxiliarySafe 3 5 ![1214, 589, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch2Branch5 : auxiliarySafe 3 5 ![1214, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch4Branch2 : auxiliarySafe 3 6 ![1214, 1230, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch3Branch0 : auxiliarySafe 3 5 ![1214, 1853, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch3Branch1 : auxiliarySafe 3 5 ![1214, 2460, 34, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch3Branch2 : auxiliarySafe 3 5 ![1214, 2460, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch3Branch3 : auxiliarySafe 3 5 ![607, 4920, 641, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch3Branch4 : auxiliarySafe 3 5 ![607, 1819, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch3Branch5 : auxiliarySafe 3 5 ![607, 2460, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch4Branch3 : auxiliarySafe 3 6 ![607, 2460, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch4Branch0 : auxiliarySafe 3 5 ![1214, 589, 675, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch4Branch1 : auxiliarySafe 3 5 ![1214, 589, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch4Branch2 : auxiliarySafe 3 5 ![18, 1178, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch4Branch3 : auxiliarySafe 3 5 ![607, 1178, 693, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch4Branch4 : auxiliarySafe 3 5 ![607, 1178, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch4Branch5 : auxiliarySafe 3 5 ![607, 589, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch4Branch4 : auxiliarySafe 3 6 ![607, 589, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch5Branch0 : auxiliarySafe 3 5 ![1214, 623, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch5Branch1 : auxiliarySafe 3 5 ![1214, 1230, 675, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch5Branch2 : auxiliarySafe 3 5 ![1214, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch5Branch3 : auxiliarySafe 3 5 ![607, 2460, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch5Branch4 : auxiliarySafe 3 5 ![607, 2460, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch4Branch5Branch5 : auxiliarySafe 3 5 ![607, 1230, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch4Branch5 : auxiliarySafe 3 6 ![607, 1230, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch4Branch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTailBranch4 : auxiliarySafe 3 7 ![607, 1230, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch4Branch5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch0Branch0 : auxiliarySafe 3 5 ![2428, 8, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch0Branch1 : auxiliarySafe 3 5 ![2428, 8, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch0Branch2 : auxiliarySafe 3 5 ![1206, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch0Branch3 : auxiliarySafe 3 5 ![1214, 16, 1274, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch0Branch4 : auxiliarySafe 3 5 ![1214, 16, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch0Branch5 : auxiliarySafe 3 5 ![1214, 8, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch5Branch0 : auxiliarySafe 3 6 ![1214, 8, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch1Branch0 : auxiliarySafe 3 5 ![2428, 615, 675, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch1Branch1 : auxiliarySafe 3 5 ![599, 1230, 675, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch1Branch2 : auxiliarySafe 3 5 ![1214, 1230, 60, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch1Branch3 : auxiliarySafe 3 5 ![1214, 1230, 675, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch1Branch4 : auxiliarySafe 3 5 ![539, 615, 1350, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch1Branch5 : auxiliarySafe 3 5 ![1214, 615, 1350, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch5Branch1 : auxiliarySafe 3 6 ![1214, 615, 675, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch2Branch0 : auxiliarySafe 3 5 ![2428, 615, 68, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch2Branch1 : auxiliarySafe 3 5 ![2428, 615, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch2Branch2 : auxiliarySafe 3 5 ![599, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch2Branch3 : auxiliarySafe 3 5 ![1214, 1230, 667, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch2Branch4 : auxiliarySafe 3 5 ![1214, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch2Branch5 : auxiliarySafe 3 5 ![1214, 615, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch5Branch2 : auxiliarySafe 3 6 ![1214, 615, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch3Branch0 : auxiliarySafe 3 5 ![1214, 623, 667, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch3Branch1 : auxiliarySafe 3 5 ![1214, 1230, 60, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch3Branch2 : auxiliarySafe 3 5 ![1214, 1230, 667, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch3Branch3 : auxiliarySafe 3 5 ![607, 2460, 667, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch3Branch4 : auxiliarySafe 3 5 ![607, 563, 1334, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch3Branch5 : auxiliarySafe 3 5 ![607, 1230, 1334, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch5Branch3 : auxiliarySafe 3 6 ![607, 1230, 667, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch4Branch0 : auxiliarySafe 3 5 ![1214, 623, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch4Branch1 : auxiliarySafe 3 5 ![1214, 1230, 675, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch4Branch2 : auxiliarySafe 3 5 ![1214, 1230, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch4Branch3 : auxiliarySafe 3 5 ![607, 2460, 52, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch4Branch4 : auxiliarySafe 3 5 ![607, 2460, 1282, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch4Branch5 : auxiliarySafe 3 5 ![607, 1230, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch5Branch4 : auxiliarySafe 3 6 ![607, 1230, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch5Branch0 : auxiliarySafe 3 5 ![1214, 8, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch5Branch1 : auxiliarySafe 3 5 ![1214, 615, 1957, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch5Branch2 : auxiliarySafe 3 5 ![1214, 615, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch5Branch3 : auxiliarySafe 3 5 ![607, 1230, 1949, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch5Branch4 : auxiliarySafe 3 5 ![607, 1230, 2564, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
theorem depthEightTailBranch5Branch5Branch5 : auxiliarySafe 3 5 ![607, 615, 5128, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem depthEightTailBranch5Branch5 : auxiliarySafe 3 6 ![607, 615, 2564, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthEightTailBranch5Branch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTailBranch5 : auxiliarySafe 3 7 ![607, 615, 1282, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthEightTailBranch5Branch5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem depthEightAuxSafe : auxiliarySafe 3 8 ![607, 615, 641, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ depthEightTailBranch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ depthEightTailBranch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ depthEightTailBranch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ depthEightTailBranch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ depthEightTailBranch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ depthEightTailBranch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthEightTail (S : ℕ) (large : 165318 < S) : ¬ diameterAtMost S 8 :=
  auxiliaryTail 8 607 615 641 S 641 (by decide) (by decide) (by decide) large depthEightAuxSafe

#print axioms depthEightTail

end OMA.S_oeis_a383586
