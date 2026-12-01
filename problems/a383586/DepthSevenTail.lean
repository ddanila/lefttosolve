namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch0Branch0 : auxiliarySafe 3 5 ![620, 29, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch0Branch1 : auxiliarySafe 3 5 ![281, 58, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch0Branch2 : auxiliarySafe 3 5 ![310, 58, 161, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch0Branch3 : auxiliarySafe 3 5 ![310, 58, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch0Branch4 : auxiliarySafe 3 5 ![120, 29, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch0Branch5 : auxiliarySafe 3 5 ![310, 29, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

private theorem depthSevenAuxSafeBranch0 : auxiliarySafe 3 6 ![310, 29, 190, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch0Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch0Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch0Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch0Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch0Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch0Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch1Branch0 : auxiliarySafe 3 5 ![620, 184, 35, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch1Branch1 : auxiliarySafe 3 5 ![126, 368, 35, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch1Branch2 : auxiliarySafe 3 5 ![310, 368, 35, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch1Branch3 : auxiliarySafe 3 5 ![275, 184, 70, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch1Branch4 : auxiliarySafe 3 5 ![310, 149, 70, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch1Branch5 : auxiliarySafe 3 5 ![310, 184, 70, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

private theorem depthSevenAuxSafeBranch1 : auxiliarySafe 3 6 ![310, 184, 35, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch1Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch1Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch1Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch1Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch1Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch1Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch2Branch0 : auxiliarySafe 3 5 ![620, 184, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch2Branch1 : auxiliarySafe 3 5 ![126, 368, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch2Branch2 : auxiliarySafe 3 5 ![310, 368, 6, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch2Branch3 : auxiliarySafe 3 5 ![310, 368, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch2Branch4 : auxiliarySafe 3 5 ![120, 184, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch2Branch5 : auxiliarySafe 3 5 ![310, 184, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

private theorem depthSevenAuxSafeBranch2 : auxiliarySafe 3 6 ![310, 184, 190, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch2Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch2Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch2Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch2Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch2Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch2Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch3Branch0 : auxiliarySafe 3 5 ![310, 213, 6, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch3Branch1 : auxiliarySafe 3 5 ![310, 368, 6, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch3Branch2 : auxiliarySafe 3 5 ![155, 736, 6, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch3Branch3 : auxiliarySafe 3 5 ![149, 368, 12, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch3Branch4 : auxiliarySafe 3 5 ![155, 362, 12, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch3Branch5 : auxiliarySafe 3 5 ![155, 368, 12, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

private theorem depthSevenAuxSafeBranch3 : auxiliarySafe 3 6 ![155, 368, 6, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch3Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch3Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch3Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch3Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch3Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch3Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch4Branch0 : auxiliarySafe 3 5 ![310, 213, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch4Branch1 : auxiliarySafe 3 5 ![310, 368, 35, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch4Branch2 : auxiliarySafe 3 5 ![310, 368, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch4Branch3 : auxiliarySafe 3 5 ![155, 736, 190, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch4Branch4 : auxiliarySafe 3 5 ![155, 178, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch4Branch5 : auxiliarySafe 3 5 ![155, 368, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

private theorem depthSevenAuxSafeBranch4 : auxiliarySafe 3 6 ![155, 368, 190, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch4Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch4Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch4Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch4Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch4Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch4Branch5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch5Branch0 : auxiliarySafe 3 5 ![310, 29, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch5Branch1 : auxiliarySafe 3 5 ![310, 184, 225, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch5Branch2 : auxiliarySafe 3 5 ![310, 184, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch5Branch3 : auxiliarySafe 3 5 ![155, 368, 196, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch5Branch4 : auxiliarySafe 3 5 ![155, 368, 380, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSevenAuxSafeBranch5Branch5 : auxiliarySafe 3 5 ![155, 184, 760, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

private theorem depthSevenAuxSafeBranch5 : auxiliarySafe 3 6 ![155, 184, 380, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch5Branch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch5Branch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch5Branch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch5Branch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch5Branch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSevenAuxSafeBranch5Branch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthSevenAuxSafe : auxiliarySafe 3 7 ![155, 184, 190, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthSevenAuxSafeBranch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthSevenAuxSafeBranch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthSevenAuxSafeBranch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthSevenAuxSafeBranch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthSevenAuxSafeBranch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ depthSevenAuxSafeBranch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthSevenTail (S : ℕ) (large : 24659 < S) : ¬ diameterAtMost S 7 :=
  auxiliaryTail 7 155 184 190 S 190 (by decide) (by decide) (by decide) large depthSevenAuxSafe

end OMA.S_oeis_a383586
