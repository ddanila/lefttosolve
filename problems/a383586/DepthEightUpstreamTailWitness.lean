namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child0Child0 : auxiliarySafe 3 5 ![256, 36, 357, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child0Child1 : auxiliarySafe 3 5 ![256, 36, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child0Child2 : auxiliarySafe 3 5 ![92, 72, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child0Child3 : auxiliarySafe 3 5 ![128, 72, 449, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child0Child4 : auxiliarySafe 3 5 ![128, 72, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child0Child5 : auxiliarySafe 3 5 ![128, 36, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe0Child0 : auxiliarySafe 3 6 ![128, 36, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child0Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child1Child0 : auxiliarySafe 3 5 ![256, 100, 293, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child1Child1 : auxiliarySafe 3 5 ![256, 100, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child1Child2 : auxiliarySafe 3 5 ![28, 200, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child1Child3 : auxiliarySafe 3 5 ![128, 200, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child1Child4 : auxiliarySafe 3 5 ![128, 200, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child1Child5 : auxiliarySafe 3 5 ![128, 100, 842, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe0Child1 : auxiliarySafe 3 6 ![128, 100, 421, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child1Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child2Child0 : auxiliarySafe 3 5 ![256, 100, 357, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child2Child1 : auxiliarySafe 3 5 ![256, 100, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child2Child2 : auxiliarySafe 3 5 ![28, 200, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child2Child3 : auxiliarySafe 3 5 ![128, 200, 385, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child2Child4 : auxiliarySafe 3 5 ![128, 200, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child2Child5 : auxiliarySafe 3 5 ![128, 100, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe0Child2 : auxiliarySafe 3 6 ![128, 100, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child2Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child3Child0 : auxiliarySafe 3 5 ![128, 136, 385, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child3Child1 : auxiliarySafe 3 5 ![128, 200, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child3Child2 : auxiliarySafe 3 5 ![128, 200, 385, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child3Child3 : auxiliarySafe 3 5 ![64, 400, 185, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child3Child4 : auxiliarySafe 3 5 ![64, 400, 385, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child3Child5 : auxiliarySafe 3 5 ![64, 200, 770, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe0Child3 : auxiliarySafe 3 6 ![64, 200, 385, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child3Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child4Child0 : auxiliarySafe 3 5 ![128, 136, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child4Child1 : auxiliarySafe 3 5 ![128, 200, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child4Child2 : auxiliarySafe 3 5 ![128, 200, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child4Child3 : auxiliarySafe 3 5 ![64, 400, 285, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child4Child4 : auxiliarySafe 3 5 ![64, 400, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child4Child5 : auxiliarySafe 3 5 ![64, 200, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe0Child4 : auxiliarySafe 3 6 ![64, 200, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child4Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child5Child0 : auxiliarySafe 3 5 ![128, 36, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child5Child1 : auxiliarySafe 3 5 ![128, 100, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child5Child2 : auxiliarySafe 3 5 ![128, 100, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child5Child3 : auxiliarySafe 3 5 ![64, 200, 870, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child5Child4 : auxiliarySafe 3 5 ![64, 200, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe0Child5Child5 : auxiliarySafe 3 5 ![64, 100, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe0Child5 : auxiliarySafe 3 6 ![64, 100, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe0Child5Child5
      intro k hk
      fin_cases k <;> simp_all

theorem eightUpstreamSafe0 : auxiliarySafe 3 7 ![64, 100, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe0Child5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child0Child0 : auxiliarySafe 3 5 ![256, 68, 325, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child0Child1 : auxiliarySafe 3 5 ![256, 68, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child0Child2 : auxiliarySafe 3 5 ![60, 136, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child0Child3 : auxiliarySafe 3 5 ![128, 136, 385, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child0Child4 : auxiliarySafe 3 5 ![128, 136, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child0Child5 : auxiliarySafe 3 5 ![128, 68, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe1Child0 : auxiliarySafe 3 6 ![128, 68, 453, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child0Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child1Child0 : auxiliarySafe 3 5 ![256, 4, 389, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child1Child1 : auxiliarySafe 3 5 ![256, 132, 261, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child1Child2 : auxiliarySafe 3 5 ![256, 132, 389, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child1Child3 : auxiliarySafe 3 5 ![128, 264, 257, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child1Child4 : auxiliarySafe 3 5 ![128, 264, 389, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child1Child5 : auxiliarySafe 3 5 ![128, 132, 778, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe1Child1 : auxiliarySafe 3 6 ![128, 132, 389, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child1Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child2Child0 : auxiliarySafe 3 5 ![256, 4, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child2Child1 : auxiliarySafe 3 5 ![256, 132, 325, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child2Child2 : auxiliarySafe 3 5 ![256, 132, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child2Child3 : auxiliarySafe 3 5 ![128, 264, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child2Child4 : auxiliarySafe 3 5 ![128, 264, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child2Child5 : auxiliarySafe 3 5 ![128, 132, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe1Child2 : auxiliarySafe 3 6 ![128, 132, 453, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child2Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child3Child0 : auxiliarySafe 3 5 ![128, 200, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child3Child1 : auxiliarySafe 3 5 ![128, 264, 257, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child3Child2 : auxiliarySafe 3 5 ![128, 264, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child3Child3 : auxiliarySafe 3 5 ![64, 528, 57, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child3Child4 : auxiliarySafe 3 5 ![64, 528, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child3Child5 : auxiliarySafe 3 5 ![64, 264, 642, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe1Child3 : auxiliarySafe 3 6 ![64, 264, 321, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child3Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child4Child0 : auxiliarySafe 3 5 ![128, 200, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child4Child1 : auxiliarySafe 3 5 ![128, 264, 389, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child4Child2 : auxiliarySafe 3 5 ![128, 264, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child4Child3 : auxiliarySafe 3 5 ![64, 528, 189, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child4Child4 : auxiliarySafe 3 5 ![64, 528, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child4Child5 : auxiliarySafe 3 5 ![64, 264, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe1Child4 : auxiliarySafe 3 6 ![64, 264, 453, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child4Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child5Child0 : auxiliarySafe 3 5 ![128, 68, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child5Child1 : auxiliarySafe 3 5 ![128, 132, 842, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child5Child2 : auxiliarySafe 3 5 ![128, 132, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child5Child3 : auxiliarySafe 3 5 ![64, 264, 774, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child5Child4 : auxiliarySafe 3 5 ![64, 264, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe1Child5Child5 : auxiliarySafe 3 5 ![64, 132, 1812, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe1Child5 : auxiliarySafe 3 6 ![64, 132, 906, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe1Child5Child5
      intro k hk
      fin_cases k <;> simp_all

theorem eightUpstreamSafe1 : auxiliarySafe 3 7 ![64, 132, 453, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe1Child5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child0Child0 : auxiliarySafe 3 5 ![256, 68, 357, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child0Child1 : auxiliarySafe 3 5 ![256, 68, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child0Child2 : auxiliarySafe 3 5 ![60, 136, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child0Child3 : auxiliarySafe 3 5 ![128, 136, 417, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child0Child4 : auxiliarySafe 3 5 ![128, 136, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child0Child5 : auxiliarySafe 3 5 ![128, 68, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe2Child0 : auxiliarySafe 3 6 ![128, 68, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child0Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child1Child0 : auxiliarySafe 3 5 ![256, 4, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child1Child1 : auxiliarySafe 3 5 ![256, 132, 293, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child1Child2 : auxiliarySafe 3 5 ![256, 132, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child1Child3 : auxiliarySafe 3 5 ![128, 264, 289, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child1Child4 : auxiliarySafe 3 5 ![128, 264, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child1Child5 : auxiliarySafe 3 5 ![128, 132, 842, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe2Child1 : auxiliarySafe 3 6 ![128, 132, 421, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child1Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child2Child0 : auxiliarySafe 3 5 ![256, 4, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child2Child1 : auxiliarySafe 3 5 ![256, 132, 357, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child2Child2 : auxiliarySafe 3 5 ![256, 132, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child2Child3 : auxiliarySafe 3 5 ![128, 264, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child2Child4 : auxiliarySafe 3 5 ![128, 264, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child2Child5 : auxiliarySafe 3 5 ![128, 132, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe2Child2 : auxiliarySafe 3 6 ![128, 132, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child2Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child3Child0 : auxiliarySafe 3 5 ![128, 200, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child3Child1 : auxiliarySafe 3 5 ![128, 264, 289, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child3Child2 : auxiliarySafe 3 5 ![128, 264, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child3Child3 : auxiliarySafe 3 5 ![64, 528, 89, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child3Child4 : auxiliarySafe 3 5 ![64, 528, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child3Child5 : auxiliarySafe 3 5 ![64, 264, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe2Child3 : auxiliarySafe 3 6 ![64, 264, 353, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child3Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child4Child0 : auxiliarySafe 3 5 ![128, 200, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child4Child1 : auxiliarySafe 3 5 ![128, 264, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child4Child2 : auxiliarySafe 3 5 ![128, 264, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child4Child3 : auxiliarySafe 3 5 ![64, 528, 221, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child4Child4 : auxiliarySafe 3 5 ![64, 528, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child4Child5 : auxiliarySafe 3 5 ![64, 264, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe2Child4 : auxiliarySafe 3 6 ![64, 264, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child4Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child5Child0 : auxiliarySafe 3 5 ![128, 68, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child5Child1 : auxiliarySafe 3 5 ![128, 132, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child5Child2 : auxiliarySafe 3 5 ![128, 132, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child5Child3 : auxiliarySafe 3 5 ![64, 264, 838, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child5Child4 : auxiliarySafe 3 5 ![64, 264, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe2Child5Child5 : auxiliarySafe 3 5 ![64, 132, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe2Child5 : auxiliarySafe 3 6 ![64, 132, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe2Child5Child5
      intro k hk
      fin_cases k <;> simp_all

theorem eightUpstreamSafe2 : auxiliarySafe 3 7 ![64, 132, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe2Child5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child0Child0 : auxiliarySafe 3 5 ![128, 168, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child0Child1 : auxiliarySafe 3 5 ![128, 232, 289, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child0Child2 : auxiliarySafe 3 5 ![128, 232, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child0Child3 : auxiliarySafe 3 5 ![64, 464, 121, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child0Child4 : auxiliarySafe 3 5 ![64, 464, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child0Child5 : auxiliarySafe 3 5 ![64, 232, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe3Child0 : auxiliarySafe 3 6 ![64, 232, 353, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child0Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child1Child0 : auxiliarySafe 3 5 ![128, 200, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child1Child1 : auxiliarySafe 3 5 ![128, 264, 257, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child1Child2 : auxiliarySafe 3 5 ![128, 264, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child1Child3 : auxiliarySafe 3 5 ![64, 528, 57, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child1Child4 : auxiliarySafe 3 5 ![64, 528, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child1Child5 : auxiliarySafe 3 5 ![64, 264, 642, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe3Child1 : auxiliarySafe 3 6 ![64, 264, 321, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child1Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child2Child0 : auxiliarySafe 3 5 ![128, 200, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child2Child1 : auxiliarySafe 3 5 ![128, 264, 289, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child2Child2 : auxiliarySafe 3 5 ![128, 264, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child2Child3 : auxiliarySafe 3 5 ![64, 528, 89, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child2Child4 : auxiliarySafe 3 5 ![64, 528, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child2Child5 : auxiliarySafe 3 5 ![64, 264, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe3Child2 : auxiliarySafe 3 6 ![64, 264, 353, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child2Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child3Child0 : auxiliarySafe 3 5 ![64, 496, 89, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child3Child1 : auxiliarySafe 3 5 ![64, 528, 57, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child3Child2 : auxiliarySafe 3 5 ![64, 528, 89, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child3Child3 : auxiliarySafe 3 5 ![32, 1056, 89, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child3Child4 : auxiliarySafe 3 5 ![32, 439, 178, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child3Child5 : auxiliarySafe 3 5 ![32, 528, 178, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe3Child3 : auxiliarySafe 3 6 ![32, 528, 89, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child3Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child4Child0 : auxiliarySafe 3 5 ![64, 496, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child4Child1 : auxiliarySafe 3 5 ![64, 528, 321, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child4Child2 : auxiliarySafe 3 5 ![64, 528, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child4Child3 : auxiliarySafe 3 5 ![32, 1056, 353, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child4Child4 : auxiliarySafe 3 5 ![32, 175, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child4Child5 : auxiliarySafe 3 5 ![32, 528, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe3Child4 : auxiliarySafe 3 6 ![32, 528, 353, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child4Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child5Child0 : auxiliarySafe 3 5 ![64, 232, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child5Child1 : auxiliarySafe 3 5 ![64, 264, 674, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child5Child2 : auxiliarySafe 3 5 ![64, 264, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child5Child3 : auxiliarySafe 3 5 ![32, 528, 442, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child5Child4 : auxiliarySafe 3 5 ![32, 528, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe3Child5Child5 : auxiliarySafe 3 5 ![32, 264, 1412, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe3Child5 : auxiliarySafe 3 6 ![32, 264, 706, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe3Child5Child5
      intro k hk
      fin_cases k <;> simp_all

theorem eightUpstreamSafe3 : auxiliarySafe 3 7 ![32, 264, 353, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe3Child5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child0Child0 : auxiliarySafe 3 5 ![128, 168, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child0Child1 : auxiliarySafe 3 5 ![128, 232, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child0Child2 : auxiliarySafe 3 5 ![128, 232, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child0Child3 : auxiliarySafe 3 5 ![64, 464, 253, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child0Child4 : auxiliarySafe 3 5 ![64, 464, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child0Child5 : auxiliarySafe 3 5 ![64, 232, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe4Child0 : auxiliarySafe 3 6 ![64, 232, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child0Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child1Child0 : auxiliarySafe 3 5 ![128, 200, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child1Child1 : auxiliarySafe 3 5 ![128, 264, 389, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child1Child2 : auxiliarySafe 3 5 ![128, 264, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child1Child3 : auxiliarySafe 3 5 ![64, 528, 189, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child1Child4 : auxiliarySafe 3 5 ![64, 528, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child1Child5 : auxiliarySafe 3 5 ![64, 264, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe4Child1 : auxiliarySafe 3 6 ![64, 264, 453, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child1Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child2Child0 : auxiliarySafe 3 5 ![128, 200, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child2Child1 : auxiliarySafe 3 5 ![128, 264, 421, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child2Child2 : auxiliarySafe 3 5 ![128, 264, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child2Child3 : auxiliarySafe 3 5 ![64, 528, 221, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child2Child4 : auxiliarySafe 3 5 ![64, 528, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child2Child5 : auxiliarySafe 3 5 ![64, 264, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe4Child2 : auxiliarySafe 3 6 ![64, 264, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child2Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child3Child0 : auxiliarySafe 3 5 ![64, 496, 221, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child3Child1 : auxiliarySafe 3 5 ![64, 528, 189, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child3Child2 : auxiliarySafe 3 5 ![64, 528, 221, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child3Child3 : auxiliarySafe 3 5 ![32, 1056, 221, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child3Child4 : auxiliarySafe 3 5 ![32, 307, 442, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child3Child5 : auxiliarySafe 3 5 ![32, 528, 442, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe4Child3 : auxiliarySafe 3 6 ![32, 528, 221, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child3Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child4Child0 : auxiliarySafe 3 5 ![64, 496, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child4Child1 : auxiliarySafe 3 5 ![64, 528, 453, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child4Child2 : auxiliarySafe 3 5 ![64, 528, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child4Child3 : auxiliarySafe 3 5 ![32, 1056, 485, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child4Child4 : auxiliarySafe 3 5 ![32, 43, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child4Child5 : auxiliarySafe 3 5 ![32, 528, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe4Child4 : auxiliarySafe 3 6 ![32, 528, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child4Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child5Child0 : auxiliarySafe 3 5 ![64, 232, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child5Child1 : auxiliarySafe 3 5 ![64, 264, 938, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child5Child2 : auxiliarySafe 3 5 ![64, 264, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child5Child3 : auxiliarySafe 3 5 ![32, 528, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child5Child4 : auxiliarySafe 3 5 ![32, 528, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe4Child5Child5 : auxiliarySafe 3 5 ![32, 264, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe4Child5 : auxiliarySafe 3 6 ![32, 264, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe4Child5Child5
      intro k hk
      fin_cases k <;> simp_all

theorem eightUpstreamSafe4 : auxiliarySafe 3 7 ![32, 264, 485, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe4Child5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child0Child0 : auxiliarySafe 3 5 ![128, 36, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child0Child1 : auxiliarySafe 3 5 ![128, 100, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child0Child2 : auxiliarySafe 3 5 ![128, 100, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child0Child3 : auxiliarySafe 3 5 ![64, 200, 870, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child0Child4 : auxiliarySafe 3 5 ![64, 200, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child0Child5 : auxiliarySafe 3 5 ![64, 100, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe5Child0 : auxiliarySafe 3 6 ![64, 100, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child0Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child0Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child0Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child0Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child0Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child0Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child1Child0 : auxiliarySafe 3 5 ![128, 68, 938, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child1Child1 : auxiliarySafe 3 5 ![128, 132, 874, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child1Child2 : auxiliarySafe 3 5 ![128, 132, 938, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child1Child3 : auxiliarySafe 3 5 ![64, 264, 806, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child1Child4 : auxiliarySafe 3 5 ![64, 264, 938, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child1Child5 : auxiliarySafe 3 5 ![64, 132, 1876, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe5Child1 : auxiliarySafe 3 6 ![64, 132, 938, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child1Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child1Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child1Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child1Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child1Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child1Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child2Child0 : auxiliarySafe 3 5 ![128, 68, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child2Child1 : auxiliarySafe 3 5 ![128, 132, 906, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child2Child2 : auxiliarySafe 3 5 ![128, 132, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child2Child3 : auxiliarySafe 3 5 ![64, 264, 838, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child2Child4 : auxiliarySafe 3 5 ![64, 264, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child2Child5 : auxiliarySafe 3 5 ![64, 132, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe5Child2 : auxiliarySafe 3 6 ![64, 132, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child2Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child2Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child2Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child2Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child2Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child2Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child3Child0 : auxiliarySafe 3 5 ![64, 232, 838, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child3Child1 : auxiliarySafe 3 5 ![64, 264, 806, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child3Child2 : auxiliarySafe 3 5 ![64, 264, 838, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child3Child3 : auxiliarySafe 3 5 ![32, 528, 574, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child3Child4 : auxiliarySafe 3 5 ![32, 528, 838, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child3Child5 : auxiliarySafe 3 5 ![32, 264, 1676, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe5Child3 : auxiliarySafe 3 6 ![32, 264, 838, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child3Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child3Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child3Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child3Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child3Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child3Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child4Child0 : auxiliarySafe 3 5 ![64, 232, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child4Child1 : auxiliarySafe 3 5 ![64, 264, 938, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child4Child2 : auxiliarySafe 3 5 ![64, 264, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child4Child3 : auxiliarySafe 3 5 ![32, 528, 706, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child4Child4 : auxiliarySafe 3 5 ![32, 528, 970, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child4Child5 : auxiliarySafe 3 5 ![32, 264, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe5Child4 : auxiliarySafe 3 6 ![32, 264, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child4Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child4Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child4Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child4Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child4Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child4Child5
      intro k hk
      fin_cases k <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child5Child0 : auxiliarySafe 3 5 ![64, 100, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child5Child1 : auxiliarySafe 3 5 ![64, 132, 1908, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child5Child2 : auxiliarySafe 3 5 ![64, 132, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child5Child3 : auxiliarySafe 3 5 ![32, 264, 1808, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child5Child4 : auxiliarySafe 3 5 ![32, 264, 1940, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem eightUpstreamSafe5Child5Child5 : auxiliarySafe 3 5 ![32, 132, 3880, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide +kernel)

theorem eightUpstreamSafe5Child5 : auxiliarySafe 3 6 ![32, 132, 1940, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ eightUpstreamSafe5Child5Child5
      intro k hk
      fin_cases k <;> simp_all

theorem eightUpstreamSafe5 : auxiliarySafe 3 7 ![32, 132, 970, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe5Child0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe5Child1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe5Child2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe5Child3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe5Child4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 6 _ eightUpstreamSafe5Child5
      intro k hk
      fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem eightUpstreamSplitSafe : auxiliarySafe 3 8 (![32, 132, 485, 0] : State) := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ eightUpstreamSafe0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ eightUpstreamSafe1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ eightUpstreamSafe2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ eightUpstreamSafe3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ eightUpstreamSafe4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 7 _ eightUpstreamSafe5
      intro k hk
      fin_cases k <;> simp_all


theorem depthEightUpstreamTailSplit :
    ¬ canEmptyWithin 8 (![32, 132, 485, 165496] : State) := by
  have safe := eightUpstreamSplitSafe
  have transferred : auxiliarySafe 3 8 (![32, 132, 485, 165496] : State) := by
    apply auxiliarySafe_congr 3 8 _ safe
    intro k hk
    fin_cases k <;> simp_all
  apply auxiliarySafe_blocks 3 8 485 _ _ _ transferred
  · intro k hk
    fin_cases k <;> simp_all
  · decide

end OMA.S_oeis_a383586
