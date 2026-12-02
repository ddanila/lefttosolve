namespace OMA.S_oeis_a383586

theorem depthEightTupleObstruction (n a b c e : ℕ) (sum : a + b + c + e = n)
    (rejected : canEmptyFour 8 a b c e = false) : ¬ diameterAtMost n 8 := by
  intro upper
  have reached := upper ![a, b, c, e] (by simpa [total, Fin.sum_univ_four] using sum)
  have accepted := (canEmptyCheckFast_spec 8 _).mpr reached
  rw [← canEmptyFour_spec, rejected] at accepted
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2877 : ¬ diameterAtMost 2877 8 :=
  depthEightTupleObstruction 2877 229 259 959 1430 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2878 : ¬ diameterAtMost 2878 8 :=
  depthEightTupleObstruction 2878 16 53 993 1816 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2879 : ¬ diameterAtMost 2879 8 :=
  depthEightTupleObstruction 2879 263 453 758 1405 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586
