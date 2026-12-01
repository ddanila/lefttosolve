namespace OMA.S_oeis_a383586

theorem tupleObstruction (n a b c e : ℕ) (sum : a + b + c + e = n)
    (rejected : canEmptyFour 7 a b c e = false) : ¬ diameterAtMost n 7 := by
  intro upper
  have reached := upper ![a, b, c, e] (by simpa [total, Fin.sum_univ_four] using sum)
  have accepted := (canEmptyCheckFast_spec 7 _).mpr reached
  rw [← canEmptyFour_spec, rejected] at accepted
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1181 : ¬ diameterAtMost 1181 7 :=
  tupleObstruction 1181 164 167 228 622 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1182 : ¬ diameterAtMost 1182 7 :=
  tupleObstruction 1182 13 40 394 735 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1183 : ¬ diameterAtMost 1183 7 :=
  tupleObstruction 1183 169 197 219 598 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1184 : ¬ diameterAtMost 1184 7 :=
  tupleObstruction 1184 4 43 365 772 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1185 : ¬ diameterAtMost 1185 7 :=
  tupleObstruction 1185 237 256 334 358 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1186 : ¬ diameterAtMost 1186 7 :=
  tupleObstruction 1186 21 26 402 737 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1187 : ¬ diameterAtMost 1187 7 :=
  tupleObstruction 1187 68 226 391 502 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1188 : ¬ diameterAtMost 1188 7 :=
  tupleObstruction 1188 29 173 367 619 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586
