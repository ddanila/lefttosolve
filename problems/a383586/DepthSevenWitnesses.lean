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

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1189 : ¬ diameterAtMost 1189 7 :=
  tupleObstruction 1189 89 194 214 692 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1190 : ¬ diameterAtMost 1190 7 :=
  tupleObstruction 1190 119 127 375 569 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1191 : ¬ diameterAtMost 1191 7 :=
  tupleObstruction 1191 259 267 268 397 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1192 : ¬ diameterAtMost 1192 7 :=
  tupleObstruction 1192 1 143 397 651 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1193 : ¬ diameterAtMost 1193 7 :=
  tupleObstruction 1193 89 190 383 531 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1194 : ¬ diameterAtMost 1194 7 :=
  tupleObstruction 1194 49 191 199 755 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1195 : ¬ diameterAtMost 1195 7 :=
  tupleObstruction 1195 220 239 314 422 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1196 : ¬ diameterAtMost 1196 7 :=
  tupleObstruction 1196 31 193 285 687 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1197 : ¬ diameterAtMost 1197 7 :=
  tupleObstruction 1197 171 298 310 418 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1198 : ¬ diameterAtMost 1198 7 :=
  tupleObstruction 1198 85 174 266 673 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1199 : ¬ diameterAtMost 1199 7 :=
  tupleObstruction 1199 76 179 399 545 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1200 : ¬ diameterAtMost 1200 7 :=
  tupleObstruction 1200 19 83 305 793 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1201 : ¬ diameterAtMost 1201 7 :=
  tupleObstruction 1201 131 133 329 608 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1202 : ¬ diameterAtMost 1202 7 :=
  tupleObstruction 1202 19 31 400 752 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1203 : ¬ diameterAtMost 1203 7 :=
  tupleObstruction 1203 133 196 268 606 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1204 : ¬ diameterAtMost 1204 7 :=
  tupleObstruction 1204 2 101 322 779 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1205 : ¬ diameterAtMost 1205 7 :=
  tupleObstruction 1205 163 165 241 636 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1206 : ¬ diameterAtMost 1206 7 :=
  tupleObstruction 1206 73 107 181 845 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1207 : ¬ diameterAtMost 1207 7 :=
  tupleObstruction 1207 137 139 342 589 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1208 : ¬ diameterAtMost 1208 7 :=
  tupleObstruction 1208 89 106 223 790 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1209 : ¬ diameterAtMost 1209 7 :=
  tupleObstruction 1209 237 296 336 340 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1210 : ¬ diameterAtMost 1210 7 :=
  tupleObstruction 1210 20 195 348 647 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1211 : ¬ diameterAtMost 1211 7 :=
  tupleObstruction 1211 79 258 260 614 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1212 : ¬ diameterAtMost 1212 7 :=
  tupleObstruction 1212 101 109 321 681 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1213 : ¬ diameterAtMost 1213 7 :=
  tupleObstruction 1213 107 157 444 505 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1214 : ¬ diameterAtMost 1214 7 :=
  tupleObstruction 1214 19 163 373 659 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1215 : ¬ diameterAtMost 1215 7 :=
  tupleObstruction 1215 257 267 286 405 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1216 : ¬ diameterAtMost 1216 7 :=
  tupleObstruction 1216 37 211 215 753 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1217 : ¬ diameterAtMost 1217 7 :=
  tupleObstruction 1217 181 190 194 652 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1218 : ¬ diameterAtMost 1218 7 :=
  tupleObstruction 1218 31 153 253 781 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1219 : ¬ diameterAtMost 1219 7 :=
  tupleObstruction 1219 137 346 358 378 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1220 : ¬ diameterAtMost 1220 7 :=
  tupleObstruction 1220 41 129 233 817 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586
