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

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1221 : ¬ diameterAtMost 1221 7 :=
  tupleObstruction 1221 168 239 320 494 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1222 : ¬ diameterAtMost 1222 7 :=
  tupleObstruction 1222 44 209 218 751 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1223 : ¬ diameterAtMost 1223 7 :=
  tupleObstruction 1223 115 193 376 539 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1224 : ¬ diameterAtMost 1224 7 :=
  tupleObstruction 1224 31 173 237 783 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1225 : ¬ diameterAtMost 1225 7 :=
  tupleObstruction 1225 204 205 248 568 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1226 : ¬ diameterAtMost 1226 7 :=
  tupleObstruction 1226 82 203 318 623 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1227 : ¬ diameterAtMost 1227 7 :=
  tupleObstruction 1227 119 292 407 409 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1228 : ¬ diameterAtMost 1228 7 :=
  tupleObstruction 1228 41 173 245 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1229 : ¬ diameterAtMost 1229 7 :=
  tupleObstruction 1229 173 199 227 630 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1230 : ¬ diameterAtMost 1230 7 :=
  tupleObstruction 1230 97 205 217 711 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1231 : ¬ diameterAtMost 1231 7 :=
  tupleObstruction 1231 114 155 289 673 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1232 : ¬ diameterAtMost 1232 7 :=
  tupleObstruction 1232 5 87 409 731 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1233 : ¬ diameterAtMost 1233 7 :=
  tupleObstruction 1233 180 263 379 411 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1234 : ¬ diameterAtMost 1234 7 :=
  tupleObstruction 1234 13 29 407 785 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1235 : ¬ diameterAtMost 1235 7 :=
  tupleObstruction 1235 106 131 428 570 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1236 : ¬ diameterAtMost 1236 7 :=
  tupleObstruction 1236 11 139 313 773 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1237 : ¬ diameterAtMost 1237 7 :=
  tupleObstruction 1237 113 172 220 732 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1238 : ¬ diameterAtMost 1238 7 :=
  tupleObstruction 1238 12 19 419 788 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1239 : ¬ diameterAtMost 1239 7 :=
  tupleObstruction 1239 137 138 200 764 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1240 : ¬ diameterAtMost 1240 7 :=
  tupleObstruction 1240 23 31 381 805 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1241 : ¬ diameterAtMost 1241 7 :=
  tupleObstruction 1241 149 199 433 460 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1242 : ¬ diameterAtMost 1242 7 :=
  tupleObstruction 1242 122 207 331 582 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1243 : ¬ diameterAtMost 1243 7 :=
  tupleObstruction 1243 113 211 303 616 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1244 : ¬ diameterAtMost 1244 7 :=
  tupleObstruction 1244 31 46 394 773 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1245 : ¬ diameterAtMost 1245 7 :=
  tupleObstruction 1245 164 345 356 380 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1246 : ¬ diameterAtMost 1246 7 :=
  tupleObstruction 1246 49 82 420 695 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1247 : ¬ diameterAtMost 1247 7 :=
  tupleObstruction 1247 103 167 349 628 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1248 : ¬ diameterAtMost 1248 7 :=
  tupleObstruction 1248 57 227 299 665 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1249 : ¬ diameterAtMost 1249 7 :=
  tupleObstruction 1249 204 229 232 584 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1250 : ¬ diameterAtMost 1250 7 :=
  tupleObstruction 1250 47 229 310 664 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1251 : ¬ diameterAtMost 1251 7 :=
  tupleObstruction 1251 212 227 251 561 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1252 : ¬ diameterAtMost 1252 7 :=
  tupleObstruction 1252 41 107 193 911 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1253 : ¬ diameterAtMost 1253 7 :=
  tupleObstruction 1253 179 244 256 574 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1254 : ¬ diameterAtMost 1254 7 :=
  tupleObstruction 1254 132 209 210 703 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1255 : ¬ diameterAtMost 1255 7 :=
  tupleObstruction 1255 251 286 309 409 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1256 : ¬ diameterAtMost 1256 7 :=
  tupleObstruction 1256 13 205 317 721 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1257 : ¬ diameterAtMost 1257 7 :=
  tupleObstruction 1257 158 261 320 518 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1258 : ¬ diameterAtMost 1258 7 :=
  tupleObstruction 1258 141 179 191 747 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1259 : ¬ diameterAtMost 1259 7 :=
  tupleObstruction 1259 189 214 248 608 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1260 : ¬ diameterAtMost 1260 7 :=
  tupleObstruction 1260 138 141 218 763 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1261 : ¬ diameterAtMost 1261 7 :=
  tupleObstruction 1261 113 122 328 698 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1262 : ¬ diameterAtMost 1262 7 :=
  tupleObstruction 1262 67 153 299 743 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1263 : ¬ diameterAtMost 1263 7 :=
  tupleObstruction 1263 202 223 417 421 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1264 : ¬ diameterAtMost 1264 7 :=
  tupleObstruction 1264 103 117 251 793 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1265 : ¬ diameterAtMost 1265 7 :=
  tupleObstruction 1265 155 173 383 554 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1266 : ¬ diameterAtMost 1266 7 :=
  tupleObstruction 1266 211 241 329 485 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1267 : ¬ diameterAtMost 1267 7 :=
  tupleObstruction 1267 181 292 295 499 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1268 : ¬ diameterAtMost 1268 7 :=
  tupleObstruction 1268 26 98 417 727 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1269 : ¬ diameterAtMost 1269 7 :=
  tupleObstruction 1269 214 310 322 423 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1270 : ¬ diameterAtMost 1270 7 :=
  tupleObstruction 1270 100 127 375 668 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1271 : ¬ diameterAtMost 1271 7 :=
  tupleObstruction 1271 132 179 184 776 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1272 : ¬ diameterAtMost 1272 7 :=
  tupleObstruction 1272 67 127 145 933 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1273 : ¬ diameterAtMost 1273 7 :=
  tupleObstruction 1273 202 263 382 426 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1274 : ¬ diameterAtMost 1274 7 :=
  tupleObstruction 1274 91 237 392 554 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1275 : ¬ diameterAtMost 1275 7 :=
  tupleObstruction 1275 207 218 325 525 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1276 : ¬ diameterAtMost 1276 7 :=
  tupleObstruction 1276 94 118 359 705 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1277 : ¬ diameterAtMost 1277 7 :=
  tupleObstruction 1277 137 287 359 494 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1278 : ¬ diameterAtMost 1278 7 :=
  tupleObstruction 1278 71 221 369 617 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1279 : ¬ diameterAtMost 1279 7 :=
  tupleObstruction 1279 202 306 376 395 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1280 : ¬ diameterAtMost 1280 7 :=
  tupleObstruction 1280 41 89 297 853 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1281 : ¬ diameterAtMost 1281 7 :=
  tupleObstruction 1281 191 205 206 679 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1282 : ¬ diameterAtMost 1282 7 :=
  tupleObstruction 1282 17 134 450 681 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1283 : ¬ diameterAtMost 1283 7 :=
  tupleObstruction 1283 199 218 426 440 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1284 : ¬ diameterAtMost 1284 7 :=
  tupleObstruction 1284 187 214 217 666 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1285 : ¬ diameterAtMost 1285 7 :=
  tupleObstruction 1285 257 337 340 351 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1286 : ¬ diameterAtMost 1286 7 :=
  tupleObstruction 1286 37 113 449 687 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1287 : ¬ diameterAtMost 1287 7 :=
  tupleObstruction 1287 176 181 219 711 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1288 : ¬ diameterAtMost 1288 7 :=
  tupleObstruction 1288 19 169 423 677 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1289 : ¬ diameterAtMost 1289 7 :=
  tupleObstruction 1289 179 323 353 434 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1290 : ¬ diameterAtMost 1290 7 :=
  tupleObstruction 1290 215 241 251 583 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1291 : ¬ diameterAtMost 1291 7 :=
  tupleObstruction 1291 106 138 337 710 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1292 : ¬ diameterAtMost 1292 7 :=
  tupleObstruction 1292 103 131 349 709 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1294 : ¬ diameterAtMost 1294 7 :=
  tupleObstruction 1294 79 163 493 559 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1295 : ¬ diameterAtMost 1295 7 :=
  tupleObstruction 1295 185 212 398 500 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1296 : ¬ diameterAtMost 1296 7 :=
  tupleObstruction 1296 87 179 501 529 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1297 : ¬ diameterAtMost 1297 7 :=
  tupleObstruction 1297 127 136 383 651 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1298 : ¬ diameterAtMost 1298 7 :=
  tupleObstruction 1298 37 158 419 684 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1299 : ¬ diameterAtMost 1299 7 :=
  tupleObstruction 1299 271 317 324 387 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1300 : ¬ diameterAtMost 1300 7 :=
  tupleObstruction 1300 65 199 267 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1301 : ¬ diameterAtMost 1301 7 :=
  tupleObstruction 1301 212 240 241 608 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1302 : ¬ diameterAtMost 1302 7 :=
  tupleObstruction 1302 56 329 410 507 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1303 : ¬ diameterAtMost 1303 7 :=
  tupleObstruction 1303 124 211 379 589 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1304 : ¬ diameterAtMost 1304 7 :=
  tupleObstruction 1304 57 119 242 886 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1305 : ¬ diameterAtMost 1305 7 :=
  tupleObstruction 1305 219 223 359 504 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1306 : ¬ diameterAtMost 1306 7 :=
  tupleObstruction 1306 94 106 221 885 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1307 : ¬ diameterAtMost 1307 7 :=
  tupleObstruction 1307 108 175 284 740 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1308 : ¬ diameterAtMost 1308 7 :=
  tupleObstruction 1308 148 347 377 436 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1309 : ¬ diameterAtMost 1309 7 :=
  tupleObstruction 1309 187 275 321 526 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1310 : ¬ diameterAtMost 1310 7 :=
  tupleObstruction 1310 131 158 317 704 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1311 : ¬ diameterAtMost 1311 7 :=
  tupleObstruction 1311 204 285 361 461 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1312 : ¬ diameterAtMost 1312 7 :=
  tupleObstruction 1312 43 46 274 949 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1313 : ¬ diameterAtMost 1313 7 :=
  tupleObstruction 1313 224 255 391 443 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1314 : ¬ diameterAtMost 1314 7 :=
  tupleObstruction 1314 213 219 325 557 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1315 : ¬ diameterAtMost 1315 7 :=
  tupleObstruction 1315 263 295 374 383 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1316 : ¬ diameterAtMost 1316 7 :=
  tupleObstruction 1316 89 124 246 857 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1317 : ¬ diameterAtMost 1317 7 :=
  tupleObstruction 1317 283 297 298 439 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1318 : ¬ diameterAtMost 1318 7 :=
  tupleObstruction 1318 82 156 247 833 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1319 : ¬ diameterAtMost 1319 7 :=
  tupleObstruction 1319 188 194 223 714 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1320 : ¬ diameterAtMost 1320 7 :=
  tupleObstruction 1320 97 99 345 779 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1321 : ¬ diameterAtMost 1321 7 :=
  tupleObstruction 1321 151 170 256 744 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1322 : ¬ diameterAtMost 1322 7 :=
  tupleObstruction 1322 64 81 368 809 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1323 : ¬ diameterAtMost 1323 7 :=
  tupleObstruction 1323 260 308 314 441 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1324 : ¬ diameterAtMost 1324 7 :=
  tupleObstruction 1324 41 59 427 797 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1326 : ¬ diameterAtMost 1326 7 :=
  tupleObstruction 1326 95 172 188 871 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1327 : ¬ diameterAtMost 1327 7 :=
  tupleObstruction 1327 253 346 362 366 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1328 : ¬ diameterAtMost 1328 7 :=
  tupleObstruction 1328 91 103 209 925 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1329 : ¬ diameterAtMost 1329 7 :=
  tupleObstruction 1329 286 291 309 443 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1330 : ¬ diameterAtMost 1330 7 :=
  tupleObstruction 1330 112 133 387 698 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1331 : ¬ diameterAtMost 1331 7 :=
  tupleObstruction 1331 229 355 367 380 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1332 : ¬ diameterAtMost 1332 7 :=
  tupleObstruction 1332 111 149 271 801 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1333 : ¬ diameterAtMost 1333 7 :=
  tupleObstruction 1333 202 212 241 678 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1334 : ¬ diameterAtMost 1334 7 :=
  tupleObstruction 1334 83 167 227 857 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1335 : ¬ diameterAtMost 1335 7 :=
  tupleObstruction 1335 251 281 333 470 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1336 : ¬ diameterAtMost 1336 7 :=
  tupleObstruction 1336 97 101 203 935 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1337 : ¬ diameterAtMost 1337 7 :=
  tupleObstruction 1337 211 277 282 567 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1338 : ¬ diameterAtMost 1338 7 :=
  tupleObstruction 1338 223 241 285 589 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1339 : ¬ diameterAtMost 1339 7 :=
  tupleObstruction 1339 194 196 351 598 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1340 : ¬ diameterAtMost 1340 7 :=
  tupleObstruction 1340 97 185 287 771 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1342 : ¬ diameterAtMost 1342 7 :=
  tupleObstruction 1342 61 209 371 701 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1343 : ¬ diameterAtMost 1343 7 :=
  tupleObstruction 1343 212 231 283 617 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1344 : ¬ diameterAtMost 1344 7 :=
  tupleObstruction 1344 103 157 213 871 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1345 : ¬ diameterAtMost 1345 7 :=
  tupleObstruction 1345 223 230 261 631 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1346 : ¬ diameterAtMost 1346 7 :=
  tupleObstruction 1346 76 254 285 731 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1347 : ¬ diameterAtMost 1347 7 :=
  tupleObstruction 1347 268 303 327 449 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1348 : ¬ diameterAtMost 1348 7 :=
  tupleObstruction 1348 109 129 391 719 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1349 : ¬ diameterAtMost 1349 7 :=
  tupleObstruction 1349 174 311 428 436 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1350 : ¬ diameterAtMost 1350 7 :=
  tupleObstruction 1350 173 270 344 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1351 : ¬ diameterAtMost 1351 7 :=
  tupleObstruction 1351 236 274 356 485 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1352 : ¬ diameterAtMost 1352 7 :=
  tupleObstruction 1352 121 153 431 647 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1353 : ¬ diameterAtMost 1353 7 :=
  tupleObstruction 1353 252 303 347 451 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1354 : ¬ diameterAtMost 1354 7 :=
  tupleObstruction 1354 95 101 349 809 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1355 : ¬ diameterAtMost 1355 7 :=
  tupleObstruction 1355 271 283 316 485 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1356 : ¬ diameterAtMost 1356 7 :=
  tupleObstruction 1356 113 125 407 711 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1357 : ¬ diameterAtMost 1357 7 :=
  tupleObstruction 1357 163 224 411 559 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1358 : ¬ diameterAtMost 1358 7 :=
  tupleObstruction 1358 97 218 345 698 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1359 : ¬ diameterAtMost 1359 7 :=
  tupleObstruction 1359 224 306 371 458 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1360 : ¬ diameterAtMost 1360 7 :=
  tupleObstruction 1360 136 162 229 833 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1361 : ¬ diameterAtMost 1361 7 :=
  tupleObstruction 1361 211 239 249 662 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1362 : ¬ diameterAtMost 1362 7 :=
  tupleObstruction 1362 227 253 269 613 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1363 : ¬ diameterAtMost 1363 7 :=
  tupleObstruction 1363 169 176 234 784 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1364 : ¬ diameterAtMost 1364 7 :=
  tupleObstruction 1364 223 233 249 659 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1365 : ¬ diameterAtMost 1365 7 :=
  tupleObstruction 1365 292 308 310 455 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1366 : ¬ diameterAtMost 1366 7 :=
  tupleObstruction 1366 103 127 454 682 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1367 : ¬ diameterAtMost 1367 7 :=
  tupleObstruction 1367 214 227 456 470 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1368 : ¬ diameterAtMost 1368 7 :=
  tupleObstruction 1368 93 227 239 809 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1369 : ¬ diameterAtMost 1369 7 :=
  tupleObstruction 1369 211 346 359 453 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1370 : ¬ diameterAtMost 1370 7 :=
  tupleObstruction 1370 137 167 425 641 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1371 : ¬ diameterAtMost 1371 7 :=
  tupleObstruction 1371 232 264 418 457 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1372 : ¬ diameterAtMost 1372 7 :=
  tupleObstruction 1372 111 131 297 833 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1373 : ¬ diameterAtMost 1373 7 :=
  tupleObstruction 1373 227 238 283 625 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1374 : ¬ diameterAtMost 1374 7 :=
  tupleObstruction 1374 229 367 377 401 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1375 : ¬ diameterAtMost 1375 7 :=
  tupleObstruction 1375 219 275 381 500 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1376 : ¬ diameterAtMost 1376 7 :=
  tupleObstruction 1376 109 131 463 673 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1377 : ¬ diameterAtMost 1377 7 :=
  tupleObstruction 1377 279 292 347 459 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1378 : ¬ diameterAtMost 1378 7 :=
  tupleObstruction 1378 101 107 431 739 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1379 : ¬ diameterAtMost 1379 7 :=
  tupleObstruction 1379 226 259 328 566 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1380 : ¬ diameterAtMost 1380 7 :=
  tupleObstruction 1380 230 361 367 422 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1381 : ¬ diameterAtMost 1381 7 :=
  tupleObstruction 1381 228 233 241 679 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1382 : ¬ diameterAtMost 1382 7 :=
  tupleObstruction 1382 68 127 228 959 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1383 : ¬ diameterAtMost 1383 7 :=
  tupleObstruction 1383 283 307 332 461 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1384 : ¬ diameterAtMost 1384 7 :=
  tupleObstruction 1384 86 101 211 986 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1385 : ¬ diameterAtMost 1385 7 :=
  tupleObstruction 1385 277 361 368 379 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1386 : ¬ diameterAtMost 1386 7 :=
  tupleObstruction 1386 230 232 295 629 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1387 : ¬ diameterAtMost 1387 7 :=
  tupleObstruction 1387 173 183 194 837 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1388 : ¬ diameterAtMost 1388 7 :=
  tupleObstruction 1388 68 69 232 1019 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1389 : ¬ diameterAtMost 1389 7 :=
  tupleObstruction 1389 324 347 357 361 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1390 : ¬ diameterAtMost 1390 7 :=
  tupleObstruction 1390 99 101 221 969 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1391 : ¬ diameterAtMost 1391 7 :=
  tupleObstruction 1391 171 191 397 632 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1392 : ¬ diameterAtMost 1392 7 :=
  tupleObstruction 1392 115 121 396 760 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1393 : ¬ diameterAtMost 1393 7 :=
  tupleObstruction 1393 209 307 314 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1394 : ¬ diameterAtMost 1394 7 :=
  tupleObstruction 1394 116 117 398 763 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1395 : ¬ diameterAtMost 1395 7 :=
  tupleObstruction 1395 311 332 351 401 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1396 : ¬ diameterAtMost 1396 7 :=
  tupleObstruction 1396 103 183 376 734 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1397 : ¬ diameterAtMost 1397 7 :=
  tupleObstruction 1397 191 197 267 742 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1398 : ¬ diameterAtMost 1398 7 :=
  tupleObstruction 1398 233 274 424 467 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1399 : ¬ diameterAtMost 1399 7 :=
  tupleObstruction 1399 233 234 274 658 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1400 : ¬ diameterAtMost 1400 7 :=
  tupleObstruction 1400 127 280 284 709 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1401 : ¬ diameterAtMost 1401 7 :=
  tupleObstruction 1401 268 351 387 395 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1402 : ¬ diameterAtMost 1402 7 :=
  tupleObstruction 1402 145 151 220 886 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1403 : ¬ diameterAtMost 1403 7 :=
  tupleObstruction 1403 223 236 466 478 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1404 : ¬ diameterAtMost 1404 7 :=
  tupleObstruction 1404 234 242 283 645 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1405 : ¬ diameterAtMost 1405 7 :=
  tupleObstruction 1405 281 331 338 455 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1406 : ¬ diameterAtMost 1406 7 :=
  tupleObstruction 1406 89 131 249 937 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1407 : ¬ diameterAtMost 1407 7 :=
  tupleObstruction 1407 299 307 324 477 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1408 : ¬ diameterAtMost 1408 7 :=
  tupleObstruction 1408 111 149 309 839 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1410 : ¬ diameterAtMost 1410 7 :=
  tupleObstruction 1410 235 261 281 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1411 : ¬ diameterAtMost 1411 7 :=
  tupleObstruction 1411 234 241 274 662 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1412 : ¬ diameterAtMost 1412 7 :=
  tupleObstruction 1412 131 137 323 821 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1413 : ¬ diameterAtMost 1413 7 :=
  tupleObstruction 1413 298 309 335 471 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1414 : ¬ diameterAtMost 1414 7 :=
  tupleObstruction 1414 106 237 302 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1415 : ¬ diameterAtMost 1415 7 :=
  tupleObstruction 1415 283 363 380 389 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1416 : ¬ diameterAtMost 1416 7 :=
  tupleObstruction 1416 183 289 327 617 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1417 : ¬ diameterAtMost 1417 7 :=
  tupleObstruction 1417 235 243 284 655 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1418 : ¬ diameterAtMost 1418 7 :=
  tupleObstruction 1418 107 283 297 731 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1419 : ¬ diameterAtMost 1419 7 :=
  tupleObstruction 1419 256 264 341 558 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1420 : ¬ diameterAtMost 1420 7 :=
  tupleObstruction 1420 142 275 298 705 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1422 : ¬ diameterAtMost 1422 7 :=
  tupleObstruction 1422 237 271 448 466 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1423 : ¬ diameterAtMost 1423 7 :=
  tupleObstruction 1423 227 241 288 667 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1424 : ¬ diameterAtMost 1424 7 :=
  tupleObstruction 1424 107 177 409 731 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1425 : ¬ diameterAtMost 1425 7 :=
  tupleObstruction 1425 285 358 364 418 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1426 : ¬ diameterAtMost 1426 7 :=
  tupleObstruction 1426 101 157 373 795 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1427 : ¬ diameterAtMost 1427 7 :=
  tupleObstruction 1427 235 244 251 697 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1428 : ¬ diameterAtMost 1428 7 :=
  tupleObstruction 1428 183 293 307 645 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1430 : ¬ diameterAtMost 1430 7 :=
  tupleObstruction 1430 110 253 388 679 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1431 : ¬ diameterAtMost 1431 7 :=
  tupleObstruction 1431 301 325 328 477 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1432 : ¬ diameterAtMost 1432 7 :=
  tupleObstruction 1432 127 173 353 779 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1433 : ¬ diameterAtMost 1433 7 :=
  tupleObstruction 1433 236 240 253 704 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1434 : ¬ diameterAtMost 1434 7 :=
  tupleObstruction 1434 239 321 405 469 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1435 : ¬ diameterAtMost 1435 7 :=
  tupleObstruction 1435 287 290 346 512 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1436 : ¬ diameterAtMost 1436 7 :=
  tupleObstruction 1436 113 215 227 881 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1437 : ¬ diameterAtMost 1437 7 :=
  tupleObstruction 1437 296 337 354 450 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1438 : ¬ diameterAtMost 1438 7 :=
  tupleObstruction 1438 137 191 205 905 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1439 : ¬ diameterAtMost 1439 7 :=
  tupleObstruction 1439 237 292 293 617 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1440 : ¬ diameterAtMost 1440 7 :=
  tupleObstruction 1440 144 207 373 716 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1441 : ¬ diameterAtMost 1441 7 :=
  tupleObstruction 1441 229 239 246 727 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1442 : ¬ diameterAtMost 1442 7 :=
  tupleObstruction 1442 112 133 382 815 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1443 : ¬ diameterAtMost 1443 7 :=
  tupleObstruction 1443 297 303 362 481 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1444 : ¬ diameterAtMost 1444 7 :=
  tupleObstruction 1444 164 175 347 758 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1445 : ¬ diameterAtMost 1445 7 :=
  tupleObstruction 1445 289 335 357 464 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1446 : ¬ diameterAtMost 1446 7 :=
  tupleObstruction 1446 293 333 338 482 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1447 : ¬ diameterAtMost 1447 7 :=
  tupleObstruction 1447 228 317 430 472 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1448 : ¬ diameterAtMost 1448 7 :=
  tupleObstruction 1448 107 153 263 925 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1449 : ¬ diameterAtMost 1449 7 :=
  tupleObstruction 1449 321 367 379 382 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1450 : ¬ diameterAtMost 1450 7 :=
  tupleObstruction 1450 195 296 318 641 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1451 : ¬ diameterAtMost 1451 7 :=
  tupleObstruction 1451 236 271 431 513 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1452 : ¬ diameterAtMost 1452 7 :=
  tupleObstruction 1452 167 226 242 817 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1454 : ¬ diameterAtMost 1454 7 :=
  tupleObstruction 1454 103 109 347 895 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1456 : ¬ diameterAtMost 1456 7 :=
  tupleObstruction 1456 113 163 243 937 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1458 : ¬ diameterAtMost 1458 7 :=
  tupleObstruction 1458 243 253 337 625 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1459 : ¬ diameterAtMost 1459 7 :=
  tupleObstruction 1459 256 279 304 620 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1460 : ¬ diameterAtMost 1460 7 :=
  tupleObstruction 1460 146 221 228 865 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1461 : ¬ diameterAtMost 1461 7 :=
  tupleObstruction 1461 336 353 373 399 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1462 : ¬ diameterAtMost 1462 7 :=
  tupleObstruction 1462 146 148 261 907 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1464 : ¬ diameterAtMost 1464 7 :=
  tupleObstruction 1464 243 245 319 657 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1465 : ¬ diameterAtMost 1465 7 :=
  tupleObstruction 1465 332 338 383 412 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1466 : ¬ diameterAtMost 1466 7 :=
  tupleObstruction 1466 167 177 218 904 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1467 : ¬ diameterAtMost 1467 7 :=
  tupleObstruction 1467 309 332 337 489 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1468 : ¬ diameterAtMost 1468 7 :=
  tupleObstruction 1468 107 199 559 603 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1469 : ¬ diameterAtMost 1469 7 :=
  tupleObstruction 1469 239 274 465 491 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1470 : ¬ diameterAtMost 1470 7 :=
  tupleObstruction 1470 245 313 355 557 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1471 : ¬ diameterAtMost 1471 7 :=
  tupleObstruction 1471 269 392 397 413 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1472 : ¬ diameterAtMost 1472 7 :=
  tupleObstruction 1472 131 185 249 907 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1474 : ¬ diameterAtMost 1474 7 :=
  tupleObstruction 1474 143 231 545 555 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1475 : ¬ diameterAtMost 1475 7 :=
  tupleObstruction 1475 335 377 381 382 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1476 : ¬ diameterAtMost 1476 7 :=
  tupleObstruction 1476 141 239 351 745 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1477 : ¬ diameterAtMost 1477 7 :=
  tupleObstruction 1477 242 263 371 601 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1478 : ¬ diameterAtMost 1478 7 :=
  tupleObstruction 1478 127 235 283 833 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1479 : ¬ diameterAtMost 1479 7 :=
  tupleObstruction 1479 345 369 376 389 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1480 : ¬ diameterAtMost 1480 7 :=
  tupleObstruction 1480 148 164 195 973 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1481 : ¬ diameterAtMost 1481 7 :=
  tupleObstruction 1481 244 261 292 684 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1482 : ¬ diameterAtMost 1482 7 :=
  tupleObstruction 1482 247 257 413 565 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1484 : ¬ diameterAtMost 1484 7 :=
  tupleObstruction 1484 133 154 463 734 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1486 : ¬ diameterAtMost 1486 7 :=
  tupleObstruction 1486 151 157 485 693 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1487 : ¬ diameterAtMost 1487 7 :=
  tupleObstruction 1487 269 389 404 425 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1488 : ¬ diameterAtMost 1488 7 :=
  tupleObstruction 1488 137 189 325 837 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1490 : ¬ diameterAtMost 1490 7 :=
  tupleObstruction 1490 167 181 381 761 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1492 : ¬ diameterAtMost 1492 7 :=
  tupleObstruction 1492 127 131 415 819 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1493 : ¬ diameterAtMost 1493 7 :=
  tupleObstruction 1493 256 331 359 547 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1494 : ¬ diameterAtMost 1494 7 :=
  tupleObstruction 1494 249 271 313 661 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1495 : ¬ diameterAtMost 1495 7 :=
  tupleObstruction 1495 299 323 343 530 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1496 : ¬ diameterAtMost 1496 7 :=
  tupleObstruction 1496 121 233 527 615 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1497 : ¬ diameterAtMost 1497 7 :=
  tupleObstruction 1497 313 321 364 499 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1498 : ¬ diameterAtMost 1498 7 :=
  tupleObstruction 1498 137 190 357 814 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1500 : ¬ diameterAtMost 1500 7 :=
  tupleObstruction 1500 250 266 331 653 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1502 : ¬ diameterAtMost 1502 7 :=
  tupleObstruction 1502 151 153 428 770 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1503 : ¬ diameterAtMost 1503 7 :=
  tupleObstruction 1503 322 339 341 501 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1504 : ¬ diameterAtMost 1504 7 :=
  tupleObstruction 1504 121 145 199 1039 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1505 : ¬ diameterAtMost 1505 7 :=
  tupleObstruction 1505 339 350 404 412 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1506 : ¬ diameterAtMost 1506 7 :=
  tupleObstruction 1506 251 277 305 673 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1508 : ¬ diameterAtMost 1508 7 :=
  tupleObstruction 1508 131 151 327 899 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1509 : ¬ diameterAtMost 1509 7 :=
  tupleObstruction 1509 307 326 373 503 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1510 : ¬ diameterAtMost 1510 7 :=
  tupleObstruction 1510 173 302 332 703 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1511 : ¬ diameterAtMost 1511 7 :=
  tupleObstruction 1511 349 381 388 393 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1512 : ¬ diameterAtMost 1512 7 :=
  tupleObstruction 1512 163 237 421 691 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1514 : ¬ diameterAtMost 1514 7 :=
  tupleObstruction 1514 125 139 269 981 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1515 : ¬ diameterAtMost 1515 7 :=
  tupleObstruction 1515 324 339 347 505 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1516 : ¬ diameterAtMost 1516 7 :=
  tupleObstruction 1516 139 215 395 767 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1518 : ¬ diameterAtMost 1518 7 :=
  tupleObstruction 1518 253 358 376 531 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1519 : ¬ diameterAtMost 1519 7 :=
  tupleObstruction 1519 355 382 389 393 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1520 : ¬ diameterAtMost 1520 7 :=
  tupleObstruction 1520 193 415 449 463 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1521 : ¬ diameterAtMost 1521 7 :=
  tupleObstruction 1521 304 355 367 495 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1522 : ¬ diameterAtMost 1522 7 :=
  tupleObstruction 1522 127 211 357 827 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1524 : ¬ diameterAtMost 1524 7 :=
  tupleObstruction 1524 221 254 278 771 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1525 : ¬ diameterAtMost 1525 7 :=
  tupleObstruction 1525 305 398 404 418 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1526 : ¬ diameterAtMost 1526 7 :=
  tupleObstruction 1526 281 301 307 637 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1528 : ¬ diameterAtMost 1528 7 :=
  tupleObstruction 1528 229 231 499 569 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1529 : ¬ diameterAtMost 1529 7 :=
  tupleObstruction 1529 284 305 313 627 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1530 : ¬ diameterAtMost 1530 7 :=
  tupleObstruction 1530 255 374 386 515 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1532 : ¬ diameterAtMost 1532 7 :=
  tupleObstruction 1532 141 187 191 1013 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1533 : ¬ diameterAtMost 1533 7 :=
  tupleObstruction 1533 341 347 385 460 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1534 : ¬ diameterAtMost 1534 7 :=
  tupleObstruction 1534 247 299 483 505 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1536 : ¬ diameterAtMost 1536 7 :=
  tupleObstruction 1536 239 251 389 657 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1538 : ¬ diameterAtMost 1538 7 :=
  tupleObstruction 1538 134 145 166 1093 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1540 : ¬ diameterAtMost 1540 7 :=
  tupleObstruction 1540 151 255 413 721 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1541 : ¬ diameterAtMost 1541 7 :=
  tupleObstruction 1541 264 371 389 517 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1542 : ¬ diameterAtMost 1542 7 :=
  tupleObstruction 1542 257 411 421 453 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1544 : ¬ diameterAtMost 1544 7 :=
  tupleObstruction 1544 149 167 387 841 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1546 : ¬ diameterAtMost 1546 7 :=
  tupleObstruction 1546 151 177 205 1013 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1548 : ¬ diameterAtMost 1548 7 :=
  tupleObstruction 1548 258 309 358 623 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1550 : ¬ diameterAtMost 1550 7 :=
  tupleObstruction 1550 167 197 485 701 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1551 : ¬ diameterAtMost 1551 7 :=
  tupleObstruction 1551 342 365 416 428 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1552 : ¬ diameterAtMost 1552 7 :=
  tupleObstruction 1552 161 183 353 855 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1554 : ¬ diameterAtMost 1554 7 :=
  tupleObstruction 1554 259 401 409 485 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1556 : ¬ diameterAtMost 1556 7 :=
  tupleObstruction 1556 139 200 381 836 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1557 : ¬ diameterAtMost 1557 7 :=
  tupleObstruction 1557 351 387 409 410 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1558 : ¬ diameterAtMost 1558 7 :=
  tupleObstruction 1558 209 226 230 893 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1560 : ¬ diameterAtMost 1560 7 :=
  tupleObstruction 1560 239 257 265 799 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1561 : ¬ diameterAtMost 1561 7 :=
  tupleObstruction 1561 347 359 398 457 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1562 : ¬ diameterAtMost 1562 7 :=
  tupleObstruction 1562 155 167 557 683 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1564 : ¬ diameterAtMost 1564 7 :=
  tupleObstruction 1564 182 191 581 610 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1565 : ¬ diameterAtMost 1565 7 :=
  tupleObstruction 1565 360 389 394 422 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1566 : ¬ diameterAtMost 1566 7 :=
  tupleObstruction 1566 261 409 415 481 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1568 : ¬ diameterAtMost 1568 7 :=
  tupleObstruction 1568 151 185 369 863 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1571 : ¬ diameterAtMost 1571 7 :=
  tupleObstruction 1571 272 400 446 453 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1572 : ¬ diameterAtMost 1572 7 :=
  tupleObstruction 1572 241 283 397 651 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1573 : ¬ diameterAtMost 1573 7 :=
  tupleObstruction 1573 265 361 376 571 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1574 : ¬ diameterAtMost 1574 7 :=
  tupleObstruction 1574 183 193 389 809 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1576 : ¬ diameterAtMost 1576 7 :=
  tupleObstruction 1576 131 133 541 771 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1578 : ¬ diameterAtMost 1578 7 :=
  tupleObstruction 1578 263 404 448 463 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1579 : ¬ diameterAtMost 1579 7 :=
  tupleObstruction 1579 366 398 405 410 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1580 : ¬ diameterAtMost 1580 7 :=
  tupleObstruction 1580 184 193 203 1000 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1581 : ¬ diameterAtMost 1581 7 :=
  tupleObstruction 1581 367 395 404 415 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1582 : ¬ diameterAtMost 1582 7 :=
  tupleObstruction 1582 191 226 232 933 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1583 : ¬ diameterAtMost 1583 7 :=
  tupleObstruction 1583 272 313 325 673 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1584 : ¬ diameterAtMost 1584 7 :=
  tupleObstruction 1584 259 269 305 751 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1585 : ¬ diameterAtMost 1585 7 :=
  tupleObstruction 1585 317 397 404 467 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1586 : ¬ diameterAtMost 1586 7 :=
  tupleObstruction 1586 195 286 478 627 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1588 : ¬ diameterAtMost 1588 7 :=
  tupleObstruction 1588 263 431 445 449 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1590 : ¬ diameterAtMost 1590 7 :=
  tupleObstruction 1590 265 293 303 729 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1592 : ¬ diameterAtMost 1592 7 :=
  tupleObstruction 1592 169 189 293 941 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1593 : ¬ diameterAtMost 1593 7 :=
  tupleObstruction 1593 341 357 364 531 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1594 : ¬ diameterAtMost 1594 7 :=
  tupleObstruction 1594 253 323 329 689 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1595 : ¬ diameterAtMost 1595 7 :=
  tupleObstruction 1595 330 382 407 476 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1596 : ¬ diameterAtMost 1596 7 :=
  tupleObstruction 1596 266 298 311 721 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1597 : ¬ diameterAtMost 1597 7 :=
  tupleObstruction 1597 358 363 417 459 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1598 : ¬ diameterAtMost 1598 7 :=
  tupleObstruction 1598 251 264 278 805 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1599 : ¬ diameterAtMost 1599 7 :=
  tupleObstruction 1599 351 394 409 445 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1600 : ¬ diameterAtMost 1600 7 :=
  tupleObstruction 1600 212 225 232 931 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1602 : ¬ diameterAtMost 1602 7 :=
  tupleObstruction 1602 267 401 421 513 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1603 : ¬ diameterAtMost 1603 7 :=
  tupleObstruction 1603 352 382 401 468 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1604 : ¬ diameterAtMost 1604 7 :=
  tupleObstruction 1604 171 194 214 1025 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1606 : ¬ diameterAtMost 1606 7 :=
  tupleObstruction 1606 256 271 334 745 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1607 : ¬ diameterAtMost 1607 7 :=
  tupleObstruction 1607 353 411 415 428 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1608 : ¬ diameterAtMost 1608 7 :=
  tupleObstruction 1608 229 268 548 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1609 : ¬ diameterAtMost 1609 7 :=
  tupleObstruction 1609 271 429 454 455 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1610 : ¬ diameterAtMost 1610 7 :=
  tupleObstruction 1610 322 341 459 488 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1611 : ¬ diameterAtMost 1611 7 :=
  tupleObstruction 1611 357 409 421 424 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1612 : ¬ diameterAtMost 1612 7 :=
  tupleObstruction 1612 181 251 499 681 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1614 : ¬ diameterAtMost 1614 7 :=
  tupleObstruction 1614 334 371 373 536 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1615 : ¬ diameterAtMost 1615 7 :=
  tupleObstruction 1615 360 406 422 427 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1616 : ¬ diameterAtMost 1616 7 :=
  tupleObstruction 1616 247 371 489 509 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1618 : ¬ diameterAtMost 1618 7 :=
  tupleObstruction 1618 191 375 391 661 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1620 : ¬ diameterAtMost 1620 7 :=
  tupleObstruction 1620 269 307 324 720 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1622 : ¬ diameterAtMost 1622 7 :=
  tupleObstruction 1622 248 301 306 767 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1624 : ¬ diameterAtMost 1624 7 :=
  tupleObstruction 1624 217 254 354 799 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1625 : ¬ diameterAtMost 1625 7 :=
  tupleObstruction 1625 361 418 421 425 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1626 : ¬ diameterAtMost 1626 7 :=
  tupleObstruction 1626 331 363 390 542 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1627 : ¬ diameterAtMost 1627 7 :=
  tupleObstruction 1627 358 382 437 450 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1628 : ¬ diameterAtMost 1628 7 :=
  tupleObstruction 1628 157 188 633 650 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1630 : ¬ diameterAtMost 1630 7 :=
  tupleObstruction 1630 326 389 412 503 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1632 : ¬ diameterAtMost 1632 7 :=
  tupleObstruction 1632 272 350 459 551 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1633 : ¬ diameterAtMost 1633 7 :=
  tupleObstruction 1633 370 402 406 455 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1635 : ¬ diameterAtMost 1635 7 :=
  tupleObstruction 1635 369 391 397 478 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1636 : ¬ diameterAtMost 1636 7 :=
  tupleObstruction 1636 191 203 343 899 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1638 : ¬ diameterAtMost 1638 7 :=
  tupleObstruction 1638 289 295 508 546 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1640 : ¬ diameterAtMost 1640 7 :=
  tupleObstruction 1640 243 247 293 857 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1641 : ¬ diameterAtMost 1641 7 :=
  tupleObstruction 1641 384 392 402 463 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1642 : ¬ diameterAtMost 1642 7 :=
  tupleObstruction 1642 194 203 413 832 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1643 : ¬ diameterAtMost 1643 7 :=
  tupleObstruction 1643 383 408 412 440 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1644 : ¬ diameterAtMost 1644 7 :=
  tupleObstruction 1644 274 281 289 800 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1645 : ¬ diameterAtMost 1645 7 :=
  tupleObstruction 1645 355 364 434 492 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1646 : ¬ diameterAtMost 1646 7 :=
  tupleObstruction 1646 251 259 351 785 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1647 : ¬ diameterAtMost 1647 7 :=
  tupleObstruction 1647 359 364 375 549 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1648 : ¬ diameterAtMost 1648 7 :=
  tupleObstruction 1648 229 269 333 817 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1650 : ¬ diameterAtMost 1650 7 :=
  tupleObstruction 1650 275 344 376 655 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1652 : ¬ diameterAtMost 1652 7 :=
  tupleObstruction 1652 243 277 550 582 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1653 : ¬ diameterAtMost 1653 7 :=
  tupleObstruction 1653 387 410 418 438 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1656 : ¬ diameterAtMost 1656 7 :=
  tupleObstruction 1656 276 296 359 725 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1657 : ¬ diameterAtMost 1657 7 :=
  tupleObstruction 1657 337 344 465 511 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1658 : ¬ diameterAtMost 1658 7 :=
  tupleObstruction 1658 261 275 353 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1659 : ¬ diameterAtMost 1659 7 :=
  tupleObstruction 1659 384 392 422 461 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1660 : ¬ diameterAtMost 1660 7 :=
  tupleObstruction 1660 271 281 339 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1661 : ¬ diameterAtMost 1661 7 :=
  tupleObstruction 1661 344 358 423 536 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1662 : ¬ diameterAtMost 1662 7 :=
  tupleObstruction 1662 277 376 414 595 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1663 : ¬ diameterAtMost 1663 7 :=
  tupleObstruction 1663 393 410 424 436 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1664 : ¬ diameterAtMost 1664 7 :=
  tupleObstruction 1664 163 199 424 878 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1665 : ¬ diameterAtMost 1665 7 :=
  tupleObstruction 1665 382 409 431 443 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1666 : ¬ diameterAtMost 1666 7 :=
  tupleObstruction 1666 209 239 347 871 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1667 : ¬ diameterAtMost 1667 7 :=
  tupleObstruction 1667 388 419 429 431 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1668 : ¬ diameterAtMost 1668 7 :=
  tupleObstruction 1668 278 296 335 759 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1671 : ¬ diameterAtMost 1671 7 :=
  tupleObstruction 1671 389 421 428 433 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1672 : ¬ diameterAtMost 1672 7 :=
  tupleObstruction 1672 183 265 283 941 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1673 : ¬ diameterAtMost 1673 7 :=
  tupleObstruction 1673 373 409 413 478 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1674 : ¬ diameterAtMost 1674 7 :=
  tupleObstruction 1674 355 379 382 558 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1675 : ¬ diameterAtMost 1675 7 :=
  tupleObstruction 1675 389 413 434 439 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1676 : ¬ diameterAtMost 1676 7 :=
  tupleObstruction 1676 187 317 319 853 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1677 : ¬ diameterAtMost 1677 7 :=
  tupleObstruction 1677 367 368 443 499 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1678 : ¬ diameterAtMost 1678 7 :=
  tupleObstruction 1678 227 237 363 851 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1679 : ¬ diameterAtMost 1679 7 :=
  tupleObstruction 1679 379 409 418 473 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1680 : ¬ diameterAtMost 1680 7 :=
  tupleObstruction 1680 295 327 381 677 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1681 : ¬ diameterAtMost 1681 7 :=
  tupleObstruction 1681 311 395 439 536 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1682 : ¬ diameterAtMost 1682 7 :=
  tupleObstruction 1682 223 233 437 789 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1683 : ¬ diameterAtMost 1683 7 :=
  tupleObstruction 1683 398 421 429 435 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1684 : ¬ diameterAtMost 1684 7 :=
  tupleObstruction 1684 274 314 359 737 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1686 : ¬ diameterAtMost 1686 7 :=
  tupleObstruction 1686 281 363 517 525 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1688 : ¬ diameterAtMost 1688 7 :=
  tupleObstruction 1688 331 389 410 558 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1689 : ¬ diameterAtMost 1689 7 :=
  tupleObstruction 1689 373 417 427 472 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1690 : ¬ diameterAtMost 1690 7 :=
  tupleObstruction 1690 377 393 442 478 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1691 : ¬ diameterAtMost 1691 7 :=
  tupleObstruction 1691 395 402 424 470 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1692 : ¬ diameterAtMost 1692 7 :=
  tupleObstruction 1692 327 357 383 625 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1693 : ¬ diameterAtMost 1693 7 :=
  tupleObstruction 1693 375 436 439 443 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1694 : ¬ diameterAtMost 1694 7 :=
  tupleObstruction 1694 242 257 594 601 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1695 : ¬ diameterAtMost 1695 7 :=
  tupleObstruction 1695 402 419 433 441 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1696 : ¬ diameterAtMost 1696 7 :=
  tupleObstruction 1696 229 257 351 859 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1697 : ¬ diameterAtMost 1697 7 :=
  tupleObstruction 1697 386 418 435 458 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1698 : ¬ diameterAtMost 1698 7 :=
  tupleObstruction 1698 283 449 472 494 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1699 : ¬ diameterAtMost 1699 7 :=
  tupleObstruction 1699 385 408 434 472 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1700 : ¬ diameterAtMost 1700 7 :=
  tupleObstruction 1700 305 333 343 719 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1702 : ¬ diameterAtMost 1702 7 :=
  tupleObstruction 1702 283 287 541 591 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1703 : ¬ diameterAtMost 1703 7 :=
  tupleObstruction 1703 379 410 427 487 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1704 : ¬ diameterAtMost 1704 7 :=
  tupleObstruction 1704 295 317 329 763 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1706 : ¬ diameterAtMost 1706 7 :=
  tupleObstruction 1706 257 279 311 859 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1707 : ¬ diameterAtMost 1707 7 :=
  tupleObstruction 1707 390 407 449 461 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1708 : ¬ diameterAtMost 1708 7 :=
  tupleObstruction 1708 283 293 367 765 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1709 : ¬ diameterAtMost 1709 7 :=
  tupleObstruction 1709 362 395 468 484 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1710 : ¬ diameterAtMost 1710 7 :=
  tupleObstruction 1710 361 363 418 568 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1711 : ¬ diameterAtMost 1711 7 :=
  tupleObstruction 1711 401 433 438 439 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1712 : ¬ diameterAtMost 1712 7 :=
  tupleObstruction 1712 281 291 307 833 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1714 : ¬ diameterAtMost 1714 7 :=
  tupleObstruction 1714 217 220 233 1044 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1716 : ¬ diameterAtMost 1716 7 :=
  tupleObstruction 1716 313 324 338 741 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1717 : ¬ diameterAtMost 1717 7 :=
  tupleObstruction 1717 363 377 393 584 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1718 : ¬ diameterAtMost 1718 7 :=
  tupleObstruction 1718 277 333 539 569 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1719 : ¬ diameterAtMost 1719 7 :=
  tupleObstruction 1719 401 419 441 458 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1720 : ¬ diameterAtMost 1720 7 :=
  tupleObstruction 1720 210 214 241 1055 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1722 : ¬ diameterAtMost 1722 7 :=
  tupleObstruction 1722 348 367 369 638 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1723 : ¬ diameterAtMost 1723 7 :=
  tupleObstruction 1723 391 441 445 446 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1724 : ¬ diameterAtMost 1724 7 :=
  tupleObstruction 1724 283 290 309 842 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1726 : ¬ diameterAtMost 1726 7 :=
  tupleObstruction 1726 283 311 363 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1727 : ¬ diameterAtMost 1727 7 :=
  tupleObstruction 1727 409 424 431 463 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1728 : ¬ diameterAtMost 1728 7 :=
  tupleObstruction 1728 277 299 305 847 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1732 : ¬ diameterAtMost 1732 7 :=
  tupleObstruction 1732 301 325 339 767 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1733 : ¬ diameterAtMost 1733 7 :=
  tupleObstruction 1733 395 434 451 453 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1734 : ¬ diameterAtMost 1734 7 :=
  tupleObstruction 1734 289 467 485 493 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1735 : ¬ diameterAtMost 1735 7 :=
  tupleObstruction 1735 409 427 443 456 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1736 : ¬ diameterAtMost 1736 7 :=
  tupleObstruction 1736 274 359 366 737 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1738 : ¬ diameterAtMost 1738 7 :=
  tupleObstruction 1738 283 291 383 781 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1739 : ¬ diameterAtMost 1739 7 :=
  tupleObstruction 1739 393 410 457 479 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1740 : ¬ diameterAtMost 1740 7 :=
  tupleObstruction 1740 369 384 407 580 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1741 : ¬ diameterAtMost 1741 7 :=
  tupleObstruction 1741 386 424 428 503 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1742 : ¬ diameterAtMost 1742 7 :=
  tupleObstruction 1742 311 314 428 689 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1743 : ¬ diameterAtMost 1743 7 :=
  tupleObstruction 1743 407 439 446 451 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1744 : ¬ diameterAtMost 1744 7 :=
  tupleObstruction 1744 367 419 425 533 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1745 : ¬ diameterAtMost 1745 7 :=
  tupleObstruction 1745 401 416 447 481 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1748 : ¬ diameterAtMost 1748 7 :=
  tupleObstruction 1748 287 305 313 843 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1749 : ¬ diameterAtMost 1749 7 :=
  tupleObstruction 1749 16 70 575 1088 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1750 : ¬ diameterAtMost 1750 7 :=
  tupleObstruction 1750 283 335 351 781 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1752 : ¬ diameterAtMost 1752 7 :=
  tupleObstruction 1752 292 477 491 492 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1754 : ¬ diameterAtMost 1754 7 :=
  tupleObstruction 1754 291 299 308 856 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1755 : ¬ diameterAtMost 1755 7 :=
  tupleObstruction 1755 16 66 553 1120 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1756 : ¬ diameterAtMost 1756 7 :=
  tupleObstruction 1756 290 409 451 606 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1760 : ¬ diameterAtMost 1760 7 :=
  tupleObstruction 1760 325 333 355 747 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1762 : ¬ diameterAtMost 1762 7 :=
  tupleObstruction 1762 272 283 347 860 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1763 : ¬ diameterAtMost 1763 7 :=
  tupleObstruction 1763 398 425 469 471 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1764 : ¬ diameterAtMost 1764 7 :=
  tupleObstruction 1764 294 390 449 631 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1765 : ¬ diameterAtMost 1765 7 :=
  tupleObstruction 1765 415 447 449 454 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1768 : ¬ diameterAtMost 1768 7 :=
  tupleObstruction 1768 201 217 461 889 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1769 : ¬ diameterAtMost 1769 7 :=
  tupleObstruction 1769 422 443 451 453 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1770 : ¬ diameterAtMost 1770 7 :=
  tupleObstruction 1770 354 417 454 545 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1771 : ¬ diameterAtMost 1771 7 :=
  tupleObstruction 1771 407 431 460 473 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1772 : ¬ diameterAtMost 1772 7 :=
  tupleObstruction 1772 293 307 562 610 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1773 : ¬ diameterAtMost 1773 7 :=
  tupleObstruction 1773 417 449 453 454 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1774 : ¬ diameterAtMost 1774 7 :=
  tupleObstruction 1774 293 309 327 845 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1776 : ¬ diameterAtMost 1776 7 :=
  tupleObstruction 1776 389 397 398 592 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1780 : ¬ diameterAtMost 1780 7 :=
  tupleObstruction 1780 369 379 427 605 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1781 : ¬ diameterAtMost 1781 7 :=
  tupleObstruction 1781 381 417 472 511 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1782 : ¬ diameterAtMost 1782 7 :=
  tupleObstruction 1782 389 393 406 594 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1784 : ¬ diameterAtMost 1784 7 :=
  tupleObstruction 1784 305 317 339 823 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1785 : ¬ diameterAtMost 1785 7 :=
  tupleObstruction 1785 426 447 455 457 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1786 : ¬ diameterAtMost 1786 7 :=
  tupleObstruction 1786 361 465 473 487 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1787 : ¬ diameterAtMost 1787 7 :=
  tupleObstruction 1787 396 443 467 481 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1788 : ¬ diameterAtMost 1788 7 :=
  tupleObstruction 1788 402 448 463 475 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1790 : ¬ diameterAtMost 1790 7 :=
  tupleObstruction 1790 358 464 481 487 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1791 : ¬ diameterAtMost 1791 7 :=
  tupleObstruction 1791 423 450 457 461 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1792 : ¬ diameterAtMost 1792 7 :=
  tupleObstruction 1792 293 467 511 521 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1793 : ¬ diameterAtMost 1793 7 :=
  tupleObstruction 1793 425 436 439 493 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1794 : ¬ diameterAtMost 1794 7 :=
  tupleObstruction 1794 338 468 477 511 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1795 : ¬ diameterAtMost 1795 7 :=
  tupleObstruction 1795 16 74 585 1120 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1796 : ¬ diameterAtMost 1796 7 :=
  tupleObstruction 1796 299 301 346 850 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1798 : ¬ diameterAtMost 1798 7 :=
  tupleObstruction 1798 283 296 318 901 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1800 : ¬ diameterAtMost 1800 7 :=
  tupleObstruction 1800 380 419 440 561 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1802 : ¬ diameterAtMost 1802 7 :=
  tupleObstruction 1802 317 327 343 815 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1803 : ¬ diameterAtMost 1803 7 :=
  tupleObstruction 1803 407 443 447 506 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1804 : ¬ diameterAtMost 1804 7 :=
  tupleObstruction 1804 269 286 292 957 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1805 : ¬ diameterAtMost 1805 7 :=
  tupleObstruction 1805 417 457 462 469 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1806 : ¬ diameterAtMost 1806 7 :=
  tupleObstruction 1806 301 463 519 523 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1808 : ¬ diameterAtMost 1808 7 :=
  tupleObstruction 1808 315 463 503 527 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1810 : ¬ diameterAtMost 1810 7 :=
  tupleObstruction 1810 403 437 479 491 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1811 : ¬ diameterAtMost 1811 7 :=
  tupleObstruction 1811 410 442 443 516 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1812 : ¬ diameterAtMost 1812 7 :=
  tupleObstruction 1812 374 377 457 604 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1814 : ¬ diameterAtMost 1814 7 :=
  tupleObstruction 1814 285 389 563 577 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1816 : ¬ diameterAtMost 1816 7 :=
  tupleObstruction 1816 225 253 541 797 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1819 : ¬ diameterAtMost 1819 7 :=
  tupleObstruction 1819 428 460 465 466 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1820 : ¬ diameterAtMost 1820 7 :=
  tupleObstruction 1820 325 363 373 759 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1823 : ¬ diameterAtMost 1823 7 :=
  tupleObstruction 1823 431 458 465 469 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1824 : ¬ diameterAtMost 1824 7 :=
  tupleObstruction 1824 311 337 353 823 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1826 : ¬ diameterAtMost 1826 7 :=
  tupleObstruction 1826 286 329 396 815 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1827 : ¬ diameterAtMost 1827 7 :=
  tupleObstruction 1827 435 451 469 472 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1828 : ¬ diameterAtMost 1828 7 :=
  tupleObstruction 1828 283 305 487 753 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1829 : ¬ diameterAtMost 1829 7 :=
  tupleObstruction 1829 419 458 474 478 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1830 : ¬ diameterAtMost 1830 7 :=
  tupleObstruction 1830 376 428 477 549 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1831 : ¬ diameterAtMost 1831 7 :=
  tupleObstruction 1831 411 442 488 490 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1832 : ¬ diameterAtMost 1832 7 :=
  tupleObstruction 1832 307 389 413 723 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1833 : ¬ diameterAtMost 1833 7 :=
  tupleObstruction 1833 435 458 468 472 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1835 : ¬ diameterAtMost 1835 7 :=
  tupleObstruction 1835 424 453 473 485 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1838 : ¬ diameterAtMost 1838 7 :=
  tupleObstruction 1838 301 333 369 835 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1839 : ¬ diameterAtMost 1839 7 :=
  tupleObstruction 1839 429 452 472 486 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1840 : ¬ diameterAtMost 1840 7 :=
  tupleObstruction 1840 363 373 539 565 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1843 : ¬ diameterAtMost 1843 7 :=
  tupleObstruction 1843 433 465 466 479 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1844 : ¬ diameterAtMost 1844 7 :=
  tupleObstruction 1844 305 319 329 891 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1846 : ¬ diameterAtMost 1846 7 :=
  tupleObstruction 1846 316 453 482 595 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1847 : ¬ diameterAtMost 1847 7 :=
  tupleObstruction 1847 16 70 609 1152 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1848 : ¬ diameterAtMost 1848 7 :=
  tupleObstruction 1848 391 393 450 614 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1849 : ¬ diameterAtMost 1849 7 :=
  tupleObstruction 1849 421 459 481 488 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1851 : ¬ diameterAtMost 1851 7 :=
  tupleObstruction 1851 435 443 446 527 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1852 : ¬ diameterAtMost 1852 7 :=
  tupleObstruction 1852 307 317 338 890 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1854 : ¬ diameterAtMost 1854 7 :=
  tupleObstruction 1854 403 407 426 618 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1855 : ¬ diameterAtMost 1855 7 :=
  tupleObstruction 1855 441 443 458 513 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1856 : ¬ diameterAtMost 1856 7 :=
  tupleObstruction 1856 305 331 587 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1858 : ¬ diameterAtMost 1858 7 :=
  tupleObstruction 1858 293 393 541 631 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1859 : ¬ diameterAtMost 1859 7 :=
  tupleObstruction 1859 16 74 601 1168 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1860 : ¬ diameterAtMost 1860 7 :=
  tupleObstruction 1860 322 477 503 558 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1862 : ¬ diameterAtMost 1862 7 :=
  tupleObstruction 1862 320 399 454 689 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1864 : ¬ diameterAtMost 1864 7 :=
  tupleObstruction 1864 275 311 313 965 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1865 : ¬ diameterAtMost 1865 7 :=
  tupleObstruction 1865 441 454 458 512 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1866 : ¬ diameterAtMost 1866 7 :=
  tupleObstruction 1866 409 413 422 622 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1867 : ¬ diameterAtMost 1867 7 :=
  tupleObstruction 1867 430 449 457 531 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1868 : ¬ diameterAtMost 1868 7 :=
  tupleObstruction 1868 367 445 521 535 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1870 : ¬ diameterAtMost 1870 7 :=
  tupleObstruction 1870 409 453 491 517 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1872 : ¬ diameterAtMost 1872 7 :=
  tupleObstruction 1872 373 407 439 653 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1874 : ¬ diameterAtMost 1874 7 :=
  tupleObstruction 1874 318 352 383 821 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1875 : ¬ diameterAtMost 1875 7 :=
  tupleObstruction 1875 16 74 633 1152 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1876 : ¬ diameterAtMost 1876 7 :=
  tupleObstruction 1876 279 295 401 901 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1877 : ¬ diameterAtMost 1877 7 :=
  tupleObstruction 1877 437 474 478 488 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1878 : ¬ diameterAtMost 1878 7 :=
  tupleObstruction 1878 393 416 443 626 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1880 : ¬ diameterAtMost 1880 7 :=
  tupleObstruction 1880 376 428 531 545 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1883 : ¬ diameterAtMost 1883 7 :=
  tupleObstruction 1883 439 458 489 497 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1884 : ¬ diameterAtMost 1884 7 :=
  tupleObstruction 1884 395 408 453 628 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1886 : ¬ diameterAtMost 1886 7 :=
  tupleObstruction 1886 341 379 574 592 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1888 : ¬ diameterAtMost 1888 7 :=
  tupleObstruction 1888 313 323 575 677 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1890 : ¬ diameterAtMost 1890 7 :=
  tupleObstruction 1890 405 428 464 593 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1891 : ¬ diameterAtMost 1891 7 :=
  tupleObstruction 1891 438 464 487 502 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1892 : ¬ diameterAtMost 1892 7 :=
  tupleObstruction 1892 405 434 482 571 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1893 : ¬ diameterAtMost 1893 7 :=
  tupleObstruction 1893 448 455 489 501 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1894 : ¬ diameterAtMost 1894 7 :=
  tupleObstruction 1894 321 339 353 881 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1895 : ¬ diameterAtMost 1895 7 :=
  tupleObstruction 1895 447 466 481 501 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1896 : ¬ diameterAtMost 1896 7 :=
  tupleObstruction 1896 403 417 444 632 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1897 : ¬ diameterAtMost 1897 7 :=
  tupleObstruction 1897 441 478 482 496 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1898 : ¬ diameterAtMost 1898 7 :=
  tupleObstruction 1898 331 398 471 698 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1899 : ¬ diameterAtMost 1899 7 :=
  tupleObstruction 1899 8 146 681 1064 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1900 : ¬ diameterAtMost 1900 7 :=
  tupleObstruction 1900 380 383 445 692 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1902 : ¬ diameterAtMost 1902 7 :=
  tupleObstruction 1902 347 419 543 593 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1904 : ¬ diameterAtMost 1904 7 :=
  tupleObstruction 1904 349 511 515 529 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1905 : ¬ diameterAtMost 1905 7 :=
  tupleObstruction 1905 453 466 487 499 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1906 : ¬ diameterAtMost 1906 7 :=
  tupleObstruction 1906 323 355 399 829 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1907 : ¬ diameterAtMost 1907 7 :=
  tupleObstruction 1907 448 479 489 491 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1908 : ¬ diameterAtMost 1908 7 :=
  tupleObstruction 1908 387 425 533 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1910 : ¬ diameterAtMost 1910 7 :=
  tupleObstruction 1910 383 451 503 573 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1911 : ¬ diameterAtMost 1911 7 :=
  tupleObstruction 1911 448 472 493 498 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1913 : ¬ diameterAtMost 1913 7 :=
  tupleObstruction 1913 455 478 488 492 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1914 : ¬ diameterAtMost 1914 7 :=
  tupleObstruction 1914 388 397 491 638 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1915 : ¬ diameterAtMost 1915 7 :=
  tupleObstruction 1915 440 487 492 496 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1916 : ¬ diameterAtMost 1916 7 :=
  tupleObstruction 1916 411 437 473 595 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1918 : ¬ diameterAtMost 1918 7 :=
  tupleObstruction 1918 409 411 487 611 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1920 : ¬ diameterAtMost 1920 7 :=
  tupleObstruction 1920 408 431 441 640 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1922 : ¬ diameterAtMost 1922 7 :=
  tupleObstruction 1922 373 411 419 719 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1924 : ¬ diameterAtMost 1924 7 :=
  tupleObstruction 1924 395 409 466 654 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1926 : ¬ diameterAtMost 1926 7 :=
  tupleObstruction 1926 396 457 459 614 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1928 : ¬ diameterAtMost 1928 7 :=
  tupleObstruction 1928 331 349 389 859 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1930 : ¬ diameterAtMost 1930 7 :=
  tupleObstruction 1930 422 498 499 511 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1932 : ¬ diameterAtMost 1932 7 :=
  tupleObstruction 1932 394 407 487 644 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1934 : ¬ diameterAtMost 1934 7 :=
  tupleObstruction 1934 371 494 527 542 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1936 : ¬ diameterAtMost 1936 7 :=
  tupleObstruction 1936 365 499 527 545 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1938 : ¬ diameterAtMost 1938 7 :=
  tupleObstruction 1938 432 493 499 514 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1940 : ¬ diameterAtMost 1940 7 :=
  tupleObstruction 1940 343 371 493 733 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1941 : ¬ diameterAtMost 1941 7 :=
  tupleObstruction 1941 457 470 471 543 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1942 : ¬ diameterAtMost 1942 7 :=
  tupleObstruction 1942 407 461 467 607 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1943 : ¬ diameterAtMost 1943 7 :=
  tupleObstruction 1943 458 490 491 504 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1944 : ¬ diameterAtMost 1944 7 :=
  tupleObstruction 1944 426 479 515 524 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1946 : ¬ diameterAtMost 1946 7 :=
  tupleObstruction 1946 349 417 439 741 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1947 : ¬ diameterAtMost 1947 7 :=
  tupleObstruction 1947 463 468 479 537 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1948 : ¬ diameterAtMost 1948 7 :=
  tupleObstruction 1948 407 411 441 689 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1950 : ¬ diameterAtMost 1950 7 :=
  tupleObstruction 1950 457 474 495 524 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1951 : ¬ diameterAtMost 1951 7 :=
  tupleObstruction 1951 454 482 501 514 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1952 : ¬ diameterAtMost 1952 7 :=
  tupleObstruction 1952 359 379 431 783 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1954 : ¬ diameterAtMost 1954 7 :=
  tupleObstruction 1954 335 393 413 813 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1955 : ¬ diameterAtMost 1955 7 :=
  tupleObstruction 1955 455 466 507 527 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1956 : ¬ diameterAtMost 1956 7 :=
  tupleObstruction 1956 441 486 514 515 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1957 : ¬ diameterAtMost 1957 7 :=
  tupleObstruction 1957 469 490 498 500 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1958 : ¬ diameterAtMost 1958 7 :=
  tupleObstruction 1958 401 484 536 537 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1959 : ¬ diameterAtMost 1959 7 :=
  tupleObstruction 1959 16 78 657 1208 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1960 : ¬ diameterAtMost 1960 7 :=
  tupleObstruction 1960 395 421 469 675 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1961 : ¬ diameterAtMost 1961 7 :=
  tupleObstruction 1961 459 497 502 503 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1962 : ¬ diameterAtMost 1962 7 :=
  tupleObstruction 1962 434 439 486 603 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1963 : ¬ diameterAtMost 1963 7 :=
  tupleObstruction 1963 457 486 503 517 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1964 : ¬ diameterAtMost 1964 7 :=
  tupleObstruction 1964 353 473 541 597 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1968 : ¬ diameterAtMost 1968 7 :=
  tupleObstruction 1968 409 411 530 618 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1970 : ¬ diameterAtMost 1970 7 :=
  tupleObstruction 1970 394 491 522 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1972 : ¬ diameterAtMost 1972 7 :=
  tupleObstruction 1972 349 431 455 737 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1974 : ¬ diameterAtMost 1974 7 :=
  tupleObstruction 1974 453 495 511 515 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1975 : ¬ diameterAtMost 1975 7 :=
  tupleObstruction 1975 469 487 492 527 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1976 : ¬ diameterAtMost 1976 7 :=
  tupleObstruction 1976 379 509 541 547 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1979 : ¬ diameterAtMost 1979 7 :=
  tupleObstruction 1979 452 479 507 541 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1980 : ¬ diameterAtMost 1980 7 :=
  tupleObstruction 1980 430 479 524 547 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1982 : ¬ diameterAtMost 1982 7 :=
  tupleObstruction 1982 458 496 511 517 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1984 : ¬ diameterAtMost 1984 7 :=
  tupleObstruction 1984 373 377 479 755 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1986 : ¬ diameterAtMost 1986 7 :=
  tupleObstruction 1986 427 434 463 662 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1988 : ¬ diameterAtMost 1988 7 :=
  tupleObstruction 1988 401 451 549 587 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1989 : ¬ diameterAtMost 1989 7 :=
  tupleObstruction 1989 34 561 628 766 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1990 : ¬ diameterAtMost 1990 7 :=
  tupleObstruction 1990 1 332 534 1123 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1992 : ¬ diameterAtMost 1992 7 :=
  tupleObstruction 1992 437 445 446 664 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1993 : ¬ diameterAtMost 1993 7 :=
  tupleObstruction 1993 478 499 507 509 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1994 : ¬ diameterAtMost 1994 7 :=
  tupleObstruction 1994 379 485 562 568 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1995 : ¬ diameterAtMost 1995 7 :=
  tupleObstruction 1995 38 583 665 709 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1996 : ¬ diameterAtMost 1996 7 :=
  tupleObstruction 1996 343 379 393 881 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1997 : ¬ diameterAtMost 1997 7 :=
  tupleObstruction 1997 476 497 501 523 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven1998 : ¬ diameterAtMost 1998 7 :=
  tupleObstruction 1998 437 457 543 561 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2000 : ¬ diameterAtMost 2000 7 :=
  tupleObstruction 2000 400 517 521 562 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2002 : ¬ diameterAtMost 2002 7 :=
  tupleObstruction 2002 412 429 431 730 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2003 : ¬ diameterAtMost 2003 7 :=
  tupleObstruction 2003 16 70 661 1256 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2004 : ¬ diameterAtMost 2004 7 :=
  tupleObstruction 2004 432 435 469 668 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2006 : ¬ diameterAtMost 2006 7 :=
  tupleObstruction 2006 443 479 537 547 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2008 : ¬ diameterAtMost 2008 7 :=
  tupleObstruction 2008 411 461 503 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2009 : ¬ diameterAtMost 2009 7 :=
  tupleObstruction 2009 32 264 365 1348 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2010 : ¬ diameterAtMost 2010 7 :=
  tupleObstruction 2010 431 483 493 603 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2011 : ¬ diameterAtMost 2011 7 :=
  tupleObstruction 2011 474 505 515 517 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2012 : ¬ diameterAtMost 2012 7 :=
  tupleObstruction 2012 361 379 387 885 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2013 : ¬ diameterAtMost 2013 7 :=
  tupleObstruction 2013 32 140 607 1234 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2016 : ¬ diameterAtMost 2016 7 :=
  tupleObstruction 2016 446 477 537 556 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2018 : ¬ diameterAtMost 2018 7 :=
  tupleObstruction 2018 391 499 539 589 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2019 : ¬ diameterAtMost 2019 7 :=
  tupleObstruction 2019 16 260 641 1102 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2020 : ¬ diameterAtMost 2020 7 :=
  tupleObstruction 2020 404 460 469 687 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2021 : ¬ diameterAtMost 2021 7 :=
  tupleObstruction 2021 476 505 514 526 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2023 : ¬ diameterAtMost 2023 7 :=
  tupleObstruction 2023 16 82 669 1256 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2024 : ¬ diameterAtMost 2024 7 :=
  tupleObstruction 2024 441 499 509 575 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2026 : ¬ diameterAtMost 2026 7 :=
  tupleObstruction 2026 362 397 465 802 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2027 : ¬ diameterAtMost 2027 7 :=
  tupleObstruction 2027 484 501 508 534 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2028 : ¬ diameterAtMost 2028 7 :=
  tupleObstruction 2028 442 478 549 559 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2029 : ¬ diameterAtMost 2029 7 :=
  tupleObstruction 2029 16 70 687 1256 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2032 : ¬ diameterAtMost 2032 7 :=
  tupleObstruction 2032 452 523 525 532 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2033 : ¬ diameterAtMost 2033 7 :=
  tupleObstruction 2033 482 511 515 525 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2034 : ¬ diameterAtMost 2034 7 :=
  tupleObstruction 2034 459 504 535 536 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2036 : ¬ diameterAtMost 2036 7 :=
  tupleObstruction 2036 381 397 431 827 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2038 : ¬ diameterAtMost 2038 7 :=
  tupleObstruction 2038 403 449 467 719 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2039 : ¬ diameterAtMost 2039 7 :=
  tupleObstruction 2039 485 512 519 523 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2040 : ¬ diameterAtMost 2040 7 :=
  tupleObstruction 2040 450 479 499 612 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2042 : ¬ diameterAtMost 2042 7 :=
  tupleObstruction 2042 449 487 489 617 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2043 : ¬ diameterAtMost 2043 7 :=
  tupleObstruction 2043 1 259 421 1362 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2044 : ¬ diameterAtMost 2044 7 :=
  tupleObstruction 2044 373 515 565 591 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2046 : ¬ diameterAtMost 2046 7 :=
  tupleObstruction 2046 480 502 507 557 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2048 : ¬ diameterAtMost 2048 7 :=
  tupleObstruction 2048 369 393 445 841 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2050 : ¬ diameterAtMost 2050 7 :=
  tupleObstruction 2050 439 513 541 557 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2051 : ¬ diameterAtMost 2051 7 :=
  tupleObstruction 2051 16 78 677 1280 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2052 : ¬ diameterAtMost 2052 7 :=
  tupleObstruction 2052 434 523 547 548 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2054 : ¬ diameterAtMost 2054 7 :=
  tupleObstruction 2054 462 514 529 549 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2055 : ¬ diameterAtMost 2055 7 :=
  tupleObstruction 2055 1 554 684 816 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2056 : ¬ diameterAtMost 2056 7 :=
  tupleObstruction 2056 415 439 441 761 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2057 : ¬ diameterAtMost 2057 7 :=
  tupleObstruction 2057 44 407 643 963 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2059 : ¬ diameterAtMost 2059 7 :=
  tupleObstruction 2059 490 508 524 537 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2060 : ¬ diameterAtMost 2060 7 :=
  tupleObstruction 2060 412 545 547 556 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2062 : ¬ diameterAtMost 2062 7 :=
  tupleObstruction 2062 373 485 591 613 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2063 : ¬ diameterAtMost 2063 7 :=
  tupleObstruction 2063 489 521 526 527 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2064 : ¬ diameterAtMost 2064 7 :=
  tupleObstruction 2064 423 537 541 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2067 : ¬ diameterAtMost 2067 7 :=
  tupleObstruction 2067 495 511 529 532 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2068 : ¬ diameterAtMost 2068 7 :=
  tupleObstruction 2068 405 443 463 757 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2070 : ¬ diameterAtMost 2070 7 :=
  tupleObstruction 2070 462 509 515 584 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2071 : ¬ diameterAtMost 2071 7 :=
  tupleObstruction 2071 16 82 669 1304 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2072 : ¬ diameterAtMost 2072 7 :=
  tupleObstruction 2072 444 527 529 572 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2074 : ¬ diameterAtMost 2074 7 :=
  tupleObstruction 2074 443 521 543 567 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2075 : ¬ diameterAtMost 2075 7 :=
  tupleObstruction 2075 494 507 530 544 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2076 : ¬ diameterAtMost 2076 7 :=
  tupleObstruction 2076 479 487 494 616 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2080 : ¬ diameterAtMost 2080 7 :=
  tupleObstruction 2080 429 497 525 629 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2082 : ¬ diameterAtMost 2082 7 :=
  tupleObstruction 2082 461 509 551 561 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2083 : ¬ diameterAtMost 2083 7 :=
  tupleObstruction 2083 16 74 689 1304 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2084 : ¬ diameterAtMost 2084 7 :=
  tupleObstruction 2084 367 391 405 921 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2086 : ¬ diameterAtMost 2086 7 :=
  tupleObstruction 2086 447 481 560 598 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2087 : ¬ diameterAtMost 2087 7 :=
  tupleObstruction 2087 32 172 717 1166 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2088 : ¬ diameterAtMost 2088 7 :=
  tupleObstruction 2088 482 487 511 608 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2089 : ¬ diameterAtMost 2089 7 :=
  tupleObstruction 2089 497 515 529 548 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2090 : ¬ diameterAtMost 2090 7 :=
  tupleObstruction 2090 479 512 549 550 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2091 : ¬ diameterAtMost 2091 7 :=
  tupleObstruction 2091 496 503 523 569 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2092 : ¬ diameterAtMost 2092 7 :=
  tupleObstruction 2092 419 485 577 611 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2094 : ¬ diameterAtMost 2094 7 :=
  tupleObstruction 2094 486 521 543 544 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2096 : ¬ diameterAtMost 2096 7 :=
  tupleObstruction 2096 386 463 513 734 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2097 : ¬ diameterAtMost 2097 7 :=
  tupleObstruction 2097 501 524 534 538 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2098 : ¬ diameterAtMost 2098 7 :=
  tupleObstruction 2098 431 503 514 650 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2099 : ¬ diameterAtMost 2099 7 :=
  tupleObstruction 2099 494 508 541 556 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2100 : ¬ diameterAtMost 2100 7 :=
  tupleObstruction 2100 450 531 553 566 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2101 : ¬ diameterAtMost 2101 7 :=
  tupleObstruction 2101 501 514 526 560 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2102 : ¬ diameterAtMost 2102 7 :=
  tupleObstruction 2102 415 418 557 712 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2104 : ¬ diameterAtMost 2104 7 :=
  tupleObstruction 2104 425 449 479 751 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2108 : ¬ diameterAtMost 2108 7 :=
  tupleObstruction 2108 411 479 601 617 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2110 : ¬ diameterAtMost 2110 7 :=
  tupleObstruction 2110 422 542 559 587 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2112 : ¬ diameterAtMost 2112 7 :=
  tupleObstruction 2112 488 529 544 551 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2113 : ¬ diameterAtMost 2113 7 :=
  tupleObstruction 2113 1 353 569 1190 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2114 : ¬ diameterAtMost 2114 7 :=
  tupleObstruction 2114 453 475 499 687 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2116 : ¬ diameterAtMost 2116 7 :=
  tupleObstruction 2116 464 532 555 565 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2117 : ¬ diameterAtMost 2117 7 :=
  tupleObstruction 2117 32 132 695 1258 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2118 : ¬ diameterAtMost 2118 7 :=
  tupleObstruction 2118 483 505 511 619 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2121 : ¬ diameterAtMost 2121 7 :=
  tupleObstruction 2121 18 172 573 1358 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2124 : ¬ diameterAtMost 2124 7 :=
  tupleObstruction 2124 482 509 523 610 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2126 : ¬ diameterAtMost 2126 7 :=
  tupleObstruction 2126 469 508 556 593 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2128 : ¬ diameterAtMost 2128 7 :=
  tupleObstruction 2128 448 487 593 600 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2129 : ¬ diameterAtMost 2129 7 :=
  tupleObstruction 2129 32 196 667 1234 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2130 : ¬ diameterAtMost 2130 7 :=
  tupleObstruction 2130 467 483 551 629 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2132 : ¬ diameterAtMost 2132 7 :=
  tupleObstruction 2132 367 387 485 893 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2133 : ¬ diameterAtMost 2133 7 :=
  tupleObstruction 2133 32 132 711 1258 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2134 : ¬ diameterAtMost 2134 7 :=
  tupleObstruction 2134 485 487 538 624 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2135 : ¬ diameterAtMost 2135 7 :=
  tupleObstruction 2135 32 172 701 1230 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2136 : ¬ diameterAtMost 2136 7 :=
  tupleObstruction 2136 459 537 565 575 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2137 : ¬ diameterAtMost 2137 7 :=
  tupleObstruction 2137 16 439 707 975 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2138 : ¬ diameterAtMost 2138 7 :=
  tupleObstruction 2138 481 525 527 605 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2140 : ¬ diameterAtMost 2140 7 :=
  tupleObstruction 2140 486 520 521 613 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2144 : ¬ diameterAtMost 2144 7 :=
  tupleObstruction 2144 443 489 557 655 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2145 : ¬ diameterAtMost 2145 7 :=
  tupleObstruction 2145 88 319 547 1191 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2147 : ¬ diameterAtMost 2147 7 :=
  tupleObstruction 2147 8 226 705 1208 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2148 : ¬ diameterAtMost 2148 7 :=
  tupleObstruction 2148 485 527 566 570 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2149 : ¬ diameterAtMost 2149 7 :=
  tupleObstruction 2149 508 525 531 585 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2150 : ¬ diameterAtMost 2150 7 :=
  tupleObstruction 2150 446 466 593 645 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2151 : ¬ diameterAtMost 2151 7 :=
  tupleObstruction 2151 1 359 579 1212 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2152 : ¬ diameterAtMost 2152 7 :=
  tupleObstruction 2152 455 521 583 593 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2156 : ¬ diameterAtMost 2156 7 :=
  tupleObstruction 2156 484 548 561 563 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2158 : ¬ diameterAtMost 2158 7 :=
  tupleObstruction 2158 445 466 509 738 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2161 : ¬ diameterAtMost 2161 7 :=
  tupleObstruction 2161 516 523 545 577 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2162 : ¬ diameterAtMost 2162 7 :=
  tupleObstruction 2162 446 515 517 684 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2164 : ¬ diameterAtMost 2164 7 :=
  tupleObstruction 2164 409 431 437 887 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2166 : ¬ diameterAtMost 2166 7 :=
  tupleObstruction 2166 489 541 551 585 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2167 : ¬ diameterAtMost 2167 7 :=
  tupleObstruction 2167 44 363 767 993 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2168 : ¬ diameterAtMost 2168 7 :=
  tupleObstruction 2168 478 539 565 586 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2170 : ¬ diameterAtMost 2170 7 :=
  tupleObstruction 2170 489 506 556 619 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2172 : ¬ diameterAtMost 2172 7 :=
  tupleObstruction 2172 500 529 532 611 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2174 : ¬ diameterAtMost 2174 7 :=
  tupleObstruction 2174 485 526 570 593 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2176 : ¬ diameterAtMost 2176 7 :=
  tupleObstruction 2176 437 507 541 691 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2177 : ¬ diameterAtMost 2177 7 :=
  tupleObstruction 2177 4 382 723 1068 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2178 : ¬ diameterAtMost 2178 7 :=
  tupleObstruction 2178 495 529 571 583 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2179 : ¬ diameterAtMost 2179 7 :=
  tupleObstruction 2179 16 74 721 1368 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2180 : ¬ diameterAtMost 2180 7 :=
  tupleObstruction 2180 437 471 503 769 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2181 : ¬ diameterAtMost 2181 7 :=
  tupleObstruction 2181 32 196 695 1258 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2182 : ¬ diameterAtMost 2182 7 :=
  tupleObstruction 2182 8 43 730 1401 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2183 : ¬ diameterAtMost 2183 7 :=
  tupleObstruction 2183 16 292 717 1158 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2184 : ¬ diameterAtMost 2184 7 :=
  tupleObstruction 2184 490 519 579 596 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2188 : ¬ diameterAtMost 2188 7 :=
  tupleObstruction 2188 421 542 569 656 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2189 : ¬ diameterAtMost 2189 7 :=
  tupleObstruction 2189 32 132 719 1306 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2190 : ¬ diameterAtMost 2190 7 :=
  tupleObstruction 2190 485 505 523 677 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2192 : ¬ diameterAtMost 2192 7 :=
  tupleObstruction 2192 458 563 565 606 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2193 : ¬ diameterAtMost 2193 7 :=
  tupleObstruction 2193 12 399 739 1043 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2194 : ¬ diameterAtMost 2194 7 :=
  tupleObstruction 2194 503 549 565 577 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2195 : ¬ diameterAtMost 2195 7 :=
  tupleObstruction 2195 16 74 721 1384 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2196 : ¬ diameterAtMost 2196 7 :=
  tupleObstruction 2196 3 281 731 1181 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2197 : ¬ diameterAtMost 2197 7 :=
  tupleObstruction 2197 16 74 723 1384 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2198 : ¬ diameterAtMost 2198 7 :=
  tupleObstruction 2198 478 529 542 649 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2200 : ¬ diameterAtMost 2200 7 :=
  tupleObstruction 2200 487 539 541 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2202 : ¬ diameterAtMost 2202 7 :=
  tupleObstruction 2202 510 531 568 593 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2204 : ¬ diameterAtMost 2204 7 :=
  tupleObstruction 2204 486 497 566 655 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2208 : ¬ diameterAtMost 2208 7 :=
  tupleObstruction 2208 490 491 547 680 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2209 : ¬ diameterAtMost 2209 7 :=
  tupleObstruction 2209 2 467 608 1132 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2210 : ¬ diameterAtMost 2210 7 :=
  tupleObstruction 2210 501 530 553 626 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2211 : ¬ diameterAtMost 2211 7 :=
  tupleObstruction 2211 44 473 581 1113 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2212 : ¬ diameterAtMost 2212 7 :=
  tupleObstruction 2212 457 473 474 808 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2213 : ¬ diameterAtMost 2213 7 :=
  tupleObstruction 2213 32 172 695 1314 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2215 : ¬ diameterAtMost 2215 7 :=
  tupleObstruction 2215 16 300 733 1166 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2216 : ¬ diameterAtMost 2216 7 :=
  tupleObstruction 2216 478 559 584 595 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2221 : ¬ diameterAtMost 2221 7 :=
  tupleObstruction 2221 16 292 735 1178 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2222 : ¬ diameterAtMost 2222 7 :=
  tupleObstruction 2222 517 550 577 578 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2226 : ¬ diameterAtMost 2226 7 :=
  tupleObstruction 2226 516 537 539 634 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2228 : ¬ diameterAtMost 2228 7 :=
  tupleObstruction 2228 502 506 537 683 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2229 : ¬ diameterAtMost 2229 7 :=
  tupleObstruction 2229 32 172 679 1346 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2230 : ¬ diameterAtMost 2230 7 :=
  tupleObstruction 2230 517 559 575 579 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2231 : ¬ diameterAtMost 2231 7 :=
  tupleObstruction 2231 532 543 549 607 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2232 : ¬ diameterAtMost 2232 7 :=
  tupleObstruction 2232 513 522 575 622 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2234 : ¬ diameterAtMost 2234 7 :=
  tupleObstruction 2234 518 527 565 624 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2236 : ¬ diameterAtMost 2236 7 :=
  tupleObstruction 2236 476 571 589 600 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2237 : ¬ diameterAtMost 2237 7 :=
  tupleObstruction 2237 16 284 703 1234 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2238 : ¬ diameterAtMost 2238 7 :=
  tupleObstruction 2238 511 544 585 598 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2240 : ¬ diameterAtMost 2240 7 :=
  tupleObstruction 2240 508 537 539 656 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2241 : ¬ diameterAtMost 2241 7 :=
  tupleObstruction 2241 72 333 544 1292 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2242 : ¬ diameterAtMost 2242 7 :=
  tupleObstruction 2242 506 523 602 611 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2244 : ¬ diameterAtMost 2244 7 :=
  tupleObstruction 2244 492 569 579 604 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2245 : ¬ diameterAtMost 2245 7 :=
  tupleObstruction 2245 16 106 775 1348 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2246 : ¬ diameterAtMost 2246 7 :=
  tupleObstruction 2246 508 533 573 632 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2247 : ¬ diameterAtMost 2247 7 :=
  tupleObstruction 2247 32 148 865 1202 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2248 : ¬ diameterAtMost 2248 7 :=
  tupleObstruction 2248 508 570 571 599 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2250 : ¬ diameterAtMost 2250 7 :=
  tupleObstruction 2250 501 523 586 640 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2251 : ¬ diameterAtMost 2251 7 :=
  tupleObstruction 2251 16 292 713 1230 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2252 : ¬ diameterAtMost 2252 7 :=
  tupleObstruction 2252 465 539 567 681 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2256 : ¬ diameterAtMost 2256 7 :=
  tupleObstruction 2256 519 526 570 641 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2257 : ¬ diameterAtMost 2257 7 :=
  tupleObstruction 2257 4 398 751 1104 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2259 : ¬ diameterAtMost 2259 7 :=
  tupleObstruction 2259 48 164 821 1226 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2260 : ¬ diameterAtMost 2260 7 :=
  tupleObstruction 2260 513 514 554 679 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2261 : ¬ diameterAtMost 2261 7 :=
  tupleObstruction 2261 16 308 743 1194 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2262 : ¬ diameterAtMost 2262 7 :=
  tupleObstruction 2262 516 542 593 611 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2263 : ¬ diameterAtMost 2263 7 :=
  tupleObstruction 2263 5 284 761 1213 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2264 : ¬ diameterAtMost 2264 7 :=
  tupleObstruction 2264 485 499 509 771 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2266 : ¬ diameterAtMost 2266 7 :=
  tupleObstruction 2266 509 515 602 640 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2268 : ¬ diameterAtMost 2268 7 :=
  tupleObstruction 2268 514 571 581 602 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2273 : ¬ diameterAtMost 2273 7 :=
  tupleObstruction 2273 16 94 747 1416 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2274 : ¬ diameterAtMost 2274 7 :=
  tupleObstruction 2274 537 554 582 601 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2275 : ¬ diameterAtMost 2275 7 :=
  tupleObstruction 2275 20 365 753 1137 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2276 : ¬ diameterAtMost 2276 7 :=
  tupleObstruction 2276 494 531 599 652 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2278 : ¬ diameterAtMost 2278 7 :=
  tupleObstruction 2278 526 569 583 600 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2279 : ¬ diameterAtMost 2279 7 :=
  tupleObstruction 2279 32 164 749 1334 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2280 : ¬ diameterAtMost 2280 7 :=
  tupleObstruction 2280 526 533 557 664 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2282 : ¬ diameterAtMost 2282 7 :=
  tupleObstruction 2282 502 551 596 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2283 : ¬ diameterAtMost 2283 7 :=
  tupleObstruction 2283 32 260 533 1458 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2284 : ¬ diameterAtMost 2284 7 :=
  tupleObstruction 2284 508 589 591 596 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2288 : ¬ diameterAtMost 2288 7 :=
  tupleObstruction 2288 518 531 571 668 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2290 : ¬ diameterAtMost 2290 7 :=
  tupleObstruction 2290 534 575 589 592 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2291 : ¬ diameterAtMost 2291 7 :=
  tupleObstruction 2291 16 364 673 1238 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2292 : ¬ diameterAtMost 2292 7 :=
  tupleObstruction 2292 519 562 580 631 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2293 : ¬ diameterAtMost 2293 7 :=
  tupleObstruction 2293 1 475 617 1200 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2294 : ¬ diameterAtMost 2294 7 :=
  tupleObstruction 2294 533 575 591 595 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2295 : ¬ diameterAtMost 2295 7 :=
  tupleObstruction 2295 48 164 813 1270 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2296 : ¬ diameterAtMost 2296 7 :=
  tupleObstruction 2296 529 538 539 690 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2298 : ¬ diameterAtMost 2298 7 :=
  tupleObstruction 2298 539 550 576 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2299 : ¬ diameterAtMost 2299 7 :=
  tupleObstruction 2299 44 495 801 959 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2300 : ¬ diameterAtMost 2300 7 :=
  tupleObstruction 2300 524 565 583 628 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2302 : ¬ diameterAtMost 2302 7 :=
  tupleObstruction 2302 538 579 590 595 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2304 : ¬ diameterAtMost 2304 7 :=
  tupleObstruction 2304 513 594 596 601 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2307 : ¬ diameterAtMost 2307 7 :=
  tupleObstruction 2307 32 164 901 1210 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2308 : ¬ diameterAtMost 2308 7 :=
  tupleObstruction 2308 515 530 602 661 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2309 : ¬ diameterAtMost 2309 7 :=
  tupleObstruction 2309 13 623 761 912 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2310 : ¬ diameterAtMost 2310 7 :=
  tupleObstruction 2310 543 546 575 646 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2311 : ¬ diameterAtMost 2311 7 :=
  tupleObstruction 2311 4 402 769 1136 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2312 : ¬ diameterAtMost 2312 7 :=
  tupleObstruction 2312 533 562 584 633 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2313 : ¬ diameterAtMost 2313 7 :=
  tupleObstruction 2313 48 188 771 1306 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2314 : ¬ diameterAtMost 2314 7 :=
  tupleObstruction 2314 531 563 566 654 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2315 : ¬ diameterAtMost 2315 7 :=
  tupleObstruction 2315 4 294 769 1248 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2316 : ¬ diameterAtMost 2316 7 :=
  tupleObstruction 2316 513 586 606 611 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2318 : ¬ diameterAtMost 2318 7 :=
  tupleObstruction 2318 546 548 575 649 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2320 : ¬ diameterAtMost 2320 7 :=
  tupleObstruction 2320 530 563 604 623 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2322 : ¬ diameterAtMost 2322 7 :=
  tupleObstruction 2322 549 576 583 614 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2324 : ¬ diameterAtMost 2324 7 :=
  tupleObstruction 2324 498 585 595 646 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2326 : ¬ diameterAtMost 2326 7 :=
  tupleObstruction 2326 507 541 591 687 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2327 : ¬ diameterAtMost 2327 7 :=
  tupleObstruction 2327 52 455 670 1150 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2328 : ¬ diameterAtMost 2328 7 :=
  tupleObstruction 2328 538 546 605 639 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2329 : ¬ diameterAtMost 2329 7 :=
  tupleObstruction 2329 32 140 799 1358 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2330 : ¬ diameterAtMost 2330 7 :=
  tupleObstruction 2330 542 585 597 606 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2332 : ¬ diameterAtMost 2332 7 :=
  tupleObstruction 2332 499 571 605 657 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2333 : ¬ diameterAtMost 2333 7 :=
  tupleObstruction 2333 4 350 683 1296 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2334 : ¬ diameterAtMost 2334 7 :=
  tupleObstruction 2334 538 577 592 627 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2336 : ¬ diameterAtMost 2336 7 :=
  tupleObstruction 2336 526 547 587 676 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2337 : ¬ diameterAtMost 2337 7 :=
  tupleObstruction 2337 44 495 823 975 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2339 : ¬ diameterAtMost 2339 7 :=
  tupleObstruction 2339 32 156 769 1382 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2340 : ¬ diameterAtMost 2340 7 :=
  tupleObstruction 2340 523 524 591 702 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2341 : ¬ diameterAtMost 2341 7 :=
  tupleObstruction 2341 16 324 775 1226 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2342 : ¬ diameterAtMost 2342 7 :=
  tupleObstruction 2342 554 581 592 615 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2343 : ¬ diameterAtMost 2343 7 :=
  tupleObstruction 2343 44 495 692 1112 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2344 : ¬ diameterAtMost 2344 7 :=
  tupleObstruction 2344 521 579 589 655 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2348 : ¬ diameterAtMost 2348 7 :=
  tupleObstruction 2348 1 389 631 1327 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2350 : ¬ diameterAtMost 2350 7 :=
  tupleObstruction 2350 542 599 604 605 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2351 : ¬ diameterAtMost 2351 7 :=
  tupleObstruction 2351 40 94 723 1494 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2352 : ¬ diameterAtMost 2352 7 :=
  tupleObstruction 2352 527 541 605 679 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2356 : ¬ diameterAtMost 2356 7 :=
  tupleObstruction 2356 532 585 619 620 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2357 : ¬ diameterAtMost 2357 7 :=
  tupleObstruction 2357 32 172 807 1346 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2358 : ¬ diameterAtMost 2358 7 :=
  tupleObstruction 2358 558 575 603 622 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2359 : ¬ diameterAtMost 2359 7 :=
  tupleObstruction 2359 16 90 761 1492 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2360 : ¬ diameterAtMost 2360 7 :=
  tupleObstruction 2360 530 551 571 708 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2367 : ¬ diameterAtMost 2367 7 :=
  tupleObstruction 2367 72 297 692 1306 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2369 : ¬ diameterAtMost 2369 7 :=
  tupleObstruction 2369 64 631 752 922 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2371 : ¬ diameterAtMost 2371 7 :=
  tupleObstruction 2371 25 376 679 1291 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2373 : ¬ diameterAtMost 2373 7 :=
  tupleObstruction 2373 43 237 791 1302 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2375 : ¬ diameterAtMost 2375 7 :=
  tupleObstruction 2375 32 300 781 1262 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2379 : ¬ diameterAtMost 2379 7 :=
  tupleObstruction 2379 52 455 622 1250 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2385 : ¬ diameterAtMost 2385 7 :=
  tupleObstruction 2385 72 279 652 1382 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2387 : ¬ diameterAtMost 2387 7 :=
  tupleObstruction 2387 88 297 777 1225 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2389 : ¬ diameterAtMost 2389 7 :=
  tupleObstruction 2389 4 418 791 1176 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2393 : ¬ diameterAtMost 2393 7 :=
  tupleObstruction 2393 32 148 787 1426 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2397 : ¬ diameterAtMost 2397 7 :=
  tupleObstruction 2397 48 212 703 1434 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2399 : ¬ diameterAtMost 2399 7 :=
  tupleObstruction 2399 82 158 417 1742 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2401 : ¬ diameterAtMost 2401 7 :=
  tupleObstruction 2401 22 739 793 847 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2405 : ¬ diameterAtMost 2405 7 :=
  tupleObstruction 2405 185 367 410 1443 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2407 : ¬ diameterAtMost 2407 7 :=
  tupleObstruction 2407 22 130 753 1502 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2413 : ¬ diameterAtMost 2413 7 :=
  tupleObstruction 2413 44 363 784 1222 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2419 : ¬ diameterAtMost 2419 7 :=
  tupleObstruction 2419 44 385 801 1189 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2421 : ¬ diameterAtMost 2421 7 :=
  tupleObstruction 2421 64 344 807 1206 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2423 : ¬ diameterAtMost 2423 7 :=
  tupleObstruction 2423 32 180 629 1582 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2433 : ¬ diameterAtMost 2433 7 :=
  tupleObstruction 2433 48 164 859 1362 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2437 : ¬ diameterAtMost 2437 7 :=
  tupleObstruction 2437 32 311 460 1634 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2451 : ¬ diameterAtMost 2451 7 :=
  tupleObstruction 2451 48 188 773 1442 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2463 : ¬ diameterAtMost 2463 7 :=
  tupleObstruction 2463 64 244 821 1334 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2469 : ¬ diameterAtMost 2469 7 :=
  tupleObstruction 2469 88 284 735 1362 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2483 : ¬ diameterAtMost 2483 7 :=
  tupleObstruction 2483 39 230 658 1556 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2485 : ¬ diameterAtMost 2485 7 :=
  tupleObstruction 2485 16 388 823 1258 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2491 : ¬ diameterAtMost 2491 7 :=
  tupleObstruction 2491 32 164 845 1450 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2507 : ¬ diameterAtMost 2507 7 :=
  tupleObstruction 2507 47 383 861 1216 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2515 : ¬ diameterAtMost 2515 7 :=
  tupleObstruction 2515 32 220 469 1794 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2533 : ¬ diameterAtMost 2533 7 :=
  tupleObstruction 2533 49 508 622 1354 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2545 : ¬ diameterAtMost 2545 7 :=
  tupleObstruction 2545 46 196 705 1598 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2549 : ¬ diameterAtMost 2549 7 :=
  tupleObstruction 2549 35 458 838 1218 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2561 : ¬ diameterAtMost 2561 7 :=
  tupleObstruction 2561 52 533 714 1262 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2565 : ¬ diameterAtMost 2565 7 :=
  tupleObstruction 2565 178 221 634 1532 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2623 : ¬ diameterAtMost 2623 7 :=
  tupleObstruction 2623 64 264 851 1444 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2653 : ¬ diameterAtMost 2653 7 :=
  tupleObstruction 2653 58 298 623 1674 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2687 : ¬ diameterAtMost 2687 7 :=
  tupleObstruction 2687 44 385 761 1497 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2721 : ¬ diameterAtMost 2721 7 :=
  tupleObstruction 2721 104 212 695 1710 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2753 : ¬ diameterAtMost 2753 7 :=
  tupleObstruction 2753 49 58 894 1752 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2769 : ¬ diameterAtMost 2769 7 :=
  tupleObstruction 2769 124 431 884 1330 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2785 : ¬ diameterAtMost 2785 7 :=
  tupleObstruction 2785 115 202 999 1469 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven2991 : ¬ diameterAtMost 2991 7 :=
  tupleObstruction 2991 232 308 997 1454 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven3017 : ¬ diameterAtMost 3017 7 :=
  tupleObstruction 3017 431 512 533 1541 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven3045 : ¬ diameterAtMost 3045 7 :=
  tupleObstruction 3045 502 513 547 1483 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven3083 : ¬ diameterAtMost 3083 7 :=
  tupleObstruction 3083 287 358 946 1492 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven3175 : ¬ diameterAtMost 3175 7 :=
  tupleObstruction 3175 482 592 635 1466 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven3683 : ¬ diameterAtMost 3683 7 :=
  tupleObstruction 3683 475 1058 1074 1076 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tupleDepthSeven4259 : ¬ diameterAtMost 4259 7 :=
  tupleObstruction 4259 734 757 758 2010 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586
