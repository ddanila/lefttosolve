namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem residualMask_member (n : ℕ) (totals : List ℕ)
    (bit : (directTotalsMask 24660 totals).getLsbD n = true) : n ∈ totals := by
  induction totals with
  | nil => simp [directTotalsMask] at bit
  | cons total rest ih =>
    simp only [directTotalsMask, BitVec.getLsbD_or, Bool.or_eq_true] at bit
    rcases bit with current | later
    · obtain ⟨_, _, lower, upper⟩ := (intervalMask_bit _ _ _ _).mp current
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih later))

private def residualPart0 : List ℕ := [1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188]

private theorem residualPart0_sound (n : ℕ) (member : n ∈ residualPart0) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1181
  · exact tupleDepthSeven1182
  · exact tupleDepthSeven1183
  · exact tupleDepthSeven1184
  · exact tupleDepthSeven1185
  · exact tupleDepthSeven1186
  · exact tupleDepthSeven1187
  · exact tupleDepthSeven1188

private def residualPart1 : List ℕ := [1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204]

private theorem residualPart1_sound (n : ℕ) (member : n ∈ residualPart1) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1189
  · exact tupleDepthSeven1190
  · exact tupleDepthSeven1191
  · exact tupleDepthSeven1192
  · exact tupleDepthSeven1193
  · exact tupleDepthSeven1194
  · exact tupleDepthSeven1195
  · exact tupleDepthSeven1196
  · exact tupleDepthSeven1197
  · exact tupleDepthSeven1198
  · exact tupleDepthSeven1199
  · exact tupleDepthSeven1200
  · exact tupleDepthSeven1201
  · exact tupleDepthSeven1202
  · exact tupleDepthSeven1203
  · exact tupleDepthSeven1204

private def residualPart2 : List ℕ := [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220]

private theorem residualPart2_sound (n : ℕ) (member : n ∈ residualPart2) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1205
  · exact tupleDepthSeven1206
  · exact tupleDepthSeven1207
  · exact tupleDepthSeven1208
  · exact tupleDepthSeven1209
  · exact tupleDepthSeven1210
  · exact tupleDepthSeven1211
  · exact tupleDepthSeven1212
  · exact tupleDepthSeven1213
  · exact tupleDepthSeven1214
  · exact tupleDepthSeven1215
  · exact tupleDepthSeven1216
  · exact tupleDepthSeven1217
  · exact tupleDepthSeven1218
  · exact tupleDepthSeven1219
  · exact tupleDepthSeven1220

private def residualPart3 : List ℕ := [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236]

private theorem residualPart3_sound (n : ℕ) (member : n ∈ residualPart3) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1221
  · exact tupleDepthSeven1222
  · exact tupleDepthSeven1223
  · exact tupleDepthSeven1224
  · exact tupleDepthSeven1225
  · exact tupleDepthSeven1226
  · exact tupleDepthSeven1227
  · exact tupleDepthSeven1228
  · exact tupleDepthSeven1229
  · exact tupleDepthSeven1230
  · exact tupleDepthSeven1231
  · exact tupleDepthSeven1232
  · exact tupleDepthSeven1233
  · exact tupleDepthSeven1234
  · exact tupleDepthSeven1235
  · exact tupleDepthSeven1236

private def residualPart4 : List ℕ := [1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252]

private theorem residualPart4_sound (n : ℕ) (member : n ∈ residualPart4) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1237
  · exact tupleDepthSeven1238
  · exact tupleDepthSeven1239
  · exact tupleDepthSeven1240
  · exact tupleDepthSeven1241
  · exact tupleDepthSeven1242
  · exact tupleDepthSeven1243
  · exact tupleDepthSeven1244
  · exact tupleDepthSeven1245
  · exact tupleDepthSeven1246
  · exact tupleDepthSeven1247
  · exact tupleDepthSeven1248
  · exact tupleDepthSeven1249
  · exact tupleDepthSeven1250
  · exact tupleDepthSeven1251
  · exact tupleDepthSeven1252

private def residualPart5 : List ℕ := [1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268]

private theorem residualPart5_sound (n : ℕ) (member : n ∈ residualPart5) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1253
  · exact tupleDepthSeven1254
  · exact tupleDepthSeven1255
  · exact tupleDepthSeven1256
  · exact tupleDepthSeven1257
  · exact tupleDepthSeven1258
  · exact tupleDepthSeven1259
  · exact tupleDepthSeven1260
  · exact tupleDepthSeven1261
  · exact tupleDepthSeven1262
  · exact tupleDepthSeven1263
  · exact tupleDepthSeven1264
  · exact tupleDepthSeven1265
  · exact tupleDepthSeven1266
  · exact tupleDepthSeven1267
  · exact tupleDepthSeven1268

private def residualPart6 : List ℕ := [1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284]

private theorem residualPart6_sound (n : ℕ) (member : n ∈ residualPart6) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1269
  · exact tupleDepthSeven1270
  · exact tupleDepthSeven1271
  · exact tupleDepthSeven1272
  · exact tupleDepthSeven1273
  · exact tupleDepthSeven1274
  · exact tupleDepthSeven1275
  · exact tupleDepthSeven1276
  · exact tupleDepthSeven1277
  · exact tupleDepthSeven1278
  · exact tupleDepthSeven1279
  · exact tupleDepthSeven1280
  · exact tupleDepthSeven1281
  · exact tupleDepthSeven1282
  · exact tupleDepthSeven1283
  · exact tupleDepthSeven1284

private def residualPart7 : List ℕ := [1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301]

private theorem residualPart7_sound (n : ℕ) (member : n ∈ residualPart7) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1285
  · exact tupleDepthSeven1286
  · exact tupleDepthSeven1287
  · exact tupleDepthSeven1288
  · exact tupleDepthSeven1289
  · exact tupleDepthSeven1290
  · exact tupleDepthSeven1291
  · exact tupleDepthSeven1292
  · exact tupleDepthSeven1294
  · exact tupleDepthSeven1295
  · exact tupleDepthSeven1296
  · exact tupleDepthSeven1297
  · exact tupleDepthSeven1298
  · exact tupleDepthSeven1299
  · exact tupleDepthSeven1300
  · exact tupleDepthSeven1301

private def residualPart8 : List ℕ := [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316, 1317]

private theorem residualPart8_sound (n : ℕ) (member : n ∈ residualPart8) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart8, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1302
  · exact tupleDepthSeven1303
  · exact tupleDepthSeven1304
  · exact tupleDepthSeven1305
  · exact tupleDepthSeven1306
  · exact tupleDepthSeven1307
  · exact tupleDepthSeven1308
  · exact tupleDepthSeven1309
  · exact tupleDepthSeven1310
  · exact tupleDepthSeven1311
  · exact tupleDepthSeven1312
  · exact tupleDepthSeven1313
  · exact tupleDepthSeven1314
  · exact tupleDepthSeven1315
  · exact tupleDepthSeven1316
  · exact tupleDepthSeven1317

private def residualPart9 : List ℕ := [1318, 1319, 1320, 1321, 1322, 1323, 1324, 1326, 1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334]

private theorem residualPart9_sound (n : ℕ) (member : n ∈ residualPart9) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart9, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1318
  · exact tupleDepthSeven1319
  · exact tupleDepthSeven1320
  · exact tupleDepthSeven1321
  · exact tupleDepthSeven1322
  · exact tupleDepthSeven1323
  · exact tupleDepthSeven1324
  · exact tupleDepthSeven1326
  · exact tupleDepthSeven1327
  · exact tupleDepthSeven1328
  · exact tupleDepthSeven1329
  · exact tupleDepthSeven1330
  · exact tupleDepthSeven1331
  · exact tupleDepthSeven1332
  · exact tupleDepthSeven1333
  · exact tupleDepthSeven1334

private def residualPart10 : List ℕ := [1335, 1336, 1337, 1338, 1339, 1340, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351]

private theorem residualPart10_sound (n : ℕ) (member : n ∈ residualPart10) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart10, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1335
  · exact tupleDepthSeven1336
  · exact tupleDepthSeven1337
  · exact tupleDepthSeven1338
  · exact tupleDepthSeven1339
  · exact tupleDepthSeven1340
  · exact tupleDepthSeven1342
  · exact tupleDepthSeven1343
  · exact tupleDepthSeven1344
  · exact tupleDepthSeven1345
  · exact tupleDepthSeven1346
  · exact tupleDepthSeven1347
  · exact tupleDepthSeven1348
  · exact tupleDepthSeven1349
  · exact tupleDepthSeven1350
  · exact tupleDepthSeven1351

private def residualPart11 : List ℕ := [1352, 1353, 1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367]

private theorem residualPart11_sound (n : ℕ) (member : n ∈ residualPart11) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart11, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1352
  · exact tupleDepthSeven1353
  · exact tupleDepthSeven1354
  · exact tupleDepthSeven1355
  · exact tupleDepthSeven1356
  · exact tupleDepthSeven1357
  · exact tupleDepthSeven1358
  · exact tupleDepthSeven1359
  · exact tupleDepthSeven1360
  · exact tupleDepthSeven1361
  · exact tupleDepthSeven1362
  · exact tupleDepthSeven1363
  · exact tupleDepthSeven1364
  · exact tupleDepthSeven1365
  · exact tupleDepthSeven1366
  · exact tupleDepthSeven1367

private def residualPart12 : List ℕ := [1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383]

private theorem residualPart12_sound (n : ℕ) (member : n ∈ residualPart12) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart12, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1368
  · exact tupleDepthSeven1369
  · exact tupleDepthSeven1370
  · exact tupleDepthSeven1371
  · exact tupleDepthSeven1372
  · exact tupleDepthSeven1373
  · exact tupleDepthSeven1374
  · exact tupleDepthSeven1375
  · exact tupleDepthSeven1376
  · exact tupleDepthSeven1377
  · exact tupleDepthSeven1378
  · exact tupleDepthSeven1379
  · exact tupleDepthSeven1380
  · exact tupleDepthSeven1381
  · exact tupleDepthSeven1382
  · exact tupleDepthSeven1383

private def residualPart13 : List ℕ := [1384, 1385, 1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399]

private theorem residualPart13_sound (n : ℕ) (member : n ∈ residualPart13) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart13, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1384
  · exact tupleDepthSeven1385
  · exact tupleDepthSeven1386
  · exact tupleDepthSeven1387
  · exact tupleDepthSeven1388
  · exact tupleDepthSeven1389
  · exact tupleDepthSeven1390
  · exact tupleDepthSeven1391
  · exact tupleDepthSeven1392
  · exact tupleDepthSeven1393
  · exact tupleDepthSeven1394
  · exact tupleDepthSeven1395
  · exact tupleDepthSeven1396
  · exact tupleDepthSeven1397
  · exact tupleDepthSeven1398
  · exact tupleDepthSeven1399

private def residualPart14 : List ℕ := [1400, 1401, 1402, 1403, 1404, 1405, 1406, 1407, 1408, 1410, 1411, 1412, 1413, 1414, 1415, 1416]

private theorem residualPart14_sound (n : ℕ) (member : n ∈ residualPart14) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart14, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1400
  · exact tupleDepthSeven1401
  · exact tupleDepthSeven1402
  · exact tupleDepthSeven1403
  · exact tupleDepthSeven1404
  · exact tupleDepthSeven1405
  · exact tupleDepthSeven1406
  · exact tupleDepthSeven1407
  · exact tupleDepthSeven1408
  · exact tupleDepthSeven1410
  · exact tupleDepthSeven1411
  · exact tupleDepthSeven1412
  · exact tupleDepthSeven1413
  · exact tupleDepthSeven1414
  · exact tupleDepthSeven1415
  · exact tupleDepthSeven1416

private def residualPart15 : List ℕ := [1417, 1418, 1419, 1420, 1422, 1423, 1424, 1425, 1426, 1427, 1428, 1430, 1431, 1432, 1433, 1434]

private theorem residualPart15_sound (n : ℕ) (member : n ∈ residualPart15) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart15, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1417
  · exact tupleDepthSeven1418
  · exact tupleDepthSeven1419
  · exact tupleDepthSeven1420
  · exact tupleDepthSeven1422
  · exact tupleDepthSeven1423
  · exact tupleDepthSeven1424
  · exact tupleDepthSeven1425
  · exact tupleDepthSeven1426
  · exact tupleDepthSeven1427
  · exact tupleDepthSeven1428
  · exact tupleDepthSeven1430
  · exact tupleDepthSeven1431
  · exact tupleDepthSeven1432
  · exact tupleDepthSeven1433
  · exact tupleDepthSeven1434

private def residualPart16 : List ℕ := [1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450]

private theorem residualPart16_sound (n : ℕ) (member : n ∈ residualPart16) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart16, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1435
  · exact tupleDepthSeven1436
  · exact tupleDepthSeven1437
  · exact tupleDepthSeven1438
  · exact tupleDepthSeven1439
  · exact tupleDepthSeven1440
  · exact tupleDepthSeven1441
  · exact tupleDepthSeven1442
  · exact tupleDepthSeven1443
  · exact tupleDepthSeven1444
  · exact tupleDepthSeven1445
  · exact tupleDepthSeven1446
  · exact tupleDepthSeven1447
  · exact tupleDepthSeven1448
  · exact tupleDepthSeven1449
  · exact tupleDepthSeven1450

private def residualPart17 : List ℕ := [1451, 1452, 1454, 1456, 1458, 1459, 1460, 1461, 1462, 1464, 1465, 1466, 1467, 1468, 1469, 1470]

private theorem residualPart17_sound (n : ℕ) (member : n ∈ residualPart17) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart17, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1451
  · exact tupleDepthSeven1452
  · exact tupleDepthSeven1454
  · exact tupleDepthSeven1456
  · exact tupleDepthSeven1458
  · exact tupleDepthSeven1459
  · exact tupleDepthSeven1460
  · exact tupleDepthSeven1461
  · exact tupleDepthSeven1462
  · exact tupleDepthSeven1464
  · exact tupleDepthSeven1465
  · exact tupleDepthSeven1466
  · exact tupleDepthSeven1467
  · exact tupleDepthSeven1468
  · exact tupleDepthSeven1469
  · exact tupleDepthSeven1470

private def residualPart18 : List ℕ := [1471, 1472, 1474, 1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1484, 1486, 1487, 1488, 1490]

private theorem residualPart18_sound (n : ℕ) (member : n ∈ residualPart18) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart18, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1471
  · exact tupleDepthSeven1472
  · exact tupleDepthSeven1474
  · exact tupleDepthSeven1475
  · exact tupleDepthSeven1476
  · exact tupleDepthSeven1477
  · exact tupleDepthSeven1478
  · exact tupleDepthSeven1479
  · exact tupleDepthSeven1480
  · exact tupleDepthSeven1481
  · exact tupleDepthSeven1482
  · exact tupleDepthSeven1484
  · exact tupleDepthSeven1486
  · exact tupleDepthSeven1487
  · exact tupleDepthSeven1488
  · exact tupleDepthSeven1490

private def residualPart19 : List ℕ := [1492, 1493, 1494, 1495, 1496, 1497, 1498, 1500, 1502, 1503, 1504, 1505, 1506, 1508, 1509, 1510]

private theorem residualPart19_sound (n : ℕ) (member : n ∈ residualPart19) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart19, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1492
  · exact tupleDepthSeven1493
  · exact tupleDepthSeven1494
  · exact tupleDepthSeven1495
  · exact tupleDepthSeven1496
  · exact tupleDepthSeven1497
  · exact tupleDepthSeven1498
  · exact tupleDepthSeven1500
  · exact tupleDepthSeven1502
  · exact tupleDepthSeven1503
  · exact tupleDepthSeven1504
  · exact tupleDepthSeven1505
  · exact tupleDepthSeven1506
  · exact tupleDepthSeven1508
  · exact tupleDepthSeven1509
  · exact tupleDepthSeven1510

private def residualPart20 : List ℕ := [1511, 1512, 1514, 1515, 1516, 1518, 1519, 1520, 1521, 1522, 1524, 1525, 1526, 1528, 1529, 1530]

private theorem residualPart20_sound (n : ℕ) (member : n ∈ residualPart20) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart20, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1511
  · exact tupleDepthSeven1512
  · exact tupleDepthSeven1514
  · exact tupleDepthSeven1515
  · exact tupleDepthSeven1516
  · exact tupleDepthSeven1518
  · exact tupleDepthSeven1519
  · exact tupleDepthSeven1520
  · exact tupleDepthSeven1521
  · exact tupleDepthSeven1522
  · exact tupleDepthSeven1524
  · exact tupleDepthSeven1525
  · exact tupleDepthSeven1526
  · exact tupleDepthSeven1528
  · exact tupleDepthSeven1529
  · exact tupleDepthSeven1530

private def residualPart21 : List ℕ := [1532, 1533, 1534, 1536, 1538, 1540, 1541, 1542, 1544, 1546, 1548, 1550, 1551, 1552, 1554, 1556]

private theorem residualPart21_sound (n : ℕ) (member : n ∈ residualPart21) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart21, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1532
  · exact tupleDepthSeven1533
  · exact tupleDepthSeven1534
  · exact tupleDepthSeven1536
  · exact tupleDepthSeven1538
  · exact tupleDepthSeven1540
  · exact tupleDepthSeven1541
  · exact tupleDepthSeven1542
  · exact tupleDepthSeven1544
  · exact tupleDepthSeven1546
  · exact tupleDepthSeven1548
  · exact tupleDepthSeven1550
  · exact tupleDepthSeven1551
  · exact tupleDepthSeven1552
  · exact tupleDepthSeven1554
  · exact tupleDepthSeven1556

private def residualPart22 : List ℕ := [1557, 1558, 1560, 1561, 1562, 1564, 1565, 1566, 1568, 1571, 1572, 1573, 1574, 1576, 1578, 1579]

private theorem residualPart22_sound (n : ℕ) (member : n ∈ residualPart22) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart22, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1557
  · exact tupleDepthSeven1558
  · exact tupleDepthSeven1560
  · exact tupleDepthSeven1561
  · exact tupleDepthSeven1562
  · exact tupleDepthSeven1564
  · exact tupleDepthSeven1565
  · exact tupleDepthSeven1566
  · exact tupleDepthSeven1568
  · exact tupleDepthSeven1571
  · exact tupleDepthSeven1572
  · exact tupleDepthSeven1573
  · exact tupleDepthSeven1574
  · exact tupleDepthSeven1576
  · exact tupleDepthSeven1578
  · exact tupleDepthSeven1579

private def residualPart23 : List ℕ := [1580, 1581, 1582, 1583, 1584, 1585, 1586, 1588, 1590, 1592, 1593, 1594, 1595, 1596, 1597, 1598]

private theorem residualPart23_sound (n : ℕ) (member : n ∈ residualPart23) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart23, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1580
  · exact tupleDepthSeven1581
  · exact tupleDepthSeven1582
  · exact tupleDepthSeven1583
  · exact tupleDepthSeven1584
  · exact tupleDepthSeven1585
  · exact tupleDepthSeven1586
  · exact tupleDepthSeven1588
  · exact tupleDepthSeven1590
  · exact tupleDepthSeven1592
  · exact tupleDepthSeven1593
  · exact tupleDepthSeven1594
  · exact tupleDepthSeven1595
  · exact tupleDepthSeven1596
  · exact tupleDepthSeven1597
  · exact tupleDepthSeven1598

private def residualPart24 : List ℕ := [1599, 1600, 1602, 1603, 1604, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1614, 1615, 1616, 1618]

private theorem residualPart24_sound (n : ℕ) (member : n ∈ residualPart24) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart24, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1599
  · exact tupleDepthSeven1600
  · exact tupleDepthSeven1602
  · exact tupleDepthSeven1603
  · exact tupleDepthSeven1604
  · exact tupleDepthSeven1606
  · exact tupleDepthSeven1607
  · exact tupleDepthSeven1608
  · exact tupleDepthSeven1609
  · exact tupleDepthSeven1610
  · exact tupleDepthSeven1611
  · exact tupleDepthSeven1612
  · exact tupleDepthSeven1614
  · exact tupleDepthSeven1615
  · exact tupleDepthSeven1616
  · exact tupleDepthSeven1618

private def residualPart25 : List ℕ := [1620, 1622, 1624, 1625, 1626, 1627, 1628, 1630, 1632, 1633, 1635, 1636, 1638, 1640, 1641, 1642]

private theorem residualPart25_sound (n : ℕ) (member : n ∈ residualPart25) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart25, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1620
  · exact tupleDepthSeven1622
  · exact tupleDepthSeven1624
  · exact tupleDepthSeven1625
  · exact tupleDepthSeven1626
  · exact tupleDepthSeven1627
  · exact tupleDepthSeven1628
  · exact tupleDepthSeven1630
  · exact tupleDepthSeven1632
  · exact tupleDepthSeven1633
  · exact tupleDepthSeven1635
  · exact tupleDepthSeven1636
  · exact tupleDepthSeven1638
  · exact tupleDepthSeven1640
  · exact tupleDepthSeven1641
  · exact tupleDepthSeven1642

private def residualPart26 : List ℕ := [1643, 1644, 1645, 1646, 1647, 1648, 1650, 1652, 1653, 1656, 1657, 1658, 1659, 1660, 1661, 1662]

private theorem residualPart26_sound (n : ℕ) (member : n ∈ residualPart26) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart26, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1643
  · exact tupleDepthSeven1644
  · exact tupleDepthSeven1645
  · exact tupleDepthSeven1646
  · exact tupleDepthSeven1647
  · exact tupleDepthSeven1648
  · exact tupleDepthSeven1650
  · exact tupleDepthSeven1652
  · exact tupleDepthSeven1653
  · exact tupleDepthSeven1656
  · exact tupleDepthSeven1657
  · exact tupleDepthSeven1658
  · exact tupleDepthSeven1659
  · exact tupleDepthSeven1660
  · exact tupleDepthSeven1661
  · exact tupleDepthSeven1662

private def residualPart27 : List ℕ := [1663, 1664, 1665, 1666, 1667, 1668, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680]

private theorem residualPart27_sound (n : ℕ) (member : n ∈ residualPart27) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart27, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1663
  · exact tupleDepthSeven1664
  · exact tupleDepthSeven1665
  · exact tupleDepthSeven1666
  · exact tupleDepthSeven1667
  · exact tupleDepthSeven1668
  · exact tupleDepthSeven1671
  · exact tupleDepthSeven1672
  · exact tupleDepthSeven1673
  · exact tupleDepthSeven1674
  · exact tupleDepthSeven1675
  · exact tupleDepthSeven1676
  · exact tupleDepthSeven1677
  · exact tupleDepthSeven1678
  · exact tupleDepthSeven1679
  · exact tupleDepthSeven1680

private def residualPart28 : List ℕ := [1681, 1682, 1683, 1684, 1686, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698]

private theorem residualPart28_sound (n : ℕ) (member : n ∈ residualPart28) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart28, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1681
  · exact tupleDepthSeven1682
  · exact tupleDepthSeven1683
  · exact tupleDepthSeven1684
  · exact tupleDepthSeven1686
  · exact tupleDepthSeven1688
  · exact tupleDepthSeven1689
  · exact tupleDepthSeven1690
  · exact tupleDepthSeven1691
  · exact tupleDepthSeven1692
  · exact tupleDepthSeven1693
  · exact tupleDepthSeven1694
  · exact tupleDepthSeven1695
  · exact tupleDepthSeven1696
  · exact tupleDepthSeven1697
  · exact tupleDepthSeven1698

private def residualPart29 : List ℕ := [1699, 1700, 1702, 1703, 1704, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1714, 1716, 1717, 1718]

private theorem residualPart29_sound (n : ℕ) (member : n ∈ residualPart29) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart29, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1699
  · exact tupleDepthSeven1700
  · exact tupleDepthSeven1702
  · exact tupleDepthSeven1703
  · exact tupleDepthSeven1704
  · exact tupleDepthSeven1706
  · exact tupleDepthSeven1707
  · exact tupleDepthSeven1708
  · exact tupleDepthSeven1709
  · exact tupleDepthSeven1710
  · exact tupleDepthSeven1711
  · exact tupleDepthSeven1712
  · exact tupleDepthSeven1714
  · exact tupleDepthSeven1716
  · exact tupleDepthSeven1717
  · exact tupleDepthSeven1718

private def residualPart30 : List ℕ := [1719, 1720, 1722, 1723, 1724, 1726, 1727, 1728, 1732, 1733, 1734, 1735, 1736, 1738, 1739, 1740]

private theorem residualPart30_sound (n : ℕ) (member : n ∈ residualPart30) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart30, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1719
  · exact tupleDepthSeven1720
  · exact tupleDepthSeven1722
  · exact tupleDepthSeven1723
  · exact tupleDepthSeven1724
  · exact tupleDepthSeven1726
  · exact tupleDepthSeven1727
  · exact tupleDepthSeven1728
  · exact tupleDepthSeven1732
  · exact tupleDepthSeven1733
  · exact tupleDepthSeven1734
  · exact tupleDepthSeven1735
  · exact tupleDepthSeven1736
  · exact tupleDepthSeven1738
  · exact tupleDepthSeven1739
  · exact tupleDepthSeven1740

private def residualPart31 : List ℕ := [1741, 1742, 1743, 1744, 1745, 1748, 1749, 1750, 1752, 1754, 1755, 1756, 1760, 1762, 1763, 1764]

private theorem residualPart31_sound (n : ℕ) (member : n ∈ residualPart31) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart31, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1741
  · exact tupleDepthSeven1742
  · exact tupleDepthSeven1743
  · exact tupleDepthSeven1744
  · exact tupleDepthSeven1745
  · exact tupleDepthSeven1748
  · exact tupleDepthSeven1749
  · exact tupleDepthSeven1750
  · exact tupleDepthSeven1752
  · exact tupleDepthSeven1754
  · exact tupleDepthSeven1755
  · exact tupleDepthSeven1756
  · exact tupleDepthSeven1760
  · exact tupleDepthSeven1762
  · exact tupleDepthSeven1763
  · exact tupleDepthSeven1764

private def residualPart32 : List ℕ := [1765, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1776, 1780, 1781, 1782, 1784, 1785, 1786, 1787]

private theorem residualPart32_sound (n : ℕ) (member : n ∈ residualPart32) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart32, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1765
  · exact tupleDepthSeven1768
  · exact tupleDepthSeven1769
  · exact tupleDepthSeven1770
  · exact tupleDepthSeven1771
  · exact tupleDepthSeven1772
  · exact tupleDepthSeven1773
  · exact tupleDepthSeven1774
  · exact tupleDepthSeven1776
  · exact tupleDepthSeven1780
  · exact tupleDepthSeven1781
  · exact tupleDepthSeven1782
  · exact tupleDepthSeven1784
  · exact tupleDepthSeven1785
  · exact tupleDepthSeven1786
  · exact tupleDepthSeven1787

private def residualPart33 : List ℕ := [1788, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1798, 1800, 1802, 1803, 1804, 1805, 1806, 1808]

private theorem residualPart33_sound (n : ℕ) (member : n ∈ residualPart33) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart33, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1788
  · exact tupleDepthSeven1790
  · exact tupleDepthSeven1791
  · exact tupleDepthSeven1792
  · exact tupleDepthSeven1793
  · exact tupleDepthSeven1794
  · exact tupleDepthSeven1795
  · exact tupleDepthSeven1796
  · exact tupleDepthSeven1798
  · exact tupleDepthSeven1800
  · exact tupleDepthSeven1802
  · exact tupleDepthSeven1803
  · exact tupleDepthSeven1804
  · exact tupleDepthSeven1805
  · exact tupleDepthSeven1806
  · exact tupleDepthSeven1808

private def residualPart34 : List ℕ := [1810, 1811, 1812, 1814, 1816, 1819, 1820, 1823, 1824, 1826, 1827, 1828, 1829, 1830, 1831, 1832]

private theorem residualPart34_sound (n : ℕ) (member : n ∈ residualPart34) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart34, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1810
  · exact tupleDepthSeven1811
  · exact tupleDepthSeven1812
  · exact tupleDepthSeven1814
  · exact tupleDepthSeven1816
  · exact tupleDepthSeven1819
  · exact tupleDepthSeven1820
  · exact tupleDepthSeven1823
  · exact tupleDepthSeven1824
  · exact tupleDepthSeven1826
  · exact tupleDepthSeven1827
  · exact tupleDepthSeven1828
  · exact tupleDepthSeven1829
  · exact tupleDepthSeven1830
  · exact tupleDepthSeven1831
  · exact tupleDepthSeven1832

private def residualPart35 : List ℕ := [1833, 1835, 1838, 1839, 1840, 1843, 1844, 1846, 1847, 1848, 1849, 1851, 1852, 1854, 1855, 1856]

private theorem residualPart35_sound (n : ℕ) (member : n ∈ residualPart35) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart35, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1833
  · exact tupleDepthSeven1835
  · exact tupleDepthSeven1838
  · exact tupleDepthSeven1839
  · exact tupleDepthSeven1840
  · exact tupleDepthSeven1843
  · exact tupleDepthSeven1844
  · exact tupleDepthSeven1846
  · exact tupleDepthSeven1847
  · exact tupleDepthSeven1848
  · exact tupleDepthSeven1849
  · exact tupleDepthSeven1851
  · exact tupleDepthSeven1852
  · exact tupleDepthSeven1854
  · exact tupleDepthSeven1855
  · exact tupleDepthSeven1856

private def residualPart36 : List ℕ := [1858, 1859, 1860, 1862, 1864, 1865, 1866, 1867, 1868, 1870, 1872, 1874, 1875, 1876, 1877, 1878]

private theorem residualPart36_sound (n : ℕ) (member : n ∈ residualPart36) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart36, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1858
  · exact tupleDepthSeven1859
  · exact tupleDepthSeven1860
  · exact tupleDepthSeven1862
  · exact tupleDepthSeven1864
  · exact tupleDepthSeven1865
  · exact tupleDepthSeven1866
  · exact tupleDepthSeven1867
  · exact tupleDepthSeven1868
  · exact tupleDepthSeven1870
  · exact tupleDepthSeven1872
  · exact tupleDepthSeven1874
  · exact tupleDepthSeven1875
  · exact tupleDepthSeven1876
  · exact tupleDepthSeven1877
  · exact tupleDepthSeven1878

private def residualPart37 : List ℕ := [1880, 1883, 1884, 1886, 1888, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900]

private theorem residualPart37_sound (n : ℕ) (member : n ∈ residualPart37) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart37, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1880
  · exact tupleDepthSeven1883
  · exact tupleDepthSeven1884
  · exact tupleDepthSeven1886
  · exact tupleDepthSeven1888
  · exact tupleDepthSeven1890
  · exact tupleDepthSeven1891
  · exact tupleDepthSeven1892
  · exact tupleDepthSeven1893
  · exact tupleDepthSeven1894
  · exact tupleDepthSeven1895
  · exact tupleDepthSeven1896
  · exact tupleDepthSeven1897
  · exact tupleDepthSeven1898
  · exact tupleDepthSeven1899
  · exact tupleDepthSeven1900

private def residualPart38 : List ℕ := [1902, 1904, 1905, 1906, 1907, 1908, 1910, 1911, 1913, 1914, 1915, 1916, 1918, 1920, 1922, 1924]

private theorem residualPart38_sound (n : ℕ) (member : n ∈ residualPart38) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart38, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1902
  · exact tupleDepthSeven1904
  · exact tupleDepthSeven1905
  · exact tupleDepthSeven1906
  · exact tupleDepthSeven1907
  · exact tupleDepthSeven1908
  · exact tupleDepthSeven1910
  · exact tupleDepthSeven1911
  · exact tupleDepthSeven1913
  · exact tupleDepthSeven1914
  · exact tupleDepthSeven1915
  · exact tupleDepthSeven1916
  · exact tupleDepthSeven1918
  · exact tupleDepthSeven1920
  · exact tupleDepthSeven1922
  · exact tupleDepthSeven1924

private def residualPart39 : List ℕ := [1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1941, 1942, 1943, 1944, 1946, 1947, 1948, 1950]

private theorem residualPart39_sound (n : ℕ) (member : n ∈ residualPart39) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart39, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1926
  · exact tupleDepthSeven1928
  · exact tupleDepthSeven1930
  · exact tupleDepthSeven1932
  · exact tupleDepthSeven1934
  · exact tupleDepthSeven1936
  · exact tupleDepthSeven1938
  · exact tupleDepthSeven1940
  · exact tupleDepthSeven1941
  · exact tupleDepthSeven1942
  · exact tupleDepthSeven1943
  · exact tupleDepthSeven1944
  · exact tupleDepthSeven1946
  · exact tupleDepthSeven1947
  · exact tupleDepthSeven1948
  · exact tupleDepthSeven1950

private def residualPart40 : List ℕ := [1951, 1952, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1968, 1970, 1972]

private theorem residualPart40_sound (n : ℕ) (member : n ∈ residualPart40) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart40, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1951
  · exact tupleDepthSeven1952
  · exact tupleDepthSeven1954
  · exact tupleDepthSeven1955
  · exact tupleDepthSeven1956
  · exact tupleDepthSeven1957
  · exact tupleDepthSeven1958
  · exact tupleDepthSeven1959
  · exact tupleDepthSeven1960
  · exact tupleDepthSeven1961
  · exact tupleDepthSeven1962
  · exact tupleDepthSeven1963
  · exact tupleDepthSeven1964
  · exact tupleDepthSeven1968
  · exact tupleDepthSeven1970
  · exact tupleDepthSeven1972

private def residualPart41 : List ℕ := [1974, 1975, 1976, 1979, 1980, 1982, 1984, 1986, 1988, 1989, 1990, 1992, 1993, 1994, 1995, 1996]

private theorem residualPart41_sound (n : ℕ) (member : n ∈ residualPart41) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart41, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1974
  · exact tupleDepthSeven1975
  · exact tupleDepthSeven1976
  · exact tupleDepthSeven1979
  · exact tupleDepthSeven1980
  · exact tupleDepthSeven1982
  · exact tupleDepthSeven1984
  · exact tupleDepthSeven1986
  · exact tupleDepthSeven1988
  · exact tupleDepthSeven1989
  · exact tupleDepthSeven1990
  · exact tupleDepthSeven1992
  · exact tupleDepthSeven1993
  · exact tupleDepthSeven1994
  · exact tupleDepthSeven1995
  · exact tupleDepthSeven1996

private def residualPart42 : List ℕ := [1997, 1998, 2000, 2002, 2003, 2004, 2006, 2008, 2009, 2010, 2011, 2012, 2013, 2016, 2018, 2019]

private theorem residualPart42_sound (n : ℕ) (member : n ∈ residualPart42) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart42, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven1997
  · exact tupleDepthSeven1998
  · exact tupleDepthSeven2000
  · exact tupleDepthSeven2002
  · exact tupleDepthSeven2003
  · exact tupleDepthSeven2004
  · exact tupleDepthSeven2006
  · exact tupleDepthSeven2008
  · exact tupleDepthSeven2009
  · exact tupleDepthSeven2010
  · exact tupleDepthSeven2011
  · exact tupleDepthSeven2012
  · exact tupleDepthSeven2013
  · exact tupleDepthSeven2016
  · exact tupleDepthSeven2018
  · exact tupleDepthSeven2019

private def residualPart43 : List ℕ := [2020, 2021, 2023, 2024, 2026, 2027, 2028, 2029, 2032, 2033, 2034, 2036, 2038, 2039, 2040, 2042]

private theorem residualPart43_sound (n : ℕ) (member : n ∈ residualPart43) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart43, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2020
  · exact tupleDepthSeven2021
  · exact tupleDepthSeven2023
  · exact tupleDepthSeven2024
  · exact tupleDepthSeven2026
  · exact tupleDepthSeven2027
  · exact tupleDepthSeven2028
  · exact tupleDepthSeven2029
  · exact tupleDepthSeven2032
  · exact tupleDepthSeven2033
  · exact tupleDepthSeven2034
  · exact tupleDepthSeven2036
  · exact tupleDepthSeven2038
  · exact tupleDepthSeven2039
  · exact tupleDepthSeven2040
  · exact tupleDepthSeven2042

private def residualPart44 : List ℕ := [2043, 2044, 2046, 2048, 2050, 2051, 2052, 2054, 2055, 2056, 2057, 2059, 2060, 2062, 2063, 2064]

private theorem residualPart44_sound (n : ℕ) (member : n ∈ residualPart44) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart44, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2043
  · exact tupleDepthSeven2044
  · exact tupleDepthSeven2046
  · exact tupleDepthSeven2048
  · exact tupleDepthSeven2050
  · exact tupleDepthSeven2051
  · exact tupleDepthSeven2052
  · exact tupleDepthSeven2054
  · exact tupleDepthSeven2055
  · exact tupleDepthSeven2056
  · exact tupleDepthSeven2057
  · exact tupleDepthSeven2059
  · exact tupleDepthSeven2060
  · exact tupleDepthSeven2062
  · exact tupleDepthSeven2063
  · exact tupleDepthSeven2064

private def residualPart45 : List ℕ := [2067, 2068, 2070, 2071, 2072, 2074, 2075, 2076, 2080, 2082, 2083, 2084, 2086, 2087, 2088, 2089]

private theorem residualPart45_sound (n : ℕ) (member : n ∈ residualPart45) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart45, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2067
  · exact tupleDepthSeven2068
  · exact tupleDepthSeven2070
  · exact tupleDepthSeven2071
  · exact tupleDepthSeven2072
  · exact tupleDepthSeven2074
  · exact tupleDepthSeven2075
  · exact tupleDepthSeven2076
  · exact tupleDepthSeven2080
  · exact tupleDepthSeven2082
  · exact tupleDepthSeven2083
  · exact tupleDepthSeven2084
  · exact tupleDepthSeven2086
  · exact tupleDepthSeven2087
  · exact tupleDepthSeven2088
  · exact tupleDepthSeven2089

private def residualPart46 : List ℕ := [2090, 2091, 2092, 2094, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2104, 2108, 2110, 2112, 2113]

private theorem residualPart46_sound (n : ℕ) (member : n ∈ residualPart46) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart46, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2090
  · exact tupleDepthSeven2091
  · exact tupleDepthSeven2092
  · exact tupleDepthSeven2094
  · exact tupleDepthSeven2096
  · exact tupleDepthSeven2097
  · exact tupleDepthSeven2098
  · exact tupleDepthSeven2099
  · exact tupleDepthSeven2100
  · exact tupleDepthSeven2101
  · exact tupleDepthSeven2102
  · exact tupleDepthSeven2104
  · exact tupleDepthSeven2108
  · exact tupleDepthSeven2110
  · exact tupleDepthSeven2112
  · exact tupleDepthSeven2113

private def residualPart47 : List ℕ := [2114, 2116, 2117, 2118, 2121, 2124, 2126, 2128, 2129, 2130, 2132, 2133, 2134, 2135, 2136, 2137]

private theorem residualPart47_sound (n : ℕ) (member : n ∈ residualPart47) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart47, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2114
  · exact tupleDepthSeven2116
  · exact tupleDepthSeven2117
  · exact tupleDepthSeven2118
  · exact tupleDepthSeven2121
  · exact tupleDepthSeven2124
  · exact tupleDepthSeven2126
  · exact tupleDepthSeven2128
  · exact tupleDepthSeven2129
  · exact tupleDepthSeven2130
  · exact tupleDepthSeven2132
  · exact tupleDepthSeven2133
  · exact tupleDepthSeven2134
  · exact tupleDepthSeven2135
  · exact tupleDepthSeven2136
  · exact tupleDepthSeven2137

private def residualPart48 : List ℕ := [2138, 2140, 2144, 2145, 2147, 2148, 2149, 2150, 2151, 2152, 2156, 2158, 2161, 2162, 2164, 2166]

private theorem residualPart48_sound (n : ℕ) (member : n ∈ residualPart48) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart48, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2138
  · exact tupleDepthSeven2140
  · exact tupleDepthSeven2144
  · exact tupleDepthSeven2145
  · exact tupleDepthSeven2147
  · exact tupleDepthSeven2148
  · exact tupleDepthSeven2149
  · exact tupleDepthSeven2150
  · exact tupleDepthSeven2151
  · exact tupleDepthSeven2152
  · exact tupleDepthSeven2156
  · exact tupleDepthSeven2158
  · exact tupleDepthSeven2161
  · exact tupleDepthSeven2162
  · exact tupleDepthSeven2164
  · exact tupleDepthSeven2166

private def residualPart49 : List ℕ := [2167, 2168, 2170, 2172, 2174, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 2184, 2188, 2189]

private theorem residualPart49_sound (n : ℕ) (member : n ∈ residualPart49) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart49, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2167
  · exact tupleDepthSeven2168
  · exact tupleDepthSeven2170
  · exact tupleDepthSeven2172
  · exact tupleDepthSeven2174
  · exact tupleDepthSeven2176
  · exact tupleDepthSeven2177
  · exact tupleDepthSeven2178
  · exact tupleDepthSeven2179
  · exact tupleDepthSeven2180
  · exact tupleDepthSeven2181
  · exact tupleDepthSeven2182
  · exact tupleDepthSeven2183
  · exact tupleDepthSeven2184
  · exact tupleDepthSeven2188
  · exact tupleDepthSeven2189

private def residualPart50 : List ℕ := [2190, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2200, 2202, 2204, 2208, 2209, 2210, 2211, 2212]

private theorem residualPart50_sound (n : ℕ) (member : n ∈ residualPart50) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart50, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2190
  · exact tupleDepthSeven2192
  · exact tupleDepthSeven2193
  · exact tupleDepthSeven2194
  · exact tupleDepthSeven2195
  · exact tupleDepthSeven2196
  · exact tupleDepthSeven2197
  · exact tupleDepthSeven2198
  · exact tupleDepthSeven2200
  · exact tupleDepthSeven2202
  · exact tupleDepthSeven2204
  · exact tupleDepthSeven2208
  · exact tupleDepthSeven2209
  · exact tupleDepthSeven2210
  · exact tupleDepthSeven2211
  · exact tupleDepthSeven2212

private def residualPart51 : List ℕ := [2213, 2215, 2216, 2221, 2222, 2226, 2228, 2229, 2230, 2231, 2232, 2234, 2236, 2237, 2238, 2240]

private theorem residualPart51_sound (n : ℕ) (member : n ∈ residualPart51) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart51, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2213
  · exact tupleDepthSeven2215
  · exact tupleDepthSeven2216
  · exact tupleDepthSeven2221
  · exact tupleDepthSeven2222
  · exact tupleDepthSeven2226
  · exact tupleDepthSeven2228
  · exact tupleDepthSeven2229
  · exact tupleDepthSeven2230
  · exact tupleDepthSeven2231
  · exact tupleDepthSeven2232
  · exact tupleDepthSeven2234
  · exact tupleDepthSeven2236
  · exact tupleDepthSeven2237
  · exact tupleDepthSeven2238
  · exact tupleDepthSeven2240

private def residualPart52 : List ℕ := [2241, 2242, 2244, 2245, 2246, 2247, 2248, 2250, 2251, 2252, 2256, 2257, 2259, 2260, 2261, 2262]

private theorem residualPart52_sound (n : ℕ) (member : n ∈ residualPart52) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart52, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2241
  · exact tupleDepthSeven2242
  · exact tupleDepthSeven2244
  · exact tupleDepthSeven2245
  · exact tupleDepthSeven2246
  · exact tupleDepthSeven2247
  · exact tupleDepthSeven2248
  · exact tupleDepthSeven2250
  · exact tupleDepthSeven2251
  · exact tupleDepthSeven2252
  · exact tupleDepthSeven2256
  · exact tupleDepthSeven2257
  · exact tupleDepthSeven2259
  · exact tupleDepthSeven2260
  · exact tupleDepthSeven2261
  · exact tupleDepthSeven2262

private def residualPart53 : List ℕ := [2263, 2264, 2266, 2268, 2273, 2274, 2275, 2276, 2278, 2279, 2280, 2282, 2283, 2284, 2288, 2290]

private theorem residualPart53_sound (n : ℕ) (member : n ∈ residualPart53) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart53, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2263
  · exact tupleDepthSeven2264
  · exact tupleDepthSeven2266
  · exact tupleDepthSeven2268
  · exact tupleDepthSeven2273
  · exact tupleDepthSeven2274
  · exact tupleDepthSeven2275
  · exact tupleDepthSeven2276
  · exact tupleDepthSeven2278
  · exact tupleDepthSeven2279
  · exact tupleDepthSeven2280
  · exact tupleDepthSeven2282
  · exact tupleDepthSeven2283
  · exact tupleDepthSeven2284
  · exact tupleDepthSeven2288
  · exact tupleDepthSeven2290

private def residualPart54 : List ℕ := [2291, 2292, 2293, 2294, 2295, 2296, 2298, 2299, 2300, 2302, 2304, 2307, 2308, 2309, 2310, 2311]

private theorem residualPart54_sound (n : ℕ) (member : n ∈ residualPart54) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart54, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2291
  · exact tupleDepthSeven2292
  · exact tupleDepthSeven2293
  · exact tupleDepthSeven2294
  · exact tupleDepthSeven2295
  · exact tupleDepthSeven2296
  · exact tupleDepthSeven2298
  · exact tupleDepthSeven2299
  · exact tupleDepthSeven2300
  · exact tupleDepthSeven2302
  · exact tupleDepthSeven2304
  · exact tupleDepthSeven2307
  · exact tupleDepthSeven2308
  · exact tupleDepthSeven2309
  · exact tupleDepthSeven2310
  · exact tupleDepthSeven2311

private def residualPart55 : List ℕ := [2312, 2313, 2314, 2315, 2316, 2318, 2320, 2322, 2324, 2326, 2327, 2328, 2329, 2330, 2332, 2333]

private theorem residualPart55_sound (n : ℕ) (member : n ∈ residualPart55) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart55, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2312
  · exact tupleDepthSeven2313
  · exact tupleDepthSeven2314
  · exact tupleDepthSeven2315
  · exact tupleDepthSeven2316
  · exact tupleDepthSeven2318
  · exact tupleDepthSeven2320
  · exact tupleDepthSeven2322
  · exact tupleDepthSeven2324
  · exact tupleDepthSeven2326
  · exact tupleDepthSeven2327
  · exact tupleDepthSeven2328
  · exact tupleDepthSeven2329
  · exact tupleDepthSeven2330
  · exact tupleDepthSeven2332
  · exact tupleDepthSeven2333

private def residualPart56 : List ℕ := [2334, 2336, 2337, 2339, 2340, 2341, 2342, 2343, 2344, 2348, 2350, 2351, 2352, 2356, 2357, 2358]

private theorem residualPart56_sound (n : ℕ) (member : n ∈ residualPart56) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart56, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2334
  · exact tupleDepthSeven2336
  · exact tupleDepthSeven2337
  · exact tupleDepthSeven2339
  · exact tupleDepthSeven2340
  · exact tupleDepthSeven2341
  · exact tupleDepthSeven2342
  · exact tupleDepthSeven2343
  · exact tupleDepthSeven2344
  · exact tupleDepthSeven2348
  · exact tupleDepthSeven2350
  · exact tupleDepthSeven2351
  · exact tupleDepthSeven2352
  · exact tupleDepthSeven2356
  · exact tupleDepthSeven2357
  · exact tupleDepthSeven2358

private def residualPart57 : List ℕ := [2359, 2360, 2367, 2369, 2371, 2373, 2375, 2379, 2385, 2387, 2389, 2393, 2397, 2399, 2401, 2405]

private theorem residualPart57_sound (n : ℕ) (member : n ∈ residualPart57) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart57, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2359
  · exact tupleDepthSeven2360
  · exact tupleDepthSeven2367
  · exact tupleDepthSeven2369
  · exact tupleDepthSeven2371
  · exact tupleDepthSeven2373
  · exact tupleDepthSeven2375
  · exact tupleDepthSeven2379
  · exact tupleDepthSeven2385
  · exact tupleDepthSeven2387
  · exact tupleDepthSeven2389
  · exact tupleDepthSeven2393
  · exact tupleDepthSeven2397
  · exact tupleDepthSeven2399
  · exact tupleDepthSeven2401
  · exact tupleDepthSeven2405

private def residualPart58 : List ℕ := [2407, 2413, 2419, 2421, 2423, 2433, 2437, 2451, 2463, 2469, 2483, 2485, 2491, 2507, 2515, 2533]

private theorem residualPart58_sound (n : ℕ) (member : n ∈ residualPart58) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart58, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2407
  · exact tupleDepthSeven2413
  · exact tupleDepthSeven2419
  · exact tupleDepthSeven2421
  · exact tupleDepthSeven2423
  · exact tupleDepthSeven2433
  · exact tupleDepthSeven2437
  · exact tupleDepthSeven2451
  · exact tupleDepthSeven2463
  · exact tupleDepthSeven2469
  · exact tupleDepthSeven2483
  · exact tupleDepthSeven2485
  · exact tupleDepthSeven2491
  · exact tupleDepthSeven2507
  · exact tupleDepthSeven2515
  · exact tupleDepthSeven2533

private def residualPart59 : List ℕ := [2545, 2549, 2561, 2565, 2623, 2653, 2687, 2721, 2753, 2769, 2785, 2991, 3017, 3045, 3083, 3175]

private theorem residualPart59_sound (n : ℕ) (member : n ∈ residualPart59) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart59, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tupleDepthSeven2545
  · exact tupleDepthSeven2549
  · exact tupleDepthSeven2561
  · exact tupleDepthSeven2565
  · exact tupleDepthSeven2623
  · exact tupleDepthSeven2653
  · exact tupleDepthSeven2687
  · exact tupleDepthSeven2721
  · exact tupleDepthSeven2753
  · exact tupleDepthSeven2769
  · exact tupleDepthSeven2785
  · exact tupleDepthSeven2991
  · exact tupleDepthSeven3017
  · exact tupleDepthSeven3045
  · exact tupleDepthSeven3083
  · exact tupleDepthSeven3175

private def residualPart60 : List ℕ := [3683, 4259]

private theorem residualPart60_sound (n : ℕ) (member : n ∈ residualPart60) :
    ¬ diameterAtMost n 7 := by
  simp only [residualPart60, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact tupleDepthSeven3683
  · exact tupleDepthSeven4259

def depthSevenResidualMask : BitVec 24660 := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000800000000200000020000008000000000000000000000000000000000000000000000000002000200020000000200000000800000002000000080000000000000220022002000080800082800208008002200a820a2a22a08aa81f1d1fb77d55ff95dfd1dde15fb1df775f461bf157f71ff55d651fb17f75277517f5fdd1dd9dbdd5dd73dbd3f5d7f7559d51ffdddf555555edf5ffd597d5f5ddbd9cbfd995d7d5fdf717f3d1d73fdf1ddf5fddfff5fff9fff35ff5b5f55dfddff57fd797775d5757777ddf7d7f5d7fdff7d5fffffdfdffdffffffffffffffffdfffdfffffffdfffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def residualParts : List (List ℕ) :=
  [residualPart0, residualPart1, residualPart2, residualPart3, residualPart4, residualPart5, residualPart6, residualPart7, residualPart8, residualPart9, residualPart10, residualPart11, residualPart12, residualPart13, residualPart14, residualPart15, residualPart16, residualPart17, residualPart18, residualPart19, residualPart20, residualPart21, residualPart22, residualPart23, residualPart24, residualPart25, residualPart26, residualPart27, residualPart28, residualPart29, residualPart30, residualPart31, residualPart32, residualPart33, residualPart34, residualPart35, residualPart36, residualPart37, residualPart38, residualPart39, residualPart40, residualPart41, residualPart42, residualPart43, residualPart44, residualPart45, residualPart46, residualPart47, residualPart48, residualPart49, residualPart50, residualPart51, residualPart52, residualPart53, residualPart54, residualPart55, residualPart56, residualPart57, residualPart58, residualPart59, residualPart60]

private theorem residualMask_check : depthSevenResidualMask = directTotalsMask 24660 residualParts.flatten := by
  decide +kernel

theorem depthSevenResidual (n : ℕ) (selected : depthSevenResidualMask.getLsbD n = true) :
    ¬ diameterAtMost n 7 := by
  rw [residualMask_check] at selected
  obtain ⟨part, listed, member⟩ := List.mem_flatten.mp (residualMask_member n _ selected)
  simp only [residualParts, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact residualPart0_sound n member
  · exact residualPart1_sound n member
  · exact residualPart2_sound n member
  · exact residualPart3_sound n member
  · exact residualPart4_sound n member
  · exact residualPart5_sound n member
  · exact residualPart6_sound n member
  · exact residualPart7_sound n member
  · exact residualPart8_sound n member
  · exact residualPart9_sound n member
  · exact residualPart10_sound n member
  · exact residualPart11_sound n member
  · exact residualPart12_sound n member
  · exact residualPart13_sound n member
  · exact residualPart14_sound n member
  · exact residualPart15_sound n member
  · exact residualPart16_sound n member
  · exact residualPart17_sound n member
  · exact residualPart18_sound n member
  · exact residualPart19_sound n member
  · exact residualPart20_sound n member
  · exact residualPart21_sound n member
  · exact residualPart22_sound n member
  · exact residualPart23_sound n member
  · exact residualPart24_sound n member
  · exact residualPart25_sound n member
  · exact residualPart26_sound n member
  · exact residualPart27_sound n member
  · exact residualPart28_sound n member
  · exact residualPart29_sound n member
  · exact residualPart30_sound n member
  · exact residualPart31_sound n member
  · exact residualPart32_sound n member
  · exact residualPart33_sound n member
  · exact residualPart34_sound n member
  · exact residualPart35_sound n member
  · exact residualPart36_sound n member
  · exact residualPart37_sound n member
  · exact residualPart38_sound n member
  · exact residualPart39_sound n member
  · exact residualPart40_sound n member
  · exact residualPart41_sound n member
  · exact residualPart42_sound n member
  · exact residualPart43_sound n member
  · exact residualPart44_sound n member
  · exact residualPart45_sound n member
  · exact residualPart46_sound n member
  · exact residualPart47_sound n member
  · exact residualPart48_sound n member
  · exact residualPart49_sound n member
  · exact residualPart50_sound n member
  · exact residualPart51_sound n member
  · exact residualPart52_sound n member
  · exact residualPart53_sound n member
  · exact residualPart54_sound n member
  · exact residualPart55_sound n member
  · exact residualPart56_sound n member
  · exact residualPart57_sound n member
  · exact residualPart58_sound n member
  · exact residualPart59_sound n member
  · exact residualPart60_sound n member

end OMA.S_oeis_a383586
