import SymbolicNodeLookup
open OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1280 :
    (List.range' 1280 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1312 :
    (List.range' 1312 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1344 :
    (List.range' 1344 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1376 :
    (List.range' 1376 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1408 :
    (List.range' 1408 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1440 :
    (List.range' 1440 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1472 :
    (List.range' 1472 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1504 :
    (List.range' 1504 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel
