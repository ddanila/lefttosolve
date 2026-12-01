import SymbolicNodeLookup
open OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1792 :
    (List.range' 1792 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1824 :
    (List.range' 1824 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1856 :
    (List.range' 1856 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1888 :
    (List.range' 1888 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1920 :
    (List.range' 1920 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1952 :
    (List.range' 1952 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked1984 :
    (List.range' 1984 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked2016 :
    (List.range' 2016 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel
