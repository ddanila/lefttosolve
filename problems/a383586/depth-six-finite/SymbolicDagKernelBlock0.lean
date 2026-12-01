import SymbolicNodeLookup
open OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked0 :
    (List.range' 0 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked32 :
    (List.range' 32 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked64 :
    (List.range' 64 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked96 :
    (List.range' 96 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked128 :
    (List.range' 128 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked160 :
    (List.range' 160 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked192 :
    (List.range' 192 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked224 :
    (List.range' 224 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel
