import SymbolicNodeLookup
open OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked768 :
    (List.range' 768 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked800 :
    (List.range' 800 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked832 :
    (List.range' 832 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked864 :
    (List.range' 864 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked896 :
    (List.range' 896 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked928 :
    (List.range' 928 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked960 :
    (List.range' 960 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem dagChecked992 :
    (List.range' 992 32).all (fun index =>
      (packedDagLookup index).any (affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup)) =
      true := by decide +kernel
