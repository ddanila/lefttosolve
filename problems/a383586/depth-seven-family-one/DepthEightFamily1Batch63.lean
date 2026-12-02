import DepthEightFamily1Data

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2016 :
    (List.range' 2016 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2020 :
    (List.range' 2020 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2024 :
    (List.range' 2024 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2028 :
    (List.range' 2028 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2032 :
    (List.range' 2032 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2036 :
    (List.range' 2036 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2040 :
    (List.range' 2040 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem eightFamily1Checked2044 :
    (List.range' 2044 4).all (fun i => (eightLookup1 i).any
      (sevenMemoNodeCheck 165319 eightTarget1 eightLookup1)) = true := by decide +kernel

end OMA.S_oeis_a383586
