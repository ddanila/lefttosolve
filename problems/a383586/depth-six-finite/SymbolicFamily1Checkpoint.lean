import Family1Check0
import Family1Check1
import Family1Check2
import Family1Check3
import Family1Check4
import Family1Check5
import Family1Check6
import Family1Check7
import Family1Check8
import Family1Check9
import Family1Check10
import Family1Check11
import Family1Check12
import Family1Check13
import Family1Check14
import Family1Check15
import Family1Check16
import Family1Check17
import Family1Check18
import Family1Check19
import Family1Check20
import Family1Check21
import Family1Check22
import Family1Check23

namespace OMA.S_oeis_a383586

private def assignedTotals : List ℕ := family1Group0 ++ family1Group1 ++ family1Group2 ++ family1Group3 ++ family1Group4 ++ family1Group5 ++ family1Group6 ++ family1Group7 ++ family1Group8 ++ family1Group9 ++ family1Group10 ++ family1Group11 ++ family1Group12 ++ family1Group13 ++ family1Group14 ++ family1Group15 ++ family1Group16 ++ family1Group17 ++ family1Group18 ++ family1Group19 ++ family1Group20 ++ family1Group21 ++ family1Group22 ++ family1Group23

private theorem allAppend (xs ys : List ℕ)
    (left : xs.all (directFamilyCheck 6 depthSixFamily1) = true)
    (right : ys.all (directFamilyCheck 6 depthSixFamily1) = true) :
    (xs ++ ys).all (directFamilyCheck 6 depthSixFamily1) = true := by
  simp only [List.all_append, left, right, Bool.and_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthSixFamilyObstruction1 : depthSixFamilyValid depthSixFamily1 := by
  apply directFamilyValid _ assignedTotals
  · decide +kernel
  · exact allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (allAppend _ _ (family1Group0_checked) family1Group1_checked) family1Group2_checked) family1Group3_checked) family1Group4_checked) family1Group5_checked) family1Group6_checked) family1Group7_checked) family1Group8_checked) family1Group9_checked) family1Group10_checked) family1Group11_checked) family1Group12_checked) family1Group13_checked) family1Group14_checked) family1Group15_checked) family1Group16_checked) family1Group17_checked) family1Group18_checked) family1Group19_checked) family1Group20_checked) family1Group21_checked) family1Group22_checked) family1Group23_checked

end OMA.S_oeis_a383586
