namespace OMA.S_oeis_a383586

theorem depthSevenAfter (n : ℕ) (lo : 1180 < n) :
    ¬ diameterAtMost n 7 :=
  depthSevenAfter_of_families
    sevenTarget sevenTarget1 sevenTarget2 depthSevenResidualMask
    (show _ from sevenBaseCover)
    depthSevenFirstFamily depthSevenFamily1 depthSevenFamily2
    depthSevenResidual depthSevenTail n lo

#print axioms depthSevenAfter

end OMA.S_oeis_a383586
