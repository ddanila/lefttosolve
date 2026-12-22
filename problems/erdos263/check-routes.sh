#!/usr/bin/env bash
# Run from the prepared Formal Conjectures project described in README.md.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
bash "$src/check-global.sh"
cache="$PWD/.lake/build/erdos263-local"
mkdir -p "$cache"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
export LEAN_PATH="$cache:$project_path"
for name in Expansion Modulus Frontier Scale Records RecordSeries LocalGain Memory History Jump Density Budget Joint BarriersJoint Seed Longer FirstGain Adaptive Finance Overshoot LastExit Recovery NearDouble Weighted Displacement Persistence Collapse Support Spacing OddCrossing ShortBlock Dyadic ExitMass Crowding Residues Levels Turnover Repayment Moving DoubleRise Nonresidue Merger Corridor WordTest Ancestors Overlap JumpMass Reflection Transition Cycles Clearance LocalBlocks PrimeCollapse ClearanceCost SlowLoss SylvesterBridge Aggregate Horizon InputGap SignedDivision SignedExits ManyPrimes PolynomialGap TraceRigidity DyadicGap CleanSpan Avoidance WindowGlue FiniteTarget Radical RadicalGap RadicalWord RadicalPath RadicalLookahead Retained Reentry Permanent SparseReuse ReturnCost WordHeight Frequency EntryBudget Excursion FloorGrowth HeightGCD PrefixReturn ReturnGraph DenominatorLift LiftGap PrefixScale CenterDivisor PrefixTrap MovingRoots RootRange ScaleWindow PassSpectrum ErrorPair PairRise PairSieve PairDrift GapDecode GapChain GapGrowth GapStep; do
  "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" \
      -o "$cache/$name.olean" "$src/$name.lean" 2>&1 | tee "$cache/$name.log"
  if grep 'depends on axioms:' "$cache/$name.log" | grep -Ev '\[propext, (Classical.choice, )?Quot.sound\]$'; then
    exit 1
  fi
done
for item in Expansion:4 Modulus:4 Frontier:2 Scale:1 Records:5 RecordSeries:3 LocalGain:3 Memory:3 History:4 Jump:5 Density:7 Budget:8 Joint:3 BarriersJoint:6 Seed:4 Longer:2 FirstGain:4 Adaptive:5 Finance:6 Overshoot:3 LastExit:3 Recovery:2 NearDouble:2 Weighted:2 Displacement:3 Persistence:4 Collapse:4 Support:3 Spacing:2 OddCrossing:3 ShortBlock:9 Dyadic:4 ExitMass:5 Crowding:3 Residues:2 Levels:4 Turnover:4 Repayment:6 Moving:2 DoubleRise:4 Nonresidue:6 Merger:9 Corridor:5 WordTest:3 Ancestors:4 Overlap:5 JumpMass:3 Reflection:8 Transition:6 Cycles:5 Clearance:3 LocalBlocks:3 PrimeCollapse:5 ClearanceCost:5 SlowLoss:1 SylvesterBridge:5 Aggregate:5 Horizon:5 InputGap:5 SignedDivision:3 SignedExits:2 ManyPrimes:1 PolynomialGap:4 TraceRigidity:7 DyadicGap:3 CleanSpan:3 Avoidance:3 WindowGlue:7 FiniteTarget:3 Radical:5 RadicalGap:7 RadicalWord:4 RadicalPath:2 RadicalLookahead:1 Retained:4 Reentry:3 Permanent:4 SparseReuse:2 ReturnCost:5 WordHeight:3 Frequency:5 EntryBudget:5 Excursion:3 FloorGrowth:3 HeightGCD:6 PrefixReturn:8 ReturnGraph:5 DenominatorLift:10 LiftGap:3 PrefixScale:4 CenterDivisor:5 PrefixTrap:4 MovingRoots:4 RootRange:3 ScaleWindow:2 PassSpectrum:4 ErrorPair:8 PairRise:6 PairSieve:8 PairDrift:3 GapDecode:9 GapChain:5 GapGrowth:4 GapStep:5; do
  log="$cache/${item%:*}.log"
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$log")" -eq "${item#*:}"
done
for item in Expansion:uniqueStart Modulus:uniqueClass Frontier:exclusion Records:density \
    RecordSeries:necessary LocalGain:irrational Memory:irrational History:chain Jump:jacobi Density:simultaneous Density:irrational \
    Budget:events Joint:necessary BarriersJoint:primeBound BarriersJoint:drops BarriersJoint:cube Seed:target Longer:extended FirstGain:first FirstGain:multiplier \
    RecordSeries:withLast FirstGain:crossing Adaptive:barrier Finance:accumulated Overshoot:overshoot LastExit:irrational Recovery:returnTime NearDouble:crossing \
    Weighted:bound Displacement:lattice Persistence:price Collapse:diverge Support:active \
    Spacing:deadline OddCrossing:frequent ShortBlock:deadline ShortBlock:three \
    RecordSeries:nearLast ShortBlock:guardedDeadline Dyadic:transport ExitMass:account ExitMass:dyadic Crowding:separated \
    Residues:shorten Residues:obstruction Levels:blocks Turnover:wall Turnover:ordered Turnover:recurrent Repayment:cube Repayment:variation Repayment:elapsed Repayment:clear Moving:crossing Moving:frequent \
    Turnover:highWall DoubleRise:protectedRun DoubleRise:forced Nonresidue:negative Nonresidue:patternFrom \
    Merger:supply Merger:suffix Merger:runs Merger:aligned Merger:necessary Corridor:fresh Corridor:corridor WordTest:exclude WordTest:supply Ancestors:constantTail Overlap:compactness Overlap:constantRuns Overlap:universal JumpMass:diverge JumpMass:alternative Reflection:pair Reflection:triple Reflection:noDrop Reflection:fifteen Reflection:smallAlternative Transition:pair Transition:overlap Transition:exclude Cycles:constantRuns Cycles:alternative Clearance:recurring Clearance:elapsed LocalBlocks:merger LocalBlocks:rough PrimeCollapse:collapse PrimeCollapse:unbounded ClearanceCost:window ClearanceCost:adaptive SlowLoss:slow SylvesterBridge:sign Aggregate:price Aggregate:encounter Horizon:survival InputGap:irrational SignedDivision:quotient SignedExits:irrational ManyPrimes:many PolynomialGap:irrational TraceRigidity:unique TraceRigidity:rigidity DyadicGap:irrational CleanSpan:increasing Avoidance:avoids WindowGlue:glue FiniteTarget:target Radical:truncate RadicalGap:recover RadicalGap:squareTest RadicalWord:interval RadicalWord:noPower RadicalPath:target RadicalLookahead:automatic Retained:account Reentry:entry Permanent:repeated SparseReuse:irrational ReturnCost:irrational WordHeight:cancellation Frequency:doubling EntryBudget:packed EntryBudget:duration EntryBudget:sublinear Excursion:restart Excursion:quadratic FloorGrowth:mass FloorGrowth:irrational HeightGCD:common HeightGCD:four PrefixReturn:visible PrefixReturn:irrational PrefixReturn:obstruction ReturnGraph:counted ReturnGraph:sparseReturns DenominatorLift:inverse DenominatorLift:window DenominatorLift:obstruction LiftGap:sharp PrefixScale:normalize CenterDivisor:irrational PrefixTrap:recover PrefixTrap:criterion MovingRoots:capacity MovingRoots:survives RootRange:barrier ScaleWindow:collapse PassSpectrum:spectrum PassSpectrum:convergent ErrorPair:overlap ErrorPair:irrational PairRise:frequent PairRise:irrational PairSieve:density PairSieve:irrational PairDrift:irrational GapDecode:unique GapDecode:convergent GapDecode:recover GapDecode:hits GapChain:bridge GapChain:criterion GapGrowth:irrational GapGrowth:forward GapStep:predict GapStep:gridPass; do
  name=${item%:*}
  grep -Fxq "'${name}263.${item#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/$name.log"
done
