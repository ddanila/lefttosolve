if LoadPackage("AtlasRep") <> true then Error("AtlasRep is required"); fi;

BindGlobal("SquarefreeSporadicBottoms", function(group)
  local bottoms, i, lower, index, primes;
  bottoms := [group];
  i := 1;
  while i <= Length(bottoms) do
    for lower in MaximalSubgroupClassReps(bottoms[i]) do
      index := Index(group,lower);
      primes := FactorsInt(index);
      if Length(primes) = Length(Set(primes))
         and not ForAny(bottoms, x -> Size(x)=Size(lower) and IsConjugate(group,x,lower)) then
        Add(bottoms,lower);
      fi;
    od;
    i := i+1;
  od;
  return bottoms{[2..Length(bottoms)]};
end);

BindGlobal("CheckSporadicSquarefreeIntervals", function(group, label, expectedClasses)
  local bottoms, bottom, index, primes, proper, fibers, comparison, worst,
        largestKernel;
  bottoms := SquarefreeSporadicBottoms(group);
  if Length(bottoms) <> expectedClasses then Error("unexpected class count",label); fi;
  worst := 0;
  largestKernel := 1;
  for bottom in bottoms do
    index := Index(group,bottom);
    primes := Set(FactorsInt(index));
    proper := Concatenation([bottom],IntermediateSubgroups(group,bottom).subgroups);
    fibers := 1 + Sum(proper, function(intersection)
      local kernel, affinePrimes;
      kernel := FactorGroup(Normalizer(group,intersection),intersection);
      if Size(kernel)=1 then return 1; fi;
      affinePrimes := Set(FactorsInt(Size(kernel)*Size(AutomorphismGroup(kernel))));
      if IsSubset(primes,affinePrimes) then return 1; fi;
      if not IsSolvableGroup(kernel) then Error("unsolvable normalizer kernel"); fi;
      largestKernel := Maximum(largestKernel,Size(kernel));
      return Size(kernel);
    end);
    comparison := 2^Length(primes);
    if label="J1" and index=21945 then
      # (C7 semidirect C3) times the cyclic group of order 5*11*19.
      comparison := 80;
      worst := Maximum(worst,fibers);
    fi;
    if fibers>comparison then
      Error("fiber count exceeds the comparison", [label,index,fibers,comparison]);
    fi;
  od;
  if label="J1" and worst<>40 then Error("unexpected exceptional fiber bound"); fi;
  Print(label, ": ", Length(bottoms), " classes, all fiber bounds verified");
  if largestKernel>1 then Print(" (largest nonunique kernel cap ",largestKernel,")"); fi;
  Print("\n");
end);

for pair in [[11,10],[12,2],[22,15],[23,39],[24,20]] do
  CheckSporadicSquarefreeIntervals(MathieuGroup(pair[1]),
    Concatenation("M",String(pair[1])),pair[2]);
od;
janko := AtlasGroup("J1",NrMovedPoints,266);
if janko=fail or Size(janko)<>175560 then Error("J1 generators unavailable or invalid"); fi;
CheckSporadicSquarefreeIntervals(janko,"J1",13);
QUIT;
