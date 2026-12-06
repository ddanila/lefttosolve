# Run with GAP 4 and its PrimGrp package.
BindGlobal("SquarefreePrimitiveStabilizers", function(first, last)
  local degree, id, group, index, primes, cases;

  cases := [];
  for degree in [first..last] do
    for id in [1..NrPrimitiveGroups(degree)] do
      group := PrimitiveGroup(degree, id);
      if Size(group) >= Factorial(degree)/2 or
          not ForAll(GeneratorsOfGroup(group), g -> SignPerm(g) = 1) then
        continue;
      fi;
      index := Factorial(degree)/(2*Size(group));
      primes := FactorsInt(index);
      if Length(primes) = Length(Set(primes)) then
        if ForAny(DivisorsInt(index),
            d -> 1 < d and d < index and d >= degree) then
          Error("maximality needs a separate check: ", [degree, id, index]);
        fi;
        Add(cases, [degree, id, Size(group), index]);
      fi;
    od;
  od;
  return cases;
end);

if Factorial(42) <= 2*16^42 then
  Error("the order bound does not start at degree 42");
fi;
if SquarefreePrimitiveStabilizers(5, 41) <>
    [[5, 2, 10, 6], [6, 1, 60, 6], [7, 5, 168, 15], [8, 3, 1344, 15]] then
  Error("unexpected list of squarefree primitive stabilizers");
fi;
Print("Four small primitive alternating stabilizers verified; every one is maximal.\n");

symmetricCases := [];
for degree in [5..41] do
  for id in [1..NrPrimitiveGroups(degree)] do
    group := PrimitiveGroup(degree, id);
    index := Factorial(degree)/Size(group);
    if index > 2 and Length(Set(FactorsInt(index))) = Length(FactorsInt(index)) then
      Add(symmetricCases, [degree, id, index]);
    fi;
  od;
od;
if symmetricCases <> [[5, 3, 6], [6, 2, 6], [7, 5, 30], [8, 3, 30]] then
  Error("unexpected list of squarefree primitive symmetric stabilizers: ", symmetricCases);
fi;
Print("Primitive symmetric stabilizers of squarefree index greater than two have degree at most eight.\n");

projectionCases := [];
for degree in [5..41] do
  for id in [1..NrPrimitiveGroups(degree)] do
    group := PrimitiveGroup(degree, id);
    index := Factorial(degree)/Size(group);
    primes := FactorsInt(index);
    oddPrimes := Filtered(primes, prime -> prime <> 2);
    if index > 2 and Number(primes, prime -> prime = 2) <= 2 and
        Length(oddPrimes) = Length(Set(oddPrimes)) then
      Add(projectionCases, [degree, id, index]);
    fi;
  od;
od;
if projectionCases <> [[5, 2, 12], [5, 3, 6], [6, 1, 12], [6, 2, 6],
    [7, 5, 30], [8, 3, 30]] then
  Error("unexpected list of primitive alternating-orbit projections: ", projectionCases);
fi;
Print("All primitive alternating-orbit exceptions have degree at most eight.\n");
QUIT;
