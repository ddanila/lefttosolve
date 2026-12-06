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
Print("Four small primitive stabilizers verified; every one is maximal.\n");
QUIT;
