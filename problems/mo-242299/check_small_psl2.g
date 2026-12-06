# Run with GAP 4 and its standard permutation-group packages.
BindGlobal("CheckSquarefreeIntervals", function(group, label, comparisonBound)
  local cls, stabilizer, index, primes, proper, count, bound,
        normalizers, maximal, cost, fiberCaps, unresolved;

  unresolved := [];
  for cls in ConjugacyClassesSubgroups(group) do
    stabilizer := Representative(cls);
    index := Index(group, stabilizer);
    primes := FactorsInt(index);
    if index = 1 or Length(primes) <> Length(Set(primes)) then
      continue;
    fi;

    proper := Concatenation([stabilizer],
        IntermediateSubgroups(group, stabilizer).subgroups);
    count := Length(proper) + 1;
    bound := comparisonBound(index, 2^Length(primes));
    if count > bound then
      Error("ambient comparison failed: ", [label, index, count, bound]);
    fi;

    fiberCaps := List(proper, function(d)
      local kernel, actionPrimes;
      kernel := FactorGroup(Normalizer(group, d), d);
      if Size(kernel) = 1 then
        return 1;
      fi;
      actionPrimes := Set(FactorsInt(Size(kernel) * Size(AutomorphismGroup(kernel))));
      if IsSubset(Set(primes), actionPrimes) then
        return 1;
      fi;
      # Its order divides the squarefree orbit index, so the kernel is solvable.
      return Size(kernel);
    end);
    normalizers := Set(List(proper, d -> Normalizer(group, d)));
    maximal := Filtered(normalizers,
        m -> not ForAny(normalizers, n -> m <> n and IsSubgroup(n, m)));
    cost := 1/2^Length(primes) +
        Sum(maximal, m -> 1/2^Length(FactorsInt(Index(group, m))));
    if 1 + Sum(fiberCaps) > bound and cost > 1 then
      Add(unresolved, index);
    fi;
  od;
  Sort(unresolved);
  Print(label, ": all ambient intervals verified; unresolved orbit indices ",
      Collected(unresolved), "\n");
  return unresolved;
end);

BindGlobal("CheckSmallPSL2Field", function(q)
  if CheckSquarefreeIntervals(PSL(2, q), Concatenation("PSL2(", String(q), ")"),
      function(index, cyclicBound)
        if q = 7 and index = 42 then
          return 12;  # S3 times C7
        elif q = 11 and index = 330 then
          return 56;  # (C11 semidirect C5) times C6
        elif q = 11 and index = 165 then
          return 28;  # (C11 semidirect C5) times C3
        fi;
        return cyclicBound;
      end) <> [] then
    Error("unexpected unresolved PSL2 orbit cases");
  fi;
end);
for fieldSize in [4, 7, 9, 11, 25] do
  CheckSmallPSL2Field(fieldSize);
od;
for degree in [6..8] do
  if CheckSquarefreeIntervals(AlternatingGroup(degree),
      Concatenation("A", String(degree)), {index, cyclicBound} -> cyclicBound) <> [] then
    Error("unexpected unresolved alternating orbit cases");
  fi;
od;
QUIT;
