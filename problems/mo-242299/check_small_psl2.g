# Run with GAP 4 and its standard permutation-group packages.
BindGlobal("CheckSmallPSL2", function(q)
  local group, cls, stabilizer, index, primes, proper, count, bound,
        normalizers, maximal, cost, fiberCaps, unresolved;

  group := PSL(2, q);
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
    bound := 2^Length(primes);
    if q = 7 and index = 42 then
      bound := 12;  # S3 times C7
    elif q = 11 and index = 330 then
      bound := 56;  # (C11 semidirect C5) times C6
    elif q = 11 and index = 165 then
      bound := 28;  # (C11 semidirect C5) times C3
    fi;
    if count > bound then
      Error("ambient comparison failed: ", [q, index, count, bound]);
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
      elif IsAbelian(kernel) then
        return Size(kernel);
      fi;
      return infinity;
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
  Print("q=", q, ": all ambient intervals verified; unresolved orbit indices ",
      Collected(unresolved), "\n");
  return unresolved;
end);

if List([4, 7, 9, 11, 25], CheckSmallPSL2) <>
    [[], [], [], [], []] then
  Error("unexpected unresolved orbit cases");
fi;
QUIT;
