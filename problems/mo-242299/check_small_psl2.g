# Run with GAP 4 and its standard permutation-group packages.
BindGlobal("CheckSmallPSL2", function(q)
  local group, cls, stabilizer, index, primes, proper, count, bound,
        normalizers, maximal, cost, allSelfNormalizing, unresolved;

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
    fi;
    if count > bound then
      Error("ambient comparison failed: ", [q, index, count, bound]);
    fi;

    allSelfNormalizing := ForAll(proper, d -> Normalizer(group, d) = d);
    normalizers := Set(List(proper, d -> Normalizer(group, d)));
    maximal := Filtered(normalizers,
        m -> not ForAny(normalizers, n -> m <> n and IsSubgroup(n, m)));
    cost := 1/2^Length(primes) +
        Sum(maximal, m -> 1/2^Length(FactorsInt(Index(group, m))));
    if not allSelfNormalizing and cost > 1 then
      Add(unresolved, index);
    fi;
  od;
  Sort(unresolved);
  Print("q=", q, ": all ambient intervals verified; unresolved orbit indices ",
      Collected(unresolved), "\n");
  return unresolved;
end);

if List([4, 7, 9, 11, 25], CheckSmallPSL2) <>
    [[30], [42, 42, 42], [], [110, 110, 165, 330], []] then
  Error("unexpected unresolved orbit cases");
fi;
QUIT;
