# Enumerate squarefree-index intervals up to conjugacy of the bottom subgroup.
BindGlobal("CheckSquarefreeSymmetricIntervals", function(degree)
  local group, cls, bottom, index, primes, count, excess, result;

  group := SymmetricGroup(degree);
  result := rec(degree := degree, intervals := 0, tight := 0);
  for cls in ConjugacyClassesSubgroups(group) do
    bottom := Representative(cls);
    index := Index(group, bottom);
    primes := FactorsInt(index);
    if Length(primes) <> Length(Set(primes)) then
      continue;
    fi;

    if index = 1 then
      count := 1;
    else
      count := 2 + Length(IntermediateSubgroups(group, bottom).subgroups);
    fi;
    excess := 2^Length(primes) - count;
    if excess < 0 then
      Error("cyclic bound violated: ", [degree, index, count]);
    fi;
    result.intervals := result.intervals + 1;
    if excess = 0 then
      result.tight := result.tight + 1;
    fi;
  od;
  return result;
end);

expected := [10, 13, 32, 13, 2, 4];
for degree in [5..10] do
  result := CheckSquarefreeSymmetricIntervals(degree);
  if result.intervals <> expected[degree-4] then
    Error("unexpected number of squarefree bottom classes: ", result);
  fi;
  Print(result, "\n");
od;
QUIT;
