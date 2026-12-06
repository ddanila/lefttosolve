# Enumerate squarefree-index intervals up to conjugacy of the bottom subgroup.
BindGlobal("CheckSquarefreeSymmetricIntervals", function(degree)
  local group, cls, bottom, index, primes, count, excess, result;

  group := SymmetricGroup(degree);
  result := rec(degree := degree, intervals := 0, tight := 0, exceptions := 0);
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
      if not (index = 6 and count = 6 and
          ((degree = 3 and Size(bottom) = 1) or
           (degree = 4 and Size(bottom) = 4 and IsNormal(group, bottom)))) then
        Error("unexpected cyclic-bound exception: ", [degree, index, count]);
      fi;
      result.exceptions := result.exceptions + 1;
    fi;
    result.intervals := result.intervals + 1;
    if excess = 0 then
      result.tight := result.tight + 1;
    fi;
  od;
  return result;
end);

for degree in [1..4] do
  result := CheckSquarefreeSymmetricIntervals(degree);
  if result.exceptions <> Number([3,4], d -> d = degree) then
    Error("unexpected exceptional interval count: ", result);
  fi;
  Print(result, "\n");
od;

expected := [10, 13, 32, 13, 2, 4];
for degree in [5..10] do
  result := CheckSquarefreeSymmetricIntervals(degree);
  if result.intervals <> expected[degree-4] then
    Error("unexpected number of squarefree bottom classes: ", result);
  fi;
  Print(result, "\n");
od;
QUIT;
