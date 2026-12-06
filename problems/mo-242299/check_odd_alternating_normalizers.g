# The higher-degree projection cases follow from the primitive and block checks.
BindGlobal("OddSquarefreeIndex", function(group, subgroup)
  local index, primes;
  index := Index(group, subgroup);
  primes := FactorsInt(index);
  return IsOddInt(index) and Length(primes) = Length(Set(primes));
end);

BindGlobal("AllowedProjectionIndex", function(index)
  local primes, oddPrimes;
  primes := FactorsInt(index);
  oddPrimes := Filtered(primes, prime -> prime <> 2);
  return Number(primes, prime -> prime = 2) <= 2 and
      Length(oddPrimes) = Length(Set(oddPrimes));
end);

exceptions := [];
for degree in [2..8] do
  symmetric := SymmetricGroup(degree);
  for cls in ConjugacyClassesSubgroups(symmetric) do
    subgroup := Representative(cls);
    projectionIndex := Index(symmetric, subgroup);
    if not AllowedProjectionIndex(projectionIndex) or
        not IsTransitive(subgroup, [1..degree]) then
      continue;
    fi;

    oddIndex := OddSquarefreeIndex(symmetric, subgroup);
    normalizerIndex := Index(Normalizer(symmetric, subgroup), subgroup);
    if ForAny(FactorsInt(normalizerIndex), prime -> prime > 3) or
        (oddIndex and normalizerIndex > 1) then
      Error("symmetric normalizer exception: ", [degree, subgroup, normalizerIndex]);
    fi;

    for kernelClass in ConjugacyClassesSubgroups(subgroup) do
      kernel := Representative(kernelClass);
      if not IsNormal(subgroup, kernel) then
        continue;
      fi;
      quotientOrder := Index(subgroup, kernel);
      primes := FactorsInt(quotientOrder);
      if AllowedProjectionIndex(projectionIndex * quotientOrder) and
          ForAny(primes, prime -> prime > 3) then
        Error("inadmissible common quotient: ", [degree, subgroup, quotientOrder]);
      fi;
      if oddIndex and Length(primes) = Length(Set(primes)) then
        if not quotientOrder in [1,2,6] or
            (quotientOrder = 6 and IsSubgroup(kernel, DerivedSubgroup(subgroup))) then
          Error("odd-index symmetric quotient exception: ", [degree, subgroup, kernel]);
        fi;
      fi;
    od;
  od;

  alternating := AlternatingGroup(degree);
  for cls in ConjugacyClassesSubgroups(alternating) do
    subgroup := Representative(cls);
    if OddSquarefreeIndex(alternating, subgroup) and
        IsTransitive(subgroup, [1..degree]) then
      normalizerIndex := Index(Normalizer(alternating, subgroup), subgroup);
      if normalizerIndex > 1 then
        Add(exceptions, [degree, Size(subgroup), Index(alternating, subgroup),
                         normalizerIndex]);
      fi;
    fi;
  od;
od;

if exceptions <> [[4,4,3,3]] then
  Error("unexpected odd-index alternating normalizers: ", exceptions);
fi;
Print("Verified the transitive projection and normalizer cases.\n");
QUIT;
