BindGlobal("CheckQuadraticSylowDeficiency", function()
  local group, sylow, borel, parabolics, subgroup, bound, containingRadical,
        overgroup, checked, sylowMaximals, largeMaximals;

  group := PSL(3,4);
  largeMaximals := Filtered(MaximalSubgroupClassReps(group), h -> Size(h) mod 32 = 0);
  if List(largeMaximals, h -> Index(group,h)) <> [21,21] then
    Error("unexpected maximal subgroups with large defining 2-part");
  fi;

  sylow := SylowSubgroup(group,2);
  borel := Normalizer(group,sylow);
  parabolics := Filtered(IntermediateSubgroups(group,sylow).subgroups,
                         h -> Index(group,h) = 21);
  if Length(parabolics) <> 2 then Error("unexpected parabolic count"); fi;

  checked := 0;
  sylowMaximals := MaximalSubgroupClassReps(sylow);
  for subgroup in sylowMaximals do
    if Index(sylow,subgroup) <> 2 then Error("unexpected Sylow maximal subgroup"); fi;
    containingRadical := Filtered(parabolics, h -> IsSubgroup(subgroup,PCore(h,2)));
    if Length(containingRadical) > 1 then Error("both radicals in one Sylow maximal subgroup"); fi;
    bound := borel;
    if Length(containingRadical) = 1 then bound := containingRadical[1]; fi;

    for overgroup in Concatenation([subgroup],
        IntermediateSubgroups(group,subgroup).subgroups,[group]) do
      if Size(overgroup) mod Size(sylow) = 0 then
        if not IsSubgroup(overgroup,sylow) then Error("incorrect full-Sylow branch"); fi;
      elif not IsSubgroup(bound,overgroup) then
        Error("incorrect deficient branch");
      fi;
      checked := checked + 1;
    od;
  od;
  return [Length(sylowMaximals),checked];
end);

BindGlobal("CheckPrimeRadical", function(prime)
  local group, point, radical, degree, plane, planes, above, bottom, index,
        factors, eligible, overgroup, choices, closure, checked;

  group := PSL(3,prime);
  point := Stabilizer(group,1);
  radical := PCore(point,prime);
  degree := prime^2 + prime + 1;
  plane := First(MaximalSubgroupClassReps(group),
                  h -> Index(group,h) = degree and not IsConjugate(group,h,point));
  if plane = fail or Size(radical) <> prime^2 then Error("unexpected parabolic setup"); fi;

  planes := Filtered(AsList(ConjugacyClassSubgroups(group,plane)),
                     h -> IsSubgroup(h,radical));
  above := Concatenation([radical], IntermediateSubgroups(group,radical).subgroups,[group]);
  checked := 0;
  for bottom in above do
    index := Index(group,bottom);
    factors := FactorsInt(index);
    if index mod prime <> 0 or Length(factors) <> Length(Set(factors)) then continue; fi;
    eligible := Filtered(planes,h -> IsSubgroup(h,bottom));
    if Length(eligible) > 2 then Error("too many containing plane parabolics"); fi;

    for overgroup in above do
      if not IsSubgroup(overgroup,bottom) or overgroup = group or
          IsSubgroup(point,overgroup) then
        continue;
      fi;
      choices := Filtered(eligible,h -> IsSubgroup(h,overgroup));
      if Length(choices) <> 1 then Error("incorrect outside-parabolic branch"); fi;
      closure := NormalClosure(choices[1],SylowSubgroup(choices[1],prime));
      if not IsSubgroup(overgroup,closure) or
          Index(ClosureGroup(bottom,closure),bottom) mod (prime*(prime+1)) <> 0 then
        Error("incorrect parabolic index");
      fi;
    od;
    checked := checked + 1;
  od;
  return [Length(above),checked];
end);

if CheckQuadraticSylowDeficiency() <> [15,114] or
    CheckPrimeRadical(3) <> [64,10] or CheckPrimeRadical(5) <> [485,70] then
  Error("unexpected counts in the PSL3 Sylow-deficiency checks");
fi;
Print("Verified the PSL3 Sylow-deficiency branches over fields of sizes 3, 4 and 5.\n");
QUIT;
