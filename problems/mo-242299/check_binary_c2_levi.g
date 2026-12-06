BindGlobal("CheckBinaryC2Levi", function()
  local field, group, shortRoot, longRoot, extraRoot, swap, basis, sylow,
        map, permutationGroup, onSubspace, spaces, kernel, bits,
        permutationKernel, interval, overgroups, overgroup, checked;

  field := GF(2);
  group := Sp(4,2);
  shortRoot := IdentityMat(4,field);
  shortRoot[1][2] := One(field);
  shortRoot[4][3] := One(field);
  longRoot := IdentityMat(4,field);
  longRoot[2][4] := One(field);
  extraRoot := IdentityMat(4,field);
  extraRoot[1][3] := One(field);

  # GAP pairs the first basis vector with the fourth and the second with the third.
  swap := PermutationMat((3,4),4,field);
  shortRoot := shortRoot^swap;
  longRoot := longRoot^swap;
  extraRoot := extraRoot^swap;
  if not ForAll([shortRoot,longRoot,extraRoot], g -> g in group) then
    Error("the root matrices do not preserve GAP's symplectic form");
  fi;
  sylow := Group(shortRoot,longRoot,extraRoot);
  if Size(sylow) <> 16 or extraRoot in DerivedSubgroup(group) then
    Error("unexpected Sylow order or long-root parity");
  fi;

  map := IsomorphismPermGroup(group);
  permutationGroup := Image(map);
  basis := IdentityMat(4,field);
  onSubspace := function(space, element)
    return VectorSpace(field,List(BasisVectors(Basis(space)), v -> v*element));
  end;
  spaces := Concatenation(
    Orbit(group,VectorSpace(field,[basis[1]]),onSubspace),
    Orbit(group,VectorSpace(field,basis{[1,2]}),onSubspace)
  );
  if Length(spaces) <> 30 then
    Error("unexpected number of isotropic spaces");
  fi;

  checked := 0;
  for kernel in MaximalSubgroupClassReps(sylow) do
    if Index(sylow,kernel) <> 2 then Error("unexpected Sylow maximal subgroup"); fi;
    if extraRoot in kernel then
      bits := List([shortRoot,longRoot], g -> Position([true,false],g in kernel)-1);
      permutationKernel := Image(map,kernel);
      interval := IntermediateSubgroups(permutationGroup,permutationKernel);
      overgroups := Concatenation([permutationKernel],interval.subgroups);
      for overgroup in overgroups do
        if not ForAny(spaces, space -> ForAll(GeneratorsOfGroup(overgroup),
               g -> onSubspace(space,PreImagesRepresentative(map,g)) = space)) then
          Error("an extra-free kernel has a proper nonparabolic overgroup",bits);
        fi;
      od;
      checked := checked + 1;
    fi;
  od;
  if checked <> 3 then Error("unexpected extra-free kernel count"); fi;
  Print("Sp(4,2): all proper overgroups of the three extra-free kernels fix an isotropic space\n");
end);

CheckBinaryC2Levi();
QUIT;
