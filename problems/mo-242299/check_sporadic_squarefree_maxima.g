if LoadPackage("ctbllib", "1.3.11") <> true then
  Error("CTblLib 1.3.11 or newer is required");
fi;

BindGlobal("ScreenSporadicSquarefreeMaxima", function()
  local names, candidates, name, table, maxima, subgroupName, subgroupTable,
        index, primes, eligible;
  names := [
    "M11", "M12", "M22", "M23", "M24",
    "J1", "J2", "J3", "J4", "HS", "McL", "He", "Ru", "Suz", "O'N",
    "Co1", "Co2", "Co3", "Fi22", "Fi23", "Fi24'", "HN", "Ly", "Th",
    "B", "M"
  ];
  candidates := [];
  for name in names do
    table := CharacterTable(name);
    if not HasMaxes(table) then Error("missing maximal subgroup list", name); fi;
    maxima := Maxes(table);
    eligible := [];
    for subgroupName in maxima do
      subgroupTable := CharacterTable(subgroupName);
      index := Size(table) / Size(subgroupTable);
      if not IsInt(index) or index <= 1 then Error("invalid index", name); fi;
      primes := FactorsInt(index);
      if Length(primes) = Length(Set(primes)) then
        Add(eligible, [subgroupName, index]);
      fi;
    od;
    if not IsEmpty(eligible) then
      Add(candidates, name);
      Print(name, ": ", eligible, "\n");
    fi;
  od;
  if candidates <> ["M11", "M12", "M22", "M23", "M24", "J1"] then
    Error("unexpected list of surviving sporadic groups", candidates);
  fi;
  Print("Twenty sporadic groups have no maximal subgroup of squarefree index\n");
end);

ScreenSporadicSquarefreeMaxima();
QUIT;
