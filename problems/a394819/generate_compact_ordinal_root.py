"""Emit the grouped nine-block data for the asymmetric Faro certificate."""

import argparse

from generate_ordinal_certificate import encode_deltas, ordinal_certificate


def representative_chunks(representatives, chunk_size=24):
    for start in range(0, len(representatives) - 1, chunk_size):
        first, *rest = representatives[start:start + chunk_size + 1]
        yield f"repChunk {first} {len(rest)} {encode_deltas(rest, first):#x}"


def duplicate_chunks(duplicates, delta_targets=False):
    size = 48
    for start in range(0, len(duplicates), size):
        batch = duplicates[start:start + size]
        first, last = batch[0][0], batch[-1][0]
        if delta_targets:
            first_target, *rest = [target for _, target in batch]
            payload = encode_deltas(rest, first_target)
            yield f"dupChunk {first} {last - first + 1} {len(batch)} {first_target} {payload:#x}"
        else:
            targets = sum(target << (16 * index) for index, (_, target) in enumerate(batch))
            yield f"dupChunk {first} {last - first + 1} {len(batch)} {targets:#x}"


def emit(width, use_cache, sections, rep_chunk_size=24, delta_targets=False, sparse_cache=False,
         local_source_bits=False):
    children = f"FaroNineRecursiveChildrenW{width}"
    namespace = f"FaroCompactRootGroupsW{width}"
    count, reps, duplicates = ordinal_certificate(9, width)
    print(f"import {children}")
    cache = f"FaroWidth{'Six' if width == 6 else 'Seven'}Cache"
    if sparse_cache:
        print("import FaroWidthSevenSparseCache")
    elif use_cache:
        print(f"import {cache}")
    print(f"\nopen A394819 {children}\nnamespace {namespace}\n")
    if sparse_cache:
        print("def eval := FaroWidthSevenSparseCache.join 9\n")
    else:
        print(f"def eval := packedJoinAtOrdinalWith {width} 9 (ordinalEncodedRowSize fields)")
        lookup = (f"ordinalEncodedKeyAtCached {width} 6 fields {cache}.key 8"
                  if use_cache else f"ordinalEncodedKeyAt {width} fields 8")
        print(f"  ({lookup})\n")

    if width == 6:
        print("def repChunk (first count payload : Nat) : List Nat :=")
        print("  first :: decodeOrdinalDeltas count first payload\n")
        entries = list(representative_chunks(reps, rep_chunk_size))
        group_size = 5
    else:
        if not delta_targets and count > 2**16:
            raise ValueError("duplicate target does not fit its 16-bit field")
        mask = sum(1 << ordinal for ordinal, _ in duplicates)
        print(f"def sourceMask : Nat := {mask:#x}\n")
        if delta_targets:
            print("def dupChunk (first span count firstTarget payload : Nat) : List (Nat × Nat) :=")
            if local_source_bits:
                print("  let mask := (sourceMask >>> first) % 2^span")
                print("  (((List.range span).filter mask.testBit).map (· + first)).zip")
            else:
                print("  (((List.range span).map (· + first)).filter sourceMask.testBit).zip")
            print("    (firstTarget :: decodeOrdinalDeltas (count - 1) firstTarget payload)\n")
        else:
            print("def dupChunk (first span count payload : Nat) : List (Nat × Nat) :=")
            print("  (((List.range span).map (· + first)).filter sourceMask.testBit).zip")
            print("    (decodeOrdinalFields 16 count payload)\n")
        entries = list(duplicate_chunks(duplicates, delta_targets))
        group_size = 4

    groups = []
    for start in range(0, len(entries), group_size):
        name = f"group{start // group_size}"
        groups.append(name)
        chunk_terms = ",\n  ".join(entries[start:start + group_size])
        print(f"def {name} := [\n  {chunk_terms}]")
    if sections == 1:
        print(f"\ndef groups := [{', '.join(groups)}]")
    else:
        size = (len(groups) + sections - 1) // sections
        for index, start in enumerate(range(0, len(groups), size)):
            print(f"def part{index} := [{', '.join(groups[start:start + size])}]")
        parts = " ++ ".join(f"part{index}" for index in range(sections))
        print(f"def groups := {parts}")
    print("def chunks := groups.flatten")
    print(f"\nend {namespace}")


def emit_reversed_packed_54():
    print("def reversedPacked54 (key : Nat) : Nat :=")
    # Reverse 64 nibbles by exchanging adjacent groups, then drop the ten padding nibbles.
    for stage in range(6):
        group_size = 1 << stage
        shift = 4 * group_size
        mask = sum(15 << (4 * index) for index in range(64) if index & group_size == 0)
        print(f"  let key := ((key &&& {mask:#x}) <<< {shift}) ||| ((key >>> {shift}) &&& {mask:#x})")
    print("  key >>> 40")


def emit_checks(width, use_cache, sections, fast_order=False, shortcut_order=False, sparse_cache=False,
                indexed_groups=False):
    namespace = f"FaroCompactRootVerifyW{width}"
    print(f"import FaroCompactRootGroupsW{width}")
    print("import FaroOrdinalBridge")
    print("import FaroConcatFactors")
    if shortcut_order:
        print("import FaroWidthSixOrderedRows")
    print(f"open A394819 FaroCompactRootGroupsW{width} FaroNineRecursiveChildrenW{width}")
    print(f"namespace {namespace}")
    print("set_option maxRecDepth 100000")
    print("set_option maxHeartbeats 0")
    if width == 6:
        comparison_key = "packedLexKey 54"
        if fast_order:
            emit_reversed_packed_54()
            comparison_key = "reversedPacked54"
        if shortcut_order:
            print("""def valid := fun (chunk : List Nat) => decide (chunk.IsChain (fun a b =>
  checkOrdinalOrder 6 9 (ordinalEncodedRowSize fields) (FaroWidthSixOrderedRows.childKey 9) a b = true))""")
        else:
            print("def valid := fun (chunk : List Nat) => decide "
                  f"((chunk.map (fun o => {comparison_key} (eval o))).IsChain (· < ·))")
    elif use_cache:
        print("def valid := checkOrdinalJoinDuplicatesWith fields 9 eval")
    else:
        print("def valid := checkRecursiveJoinDuplicates 7 9 fields")

    if indexed_groups:
        _, _, witnesses = ordinal_certificate(9, width)
        group_count = (len(witnesses) + 191) // 192
        print(f"""theorem group_index_checked (index : Nat) (inside : index < groups.length) :
    groups[index]!.all valid = true := by
  change index < {group_count} at inside
  interval_cases index <;> decide +kernel
theorem group_checked : ∀ group ∈ groups, group.all valid = true := by
  intro group member
  obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
  simpa only [getElem!_pos groups index inside] using group_index_checked index inside""")
    elif sections == 1:
        print("""theorem all_groups_checked : groups.all (fun group => group.all valid) = true := by
  simp only [groups, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel""")
    else:
        for index in range(sections):
            print(f"""theorem part{index}_checked : part{index}.all (fun group => group.all valid) = true := by
  simp only [part{index}, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' first | apply And.intro | decide +kernel""")
        print("""theorem all_groups_checked : groups.all (fun group => group.all valid) = true := by
  simp only [groups, List.all_append, Bool.and_eq_true]""")
        checks = " | ".join(f"exact part{index}_checked" for index in range(sections))
        print(f"  repeat' first | {checks} | apply And.intro")
    if not indexed_groups:
        print("""theorem group_checked : ∀ group ∈ groups, group.all valid = true :=
  List.all_eq_true.mp all_groups_checked""")
    print("""theorem chunk_checked : ∀ chunk ∈ chunks, valid chunk = true := by
  intro chunk member
  obtain ⟨group, inGroups, inGroup⟩ := List.mem_flatten.mp member
  exact List.all_eq_true.mp (group_checked group inGroups) chunk inGroup""")
    if width == 6:
        sound_parameter = """
    (sound : ∀ size, 0 < size → size ≤ 8 →
      ((ordinalEncodedRows 6 fields)[size]!).toList ⊆ (packedJoinTable 6 size)[size]!)""" if shortcut_order else ""
        sound_proof = """    let key := FaroWidthSixOrderedRows.childKey 9
    have chain : chunk.IsChain (fun a b =>
        checkOrdinalOrder 6 9 (ordinalEncodedRowSize fields) key a b = true) :=
      of_decide_eq_true (chunk_checked chunk member)
    change (chunk.map (fun o => packedLexKey (9 * 6)
      (packedJoinAtOrdinalWith 6 9 (ordinalEncodedRowSize fields) key o))).IsChain (· < ·)
    exact checkOrdinalOrder_chain_sound
      (fun _ _ checked => checkOrdinalOrder_sound_of_encoded_rows (by decide) (by decide) fields
        key (FaroWidthSixOrderedRows.matching 9)
        (fun size pos smaller => sound size pos (by omega))
        (fun size pos smaller => FaroWidthSixOrderedRows.ordered sound size pos (by omega)) checked)
      chain""" if shortcut_order else \
            "    exact of_decide_eq_true (chunk_checked chunk member)"
        ordered_break = "\n    " if shortcut_order else " "
        print(f"""def representatives := mergeOverlappingJoinChunks chunks
theorem length_checked : representatives.length = 41430 := by decide +kernel
theorem overlap : chunks.IsChain (fun a b => a.getLast? = b.head?) := by decide +kernel
theorem bounds : representatives.all (fun o => decide (o < 56876)) = true := by decide +kernel
theorem ordered{sound_parameter} :{ordered_break}(representatives.map (fun o => {comparison_key} (eval o))).IsChain (· < ·) := by
  apply chain_mergeOverlappingJoinChunks _ chunks
  · intro chunk member
    have sizes : chunks.all (fun c => decide (1 < c.length)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp sizes chunk member)
  · intro chunk member
{sound_proof}
  · exact overlap""")
    else:
        print("""def duplicates := chunks.flatten
theorem checked : checkDuplicateJoinOrdinals eval duplicates = true :=
  checkDuplicateJoinOrdinals_flatten _ _ (fun chunk member =>""")
        if use_cache:
            agreement = "(FaroWidthSevenSparseCache.join_eq 9)" if sparse_cache else "FaroWidthSevenCache.eval_eq"
            print(f"""    checkOrdinalJoinDuplicatesWith_sound 7 9 fields eval {agreement} chunk
      (chunk_checked chunk member))""")
        else:
            print("    checkRecursiveJoinDuplicates_sound 7 9 fields chunk (chunk_checked chunk member))")
        print("""theorem sources : joinOrdinalMask (duplicates.map Prod.fst) = sourceMask := by decide +kernel
theorem targets : duplicates.all (fun p => decide (p.2 < 57220) && !sourceMask.testBit p.2) = true := by decide +kernel
theorem retained : ((List.range 57220).filter (fun o => !sourceMask.testBit o)).length = 41430 := by decide +kernel""")
    print(f"end {namespace}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(6, 7))
    parser.add_argument("--checks", action="store_true", help="emit the verification module")
    parser.add_argument("--cache", action="store_true", help="use the verified child cache")
    parser.add_argument("--sections", type=int, choices=(1, 4), default=1,
                        help="split root verification into this many sections")
    ordering = parser.add_mutually_exclusive_group()
    ordering.add_argument("--fast-order", action="store_true",
                          help="reverse the packed width-six keys with fixed masks")
    ordering.add_argument("--shortcut-order", action="store_true",
                          help="use the certified width-six child ordering shortcut")
    parser.add_argument("--rep-chunk-size", type=int, default=24,
                        help="adjacent comparisons per width-six representative chunk")
    parser.add_argument("--delta-targets", action="store_true",
                        help="encode width-seven duplicate targets as first differences")
    parser.add_argument("--sparse-cache", action="store_true",
                        help="read width-seven keys from the verified partial cache")
    parser.add_argument("--local-source-bits", action="store_true",
                        help="decode width-seven source ordinals using a local mask slice")
    parser.add_argument("--indexed-groups", action="store_true",
                        help="check width-seven groups by index")
    args = parser.parse_args()
    if args.fast_order and (not args.checks or args.width != 6):
        parser.error("--fast-order requires width 6 and --checks")
    if args.shortcut_order and (not args.checks or not args.cache or args.width != 6):
        parser.error("--shortcut-order requires width 6, --checks and --cache")
    if args.rep_chunk_size < 1 or (args.rep_chunk_size != 24 and (args.checks or args.width != 6)):
        parser.error("a positive --rep-chunk-size other than 24 requires width-six data output")
    if args.delta_targets and (args.checks or args.width != 7):
        parser.error("--delta-targets requires width-seven data output")
    if args.sparse_cache and (not args.cache or args.width != 7):
        parser.error("--sparse-cache requires width 7 and --cache")
    if args.local_source_bits and not args.delta_targets:
        parser.error("--local-source-bits requires --delta-targets")
    if args.indexed_groups and (not args.checks or args.width != 7 or args.sections != 1):
        parser.error("--indexed-groups requires width-seven checks in one section")
    if args.checks:
        emit_checks(args.width, args.cache, args.sections, args.fast_order, args.shortcut_order,
                    args.sparse_cache, args.indexed_groups)
    else:
        emit(args.width, args.cache, args.sections, args.rep_chunk_size, args.delta_targets,
             args.sparse_cache, args.local_source_bits)
