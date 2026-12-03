"""Generate Lean layer checks for the numeric A284516 closure certificate."""

import argparse
from itertools import zip_longest
from pathlib import Path

from assemble_policy import SOURCE, bit_domain_source
from export_lean_tables import decode
from pack_closure_indexes import closure_indexes, numeric_slots, pack_slot_dictionaries


def cases_for_digits(indexes, digits):
    unique = {}
    schedules = {}
    for digit in digits:
        frontier = indexes[11 * digit:11 * (digit + 1)][::-1]
        cases = []
        for depth in range(10):
            key = (depth, depth == digit, frontier[depth + 1], frontier[depth])
            unique.setdefault(key, (len(unique), digit))
            cases.append(unique[key])
        schedules[digit] = (frontier, cases)
    return unique, schedules


def merge_chosen_frontiers(indexes, digits):
    """Share the relation below the layer where the digit was chosen."""
    frontiers = [indexes[11 * digit:11 * (digit + 1)][::-1] for digit in range(10)]
    merged = []
    for depth in range(10):
        chosen = [frontiers[digit][depth] for digit in digits if depth <= digit]
        merged.append(tuple(
            tuple(sorted({target for slot in slots for target in slot}))
            for slots in zip_longest(*chosen, fillvalue=())
        ))
    return [
        merged[depth] if digit in digits and depth <= digit else frontiers[digit][depth]
        for digit in range(10) for depth in range(10, -1, -1)
    ]


def emit_data(layers, root, block_rows, identifiers, packed_slots):
    parts = [
        """import IndexedClosure

namespace A284516ClosureData
open DiagramPreimage DiagramPreimage.Replay IndexedClosure
""",
        bit_domain_source(layers, root, block_rows, numeric=True, indexed=True),
    ]
    if packed_slots:
        dictionaries, references = pack_slot_dictionaries(identifiers)
        for bits, blocks in dictionaries.items():
            data = [f"({width}, {value:#x})" for width, value in blocks]
            groups = [f"(fun _ => #[{', '.join(data[start:start + 16])}])"
                      for start in range(0, len(data), 16)]
            parts.append(f"private def words{bits} : Array (Unit → Array (Nat × Nat)) := #[{', '.join(groups)}]")
        for identifier, (bits, count, ref_bits, packets) in references.items():
            data = ", ".join(hex(value) if value else "0" for value in packets)
            parts.append(
                f"def slots{identifier} : PairSlots := "
                f"PairSlots.packed {bits} {count} {ref_bits} words{bits} #[{data}]"
            )
    else:
        for slots, identifier in identifiers.items():
            data = numeric_slots(slots)
            packets = ", ".join(hex(value) if value else "0" for value in data["packets"])
            parts.append(f'def slots{identifier} : PairSlots := PairSlots.literal {data["bits"]} #[{packets}]')
    reads = "\n".join(
        f"  | {depth}, id => if id = 0 ∨ {len(layer)} ≤ id - 1 then #[] else readLayer{depth} (id - 1)"
        for depth, layer in enumerate(layers)
    )
    cases = " ∨ ".join(f"depth = {depth}" for depth in range(10))
    branches = " | ".join(["rfl"] * 10)
    proofs = "\n".join(
        f"  · exact tables.child_of_indexed_layer {depth} {len(layer)} id field readLayer{depth} rfl"
        for depth, layer in enumerate(layers)
    )
    parts.append(f"""def read : Nat → Nat → Row
{reads}
  | _, _ => #[]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem agrees (depth : Nat) (inside : depth < 10) (id field : Nat) :
    tables.child depth id field = (read depth id)[field]?.getD 0 := by
  have cases : {cases} := by omega
  rcases cases with {branches}
{proofs}

end A284516ClosureData
""")
    return "\n\n".join(parts)


def join_blocks(blocks, join):
    if len(blocks) == 1:
        return blocks[0]
    split = len(blocks) // 2
    start, size, left = join_blocks(blocks[:split], join)
    middle, next_size, right = join_blocks(blocks[split:], join)
    total = size + next_size
    return start, total, f"({join} {start} {size} {next_size} {middle} {total} rfl rfl {left} {right})"


def emit_case(identifier, digit, depth, source, target, identifiers, part_slots,
              kernel_decide, separate_blocks):
    left, right = identifiers[source], identifiers[target]
    call = f"(digitFieldMap {digit}) {depth} (read {depth}) slots{left} slots{right}"
    sections = ["""import A284516ClosureData
import Mathlib.Tactic.IntervalCases

namespace A284516ClosureData
open DiagramPreimage IndexedClosure
"""]
    if separate_blocks:
        sections.append(f"private abbrev c{identifier} := checkPart {call}")
        blocks = []
        for start in range(0, max(1, len(source)), part_slots):
            name = f"b{identifier}_{len(blocks)}"
            count = min(part_slots, len(source) - start)
            sections.append(
                f"private theorem {name} : c{identifier} {start} {count} = true := by decide +kernel"
            )
            blocks.append((start, count, name))
        join = f"j{identifier}"
        if len(blocks) > 1:
            sections.append(f"private abbrev {join} := @checkPart_append {call}")
        _, _, proof = join_blocks(blocks, join)
        sections.append(f"theorem checked{identifier} : c{identifier} 0 {len(source)} = true :=\n  {proof}")
        sections.append("end A284516ClosureData\n")
        return "\n".join(sections)
    group_slots = 8 * part_slots
    reduce_part = "repeat' (first | (cbv; done) | apply checkPart_halves (by decide))"
    if kernel_decide:
        reduce_part = "decide +kernel"
    ranges = []
    for start in range(0, len(source), group_slots):
        count = min(group_slots, len(source) - start)
        blocks, remainder = divmod(count, part_slots)
        name = f"range{identifier}_{start}" if len(source) > group_slots else f"checked{identifier}"
        visibility = "private " if len(source) > group_slots else ""
        block_proof = (f"interval_cases block <;> {reduce_part}" if blocks
                       else "exact (Nat.not_lt_zero _ bound).elim")
        sections.append(f"""set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
{visibility}theorem {name} : checkPart {call} {start} {count} = true := by
  apply checkPart_blocks_from {call} {start} {part_slots} {blocks} {remainder}
  · intro block bound
    {block_proof}
  · {reduce_part}
""")
        ranges.append((start, count, name))
    if len(ranges) > 1:
        sections.append(f"""set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked{identifier} : checkPart {call} 0 {len(source)} = true := by""")
        previous = ranges[0][2]
        for start, count, name in ranges[1:]:
            combined = f"through{start + count}"
            sections.append(f"  have {combined} := checkPart_join {call} 0 {start} {count} {previous} {name}")
            previous = combined
        sections.append(f"  exact {previous}\n")
    sections.append("end A284516ClosureData\n")
    return "\n".join(sections)


def emit_closed(digits, schedules, identifiers, root, check_modules):
    imports = "\n".join(f"import {name}" for name in check_modules)
    sections = [f"""{imports}

namespace A284516ClosureData
open DiagramPreimage DiagramPreimage.Replay IndexedClosure
"""]
    cases = " ∨ ".join(f"depth = {depth}" for depth in range(10))
    branches = " | ".join(["rfl"] * 10)
    for digit in digits:
        frontier, checks = schedules[digit]
        entries = "\n".join(f"  | {d} => slots{identifiers[slots]}" for d, slots in enumerate(frontier))
        proofs = []
        for depth, (identifier, representative) in enumerate(checks):
            if representative == digit:
                proofs.append(f"  · exact checked{identifier}")
            else:
                proofs.append(
                    f"  · exact Eq.mp (congrArg (· = true) (checkPart_digit_congr {representative} "
                    f"{digit} {depth} _ _ _ _ _ (by decide))) checked{identifier}"
                )
        sections.append(f"""def frontier{digit} : Nat → PairSlots
{entries}
  | _ => PairSlots.literal 1 #[]

set_option maxRecDepth 8192 in
theorem passes{digit} (depth : Nat) (inside : depth < 10) :
    checkPart (digitFieldMap {digit}) depth (read depth) (frontier{digit} (depth + 1))
      (frontier{digit} depth) 0 (frontier{digit} (depth + 1)).size = true := by
  have cases : {cases} := by omega
  rcases cases with {branches}
{chr(10).join(proofs)}

theorem closed{digit} (source dest : Fields digitWidth 10)
    (edge : move (digitFieldMap {digit}) source = some dest)
    (member : tables.eval {root} source = true) : tables.eval {root} dest = true :=
  closed_of_parts tables {root} (digitFieldMap {digit}) read frontier{digit}
    agrees (by constructor <;> decide) (by cbv) passes{digit} source dest edge member
""")
    if len(digits) == 10:
        final_cases = "\n".join(f"  · exact closed{digit} source dest edge member" for digit in range(10))
        sections.append(f"""theorem closed (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (edge : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval {root} source = true) : tables.eval {root} dest = true := by
  obtain ⟨digit, bound⟩ := chosen
  interval_cases digit
{final_cases}
""")
    sections.append("end A284516ClosureData\n")
    return "\n".join(sections)


def standalone_model():
    source = (SOURCE / "DiagramPreimage.lean").read_text()
    sections = (
        ("def Fields :", "inductive Diagram"),
        ("abbrev FieldMap", "def Diagram.eval"),
        ("def move (fields", "/-- Assemble the layered tuple"),
        ("abbrev Tables", "/-- The largest valid reference"),
        ("theorem Tables.eval_imp_of_simulation", "/-- The diagonal field map"),
        ("theorem Tables.child_of_indexed_layer", "/-- Use a row lookup"),
        ("def digitWidth", "/-- Encode an age"),
    )
    declarations = []
    for start, end in sections:
        first = source.index(start)
        declarations.append(source[first:source.index(end, first)].rstrip())
    return "\n\n".join((
        "namespace DiagramPreimage\n\nvariable (width : Nat → Nat)",
        "\n\n".join(declarations).replace("ℕ", "Nat"),
        "namespace Replay\nabbrev Row := Array Nat\nend Replay\n\nend DiagramPreimage",
    ))


def emit_standalone(output, modules):
    parts = ["import Mathlib.Tactic.IntervalCases", standalone_model()]
    sources = [(SOURCE / "IndexedClosure.lean"), (output / "A284516ClosureData.lean")]
    sources.extend(output / f"{name}.lean" for name in modules)
    sources.append(output / "A284516ClosureClosed.lean")
    for source in sources:
        body = (line for line in source.read_text().splitlines() if not line.startswith("import "))
        parts.append("\n".join(body).strip())
    (output / "A284516ClosureStandalone.lean").write_text("\n\n".join(parts) + "\n")


def export_bundle(certificate, output, digits, block_rows, part_slots, *,
                  standalone=False, packed_slots=False, kernel_decide=False, separate_blocks=False,
                  merge_frontiers=False, dense_first=False):
    layers, root = decode(certificate.read_bytes())
    indexes = closure_indexes(layers, root)
    if merge_frontiers:
        indexes = merge_chosen_frontiers(indexes, digits)
    unique, schedules = cases_for_digits(indexes, digits)
    identifiers = {}
    for frontier, _ in schedules.values():
        for slots in frontier:
            identifiers.setdefault(slots, len(identifiers))
    output.mkdir(parents=True, exist_ok=True)
    (output / "A284516ClosureData.lean").write_text(
        emit_data(layers, root, block_rows, identifiers, packed_slots)
    )
    modules = []
    costs = []
    for (depth, _, source, target), (identifier, digit) in unique.items():
        name = f"A284516ClosureCheck{identifier}"
        (output / f"{name}.lean").write_text(
            emit_case(identifier, digit, depth, source, target, identifiers, part_slots,
                      kernel_decide, separate_blocks)
        )
        modules.append(name)
        if dense_first:
            cost = sum(map(len, source)) * (2 * depth + 3) * max(1, max(map(len, target), default=0))
            costs.append((cost, identifier, name))
    (output / "A284516ClosureClosed.lean").write_text(
        emit_closed(digits, schedules, identifiers, root, modules)
    )
    if standalone:
        ordered = [name for _, _, name in sorted(costs, reverse=True)] if dense_first else modules
        emit_standalone(output, ordered)
    return len(unique), len(identifiers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--digit", type=int, choices=range(10), action="append",
                        help="check only this digit, repeat to select multiple digits")
    parser.add_argument("--block-rows", type=int, default=4)
    parser.add_argument("--part-slots", type=int, default=64)
    parser.add_argument("--standalone", action="store_true", help="also emit a single-file closure assembly")
    parser.add_argument("--packed-slots", action="store_true", help="share compressed target slot dictionaries")
    parser.add_argument("--kernel-decide", action="store_true", help="check each block with decide +kernel")
    parser.add_argument("--separate-blocks", action="store_true", help="check each block in its own kernel theorem")
    parser.add_argument("--merge-frontiers", action="store_true", help="share relations after selecting a digit")
    parser.add_argument("--dense-first", action="store_true", help="check the densest standalone layers first")
    args = parser.parse_args()
    if args.block_rows < 1 or args.part_slots < 1:
        parser.error("block and part sizes must be positive")
    digits = list(dict.fromkeys(args.digit)) if args.digit else list(range(10))
    checks, indexes = export_bundle(args.certificate, args.output, digits, args.block_rows, args.part_slots,
                                    standalone=args.standalone, packed_slots=args.packed_slots,
                                    kernel_decide=args.kernel_decide, separate_blocks=args.separate_blocks,
                                    merge_frontiers=args.merge_frontiers, dense_first=args.dense_first)
    print(f"{checks} layer checks, {indexes} frontier indexes")
