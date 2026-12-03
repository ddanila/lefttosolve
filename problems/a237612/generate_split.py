"""Generate one of the four Lean certificates for the A237612 reduction."""
import argparse
from math import factorial, isqrt
from pathlib import Path
import sys

from generate import CASE_BLOCK, CHECKPOINT_GAP, END, GROUP_SIZE, LIMIT, witness_data

MODULE = "OMA.R_oeis_a237612_R1_H1_R1"
ANCHORS = (0, 1_000_000, 2_000_000, 3_000_000)
MIDDLE = (459, 652, 688, 781, 918, 978, 991)
MIDDLE_SET = "({" + ", ".join(map(str, MIDDLE)) + "} : Finset ℕ)"
LAST = 938


def emit_checkpoints(counts, targets, lo=0, multiline=False, count_mode="plain"):
    if not targets:
        return
    if lo == 0:
        print("private theorem c0 : Nat.primeCounting' 0 = 0 := rfl")
    start = lo + CHECKPOINT_GAP
    if multiline:
        start = (lo // CHECKPOINT_GAP + 1) * CHECKPOINT_GAP
    endpoints = targets | set(range(start, max(targets), CHECKPOINT_GAP))
    prior = lo
    anchor = f"(h : Nat.primeCounting' {lo} = {counts[lo]}) " if lo else ""
    for end in sorted(endpoints):
        step = "step"
        if count_mode == "wheel" and prior % 30 == 0 and end % 30 == 0:
            step = "wheelStep"
        elif count_mode != "plain":
            step = "pairedStep"
        prev = f"c{prior}"
        if lo:
            prev = "h" if prior == lo else f"{prev} h"
        signature = f"private theorem c{end} {anchor}:"
        conclusion = f"Nat.primeCounting' {end} = {counts[end]} :="
        sep = "\n    " if multiline else " "
        print(f"""set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
{signature}{sep}{conclusion}
  {step} ({prev}) (by decide)
""")
        prior = end


def witness_call(n, witness, anchored):
    k, root, p, endpoint = witness
    count = f"(c{endpoint} h)" if anchored else f"c{endpoint}"
    if k <= n:
        return f"wLower {n} {k} {root} {count} (by decide)"
    return f"w {n} {k} {root} c{p} {count} (by decide)"


def emit_small_cases(witnesses, subrange=None, direct=False):
    start = (subrange - 1) * 250 + 1 if subrange else 1
    end = subrange * 250 if subrange else END
    case_goal = "claim n" if direct else "eligible n → claim n"
    if not direct:
        print(f"private def eligible (n : ℕ) : Prop := n ∉ {MIDDLE_SET} ∧ n ≠ {LAST}")
    starts = list(range(start, end + 1, CASE_BLOCK))
    for block, first in enumerate(starts):
        last = min(first + CASE_BLOCK - 1, end)
        print(f"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block{block} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {last}) :
    {case_goal} := by
  interval_cases n""")
        for n in range(first, last + 1):
            if n in witnesses:
                intro = "" if direct else "intro _; "
                print(f"  · {intro}exact {witness_call(n, witnesses[n], False)}")
            else:
                print("  · simp [eligible]")

    group_count = (len(starts) + GROUP_SIZE - 1) // GROUP_SIZE
    for group in range(group_count):
        first = group * GROUP_SIZE
        last = min(first + GROUP_SIZE, len(starts)) - 1
        print(f"""
private theorem g{group} (n b : ℕ) (hb : {first} ≤ b) (hu : b ≤ {last})
    (hl : {CASE_BLOCK} * b + {start} ≤ n) (hh : n ≤ {CASE_BLOCK} * b + {start + CASE_BLOCK - 1}) :
    {case_goal} := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact block{block} n (by omega) (by omega)")

    target = f"{MODULE}_H1_R1.H{subrange}" if subrange else f"{MODULE}.H1"
    if direct:
        target = "OMA.R_oeis_a237612_R1.H1"
    print(f"\ntheorem OMA.solution : {target} := by")
    if not direct and (subrange is None or subrange == 4):
        print(f"  refine ⟨c{ANCHORS[1]}, ?_⟩")
    arguments = "" if direct else " hm he"
    print(f"""  intro n hn hmax{arguments}
  change claim n
  let b := (n - {start}) / {CASE_BLOCK}
  let g := b / {GROUP_SIZE}
  have hlo : {CASE_BLOCK} * b + {start} ≤ n := by dsimp [b]; omega
  have hhi : n ≤ {CASE_BLOCK} * b + {start + CASE_BLOCK - 1} := by dsimp [b]; omega
  have hb₁ : {GROUP_SIZE} * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ {GROUP_SIZE} * g + {GROUP_SIZE - 1} := by dsimp [g]; omega
  have hb₃ : b < {len(starts)} := by dsimp [b]; omega
  have hg : g < {group_count} := by dsimp [g]; omega
  clear_value g b
  interval_cases g""")
    for group in range(group_count):
        eligibility = "" if direct else " ⟨hm, he⟩"
        print(f"  · exact g{group} n b (by omega) (by omega) hlo hhi{eligibility}")


def main(source, step, subrange=None, count_mode="plain", h4_part=None, small_gcd=False, direct=False):
    sys.set_int_max_str_digits(0)
    witnesses, counts = witness_data(source)
    parts = (
        {n for n in witnesses if n not in MIDDLE and n != LAST},
        set(MIDDLE),
        set(),
        {LAST},
    )
    lo = ANCHORS[step - 1]
    hi = ANCHORS[step] if step < 4 else LIMIT + 1
    selected = {n: witnesses[n] for n in sorted(parts[step - 1])}
    if direct:
        selected = witnesses
        lo, hi = 0, LIMIT + 1
    if not all(lo < endpoint <= hi for _, _, _, endpoint in selected.values()):
        raise ValueError(f"Witness outside the count segment for H{step}")
    if subrange:
        selected = {n: w for n, w in selected.items() if (subrange - 1) * 250 < n <= subrange * 250}
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    if not direct:
        template = template.replace(
            "import OMAReductions.R_oeis_a237612_R1",
            "import OMAReductions.R_oeis_a237612_R1_H1_R1",
            1,
        )
    if subrange:
        template = template.replace(
            "import OMAReductions.R_oeis_a237612_R1_H1_R1",
            "import OMAReductions.R_oeis_a237612_R1_H1_R1_H1_R1",
            1,
        )
    if small_gcd:
        low_code = Path(__file__).with_name("small-prime.lean.in").read_text()
        template = template.replace("private def quickPrime", low_code + "private def quickPrime", 1)
        template = template.replace("if x < 1963 then decide x.Prime", "if x < 1963 then lowPrime x", 1)
        a, b = template.split("private theorem quickPrime_eq", 1)
        b = b.replace("  · rfl", "  · exact lowPrime_eq x (by omega)", 1)
        template = a + "private theorem quickPrime_eq" + b
    if count_mode != "plain":
        pair_code = Path(__file__).with_name("paired-count.lean.in").read_text()
        if count_mode == "wheel":
            pair_code += Path(__file__).with_name("wheel-count.lean.in").read_text()
        head, rest = template.split("open OMA.S_", 1)
        template = head + pair_code + "open OMA.S_" + rest
    if h4_part:
        template = template.replace(
            "import OMAReductions.R_oeis_a237612_R1_H1_R1",
            "import OMAReductions.R_oeis_a237612_R1_H1_R1_H4_R1",
            1,
        )
    if step == 3 or h4_part:
        template = template.split("open OMA.S_", 1)[0]
    print(template.replace("FACTORIAL_LITERAL", str(factorial(isqrt(LIMIT)))),
          end="" if h4_part else "\n")
    rank_targets = {p for n, (k, _, p, _) in selected.items() if k > n}
    count_targets = {endpoint for _, _, _, endpoint in selected.values()}
    if subrange is None or subrange == 4:
        count_targets.add(hi)
    if h4_part == 1:
        emit_checkpoints(counts, count_targets, lo, count_mode=count_mode)
        print(f"theorem OMA.solution : {MODULE}_H4_R1.H1 := fun h => c{hi} h")
        return
    if h4_part == 2:
        emit_checkpoints(counts, rank_targets, count_mode=count_mode)
        print(f"theorem OMA.solution : {MODULE}_H4_R1.H2 := c{selected[LAST][2]}")
        return
    if lo:
        emit_checkpoints(counts, rank_targets, count_mode=count_mode)
        emit_checkpoints(counts, count_targets, lo, multiline=step == 3, count_mode=count_mode)
    else:
        emit_checkpoints(counts, rank_targets | count_targets, count_mode=count_mode)

    if step == 1:
        emit_small_cases(selected, subrange, direct)
    elif step == 2:
        print(f"""
theorem OMA.solution : {MODULE}.H2 := by
  intro h
  refine ⟨c{hi} h, ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with {' | '.join(['rfl'] * len(selected))}""")
        for n, witness in selected.items():
            print(f"  · exact {witness_call(n, witness, True)}")
    elif step == 3:
        print(f"\ntheorem OMA.solution : {MODULE}.H3 := by\n  intro h\n  exact c{hi} h")
    else:
        print(f"theorem OMA.solution : {MODULE}.H4 := by")
        print("  intro h")
        print(f"  exact {witness_call(LAST, selected[LAST], True)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path)
    parser.add_argument("step", type=int, choices=range(1, 5))
    parser.add_argument("--subrange", type=int, choices=range(1, 5))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--paired", dest="count_mode", action="store_const", const="paired")
    mode.add_argument("--wheel", dest="count_mode", action="store_const", const="wheel")
    parser.set_defaults(count_mode="plain")
    parser.add_argument("--h4-part", type=int, choices=(1, 2))
    parser.add_argument("--small-gcd", action="store_true")
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    if args.subrange and args.step != 1:
        parser.error("--subrange is available only for step 1")
    if args.h4_part and args.step != 4:
        parser.error("--h4-part is available only for step 4")
    if args.direct and (args.step != 1 or args.subrange or args.h4_part):
        parser.error("--direct requires step 1 without a subrange")
    main(args.bfile, args.step, args.subrange, args.count_mode, args.h4_part, args.small_gcd, args.direct)
