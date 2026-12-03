"""Generate a Lean certificate for A237712 on 6 through 2,000."""
from itertools import accumulate
from math import factorial, isqrt
from pathlib import Path

START = 6
END = 2_000
LIMIT = 155_657
CHECKPOINT_GAP = 250
CASE_BLOCK = 25
GROUP_SIZE = 10


def witness_data():
    sieve = bytearray(b"\x01") * (LIMIT + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((LIMIT - p * p) // p + 1)
    counts = list(accumulate(sieve, initial=0))
    witnesses = {}
    for n in range(START, END + 1):
        for k in range(1, n):
            product = k * n
            if product > LIMIT:
                raise ValueError(f"No witness in range for {n}")
            value = product + counts[product + 1]
            if value <= LIMIT and sieve[value]:
                witnesses[n] = k
                break
        else:
            raise ValueError(f"No witness for {n}")
    return witnesses, counts


def main():
    witnesses, counts = witness_data()
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    print(template.replace("FACTORIAL_LITERAL", str(factorial(isqrt(LIMIT)))))
    targets = {k * n + 1 for n, k in witnesses.items()}
    endpoints = targets | set(range(CHECKPOINT_GAP, max(targets), CHECKPOINT_GAP))
    print("private theorem c0 : Nat.primeCounting' 0 = 0 := rfl")
    previous = 0
    for end in sorted(endpoints):
        print(f"""set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c{end} : Nat.primeCounting' {end} = {counts[end]} :=
  step c{previous} (by decide)""")
        previous = end

    starts = list(range(START, END + 1, CASE_BLOCK))
    for block, first in enumerate(starts):
        last = min(first + CASE_BLOCK - 1, END)
        print(f"""
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block{block} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {last}) :
    claim n := by
  interval_cases n""")
        for n in range(first, last + 1):
            k = witnesses[n]
            print(f"  · exact w {n} {k} c{k * n + 1} (by decide)")

    group_count = (len(starts) + GROUP_SIZE - 1) // GROUP_SIZE
    for group in range(group_count):
        first = group * GROUP_SIZE
        last = min(first + GROUP_SIZE, len(starts)) - 1
        print(f"""
private theorem g{group} (n b : ℕ) (hb : {first} ≤ b) (hu : b ≤ {last})
    (hl : {CASE_BLOCK} * b + {START} ≤ n)
    (hh : n ≤ {CASE_BLOCK} * b + {START + CASE_BLOCK - 1})
    (hmax : n ≤ {END}) : claim n := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact block{block} n (by omega) (by omega)")

    print(f"""
theorem OMA.solution : OMA.R_oeis_a237712_R1.H1 := by
  intro n hn hmax
  change claim n
  let b := (n - {START}) / {CASE_BLOCK}
  let g := b / {GROUP_SIZE}
  have hlo : {CASE_BLOCK} * b + {START} ≤ n := by dsimp [b]; omega
  have hhi : n ≤ {CASE_BLOCK} * b + {START + CASE_BLOCK - 1} := by dsimp [b]; omega
  have hb₁ : {GROUP_SIZE} * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ {GROUP_SIZE} * g + {GROUP_SIZE - 1} := by dsimp [g]; omega
  have hb₃ : b < {len(starts)} := by dsimp [b]; omega
  have hg : g < {group_count} := by dsimp [g]; omega
  clear_value g b
  interval_cases g""")
    for group in range(group_count):
        print(f"  · exact g{group} n b (by omega) (by omega) hlo hhi hmax")


if __name__ == "__main__":
    main()
