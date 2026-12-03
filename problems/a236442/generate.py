"""Generate the Lean witness proof for A236442, n = 3 through 1,000."""
import argparse
from functools import cache
from itertools import islice
from pathlib import Path
from subprocess import check_output

END = 1000
ROW_BLOCK = 96
PRIME_BLOCK = 48
PRIME_VALUE_CHUNK = 64
CASE_BLOCK = 25
GROUP_SIZE = 10
HERE = Path(__file__).parent


@cache
def factors(n):
    reply = check_output(["factor", str(n)], text=True)
    return tuple(map(int, reply.split(":", 1)[1].split()))


def prime(n):
    return n == 2 or (n > 2 and pow(2, n - 1, n) == 1 and factors(n) == (n,))


def add_part(row, part):
    for n in range(part, len(row)):
        row[n] += row[n - part]


def partition_data():
    total = [1] + [0] * END
    odd = total.copy()
    for part in range(1, END + 1):
        add_part(total, part)
        if part % 2:
            add_part(odd, part)
    return total, odd


def find_witnesses(total, odd):
    repeated = [t - q for t, q in zip(total, odd)]
    witnesses = {}
    for n in range(3, END + 1):
        candidates = sorted((odd[k] + repeated[n - k], k) for k in range(1, n))
        value, k = next((value, k) for value, k in candidates if prime(value))
        witnesses[n] = (k, n - k, value)
    return witnesses


@cache
def prime_dependencies(p):
    if p < 100:
        return frozenset([p])
    return frozenset([p]).union(*(prime_dependencies(q) for q in set(factors(p - 1))))


def reuse_prime_dependencies(total, odd, baseline):
    q_width = max(k for k, _, _ in baseline.values())
    p_width = max(m for _, m, _ in baseline.values())
    seen = set()
    witnesses = {}
    for n in baseline:
        candidates = sorted(
            (odd[k] + total[n - k] - odd[n - k], k)
            for k in range(max(1, n - p_width), min(n - 1, q_width) + 1)
        )
        eligible = ((p, k) for p, k in candidates if p < 2**64 and (p in seen or prime(p)))
        p, k = min(islice(eligible, 4), key=lambda item: (
            len(prime_dependencies(item[0]) - seen), item[0]
        ))
        seen.update(prime_dependencies(p))
        witnesses[n] = (k, n - k, p)
    return witnesses


def emit_rows(tag, width, odd_only, expected, row_block):
    flag = str(odd_only).lower()
    print(f"private theorem {tag}0 : rowCorrect {flag} {width} 0 (initialRow {width}) :=")
    print(f"  initialRow_correct {flag} {width}")
    row = [1] + [0] * width
    previous = 0
    endpoints = [*range(row_block, width, row_block), width]
    for part in range(1, width + 1):
        if not odd_only or part % 2:
            add_part(row, part)
        if part not in endpoints:
            continue
        print(f"private def {tag}row{part} : List ℕ := [")
        for i in range(0, len(row), 12):
            values = ", ".join(map(str, row[i:i + 12]))
            print(f"  {values}{',' if i + 12 < len(row) else ']'}")
        print(f"""set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem {tag}{part} : rowCorrect {flag} {width} {part} {tag}row{part} :=
  rowStep (len := {part - previous}) {tag}{previous} (by decide +kernel)""")
        previous = part
    if row != expected[:width + 1]:
        raise ValueError(f"{tag} rows differ from the independent full-width counts")


def emit_primes(witnesses):
    indices = {}
    values = []
    entries = []

    def add_prime(p):
        if p in indices:
            return indices[p]
        a = 0
        dependencies = []
        if p >= 100:
            ps = factors(p - 1)
            dependencies = [add_prime(q) for q in ps]
            a = next(
                a for a in range(2, p)
                if pow(a, p - 1, p) == 1
                and all(pow(a, (p - 1) // q, p) != 1 for q in set(ps))
            )
        index = len(values)
        indices[p] = index
        values.append(p)
        entries.append((a, dependencies))
        return index

    for _, _, p in witnesses.values():
        add_prime(p)

    chunks = []
    for start in range(0, len(values), PRIME_VALUE_CHUNK):
        name = f"primeValuesChunk{len(chunks)}"
        chunks.append(name)
        chunk = values[start:start + PRIME_VALUE_CHUNK]
        print(f"private def {name} : Array ℕ := #[")
        for offset in range(0, len(chunk), 12):
            batch = chunk[offset:offset + 12]
            end = "]" if offset + len(batch) == len(chunk) else ","
            print("  " + ", ".join(map(str, batch)) + end)
    print("private def primeValues : Array (Array ℕ) := #[" + ", ".join(chunks) + "]")
    print("private theorem prime0 : primePrefix primeValues 0 := primePrefix_zero primeValues")
    for start in range(0, len(entries), PRIME_BLOCK):
        batch = entries[start:start + PRIME_BLOCK]
        end = start + len(batch)
        print(f"private def primeRows{start} : List (ℕ × List ℕ) := [")
        for i, (base, dependencies) in enumerate(batch):
            print(f"  ({base}, {dependencies}){']' if i + 1 == len(batch) else ','}")
        print(f"""set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime{end} : primePrefix primeValues {end} :=
  primeRows_sound primeValues {start} primeRows{start} prime{start} (by decide +kernel)""")
    return indices, len(values)


def emit_cases(witnesses, prime_indices, prime_count, q_width, p_width):
    print(f"""
private def claim (n : ℕ) : Prop :=
  ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (q k + r m).Prime

private theorem w (n k m i : ℕ)
    (check : 0 < k ∧ 0 < m ∧ k + m = n ∧ k ≤ {q_width} ∧ m ≤ {p_width} ∧ i < {prime_count} ∧
      oddrow{q_width}[k]! + (totalrow{p_width}[m]! - oddrow{q_width}[m]!) = primeValue primeValues i) : claim n := by
  obtain ⟨hk, hm, he, hkq, hmp, hi, hsum⟩ := check
  have hmq : m ≤ {q_width} := by omega
  have hq := q_eq_row hkq hkq odd{q_width}
  have hr := r_eq_rows hmp hmq hmp hmq total{p_width} odd{q_width}
  exact ⟨k, m, hk, hm, he, by rw [hq, hr, hsum]; exact prime{prime_count} i hi⟩""")
    starts = list(range(3, END + 1, CASE_BLOCK))
    for block, first in enumerate(starts):
        last = min(first + CASE_BLOCK - 1, END)
        print(f"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block{block} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {last}) :
    claim n := by
  interval_cases n""")
        for n in range(first, last + 1):
            k, m, p = witnesses[n]
            print(f"  · exact w {n} {k} {m} {prime_indices[p]} (by decide)")

    group_count = (len(starts) + GROUP_SIZE - 1) // GROUP_SIZE
    for group in range(group_count):
        first = group * GROUP_SIZE
        last = min(first + GROUP_SIZE, len(starts)) - 1
        print(f"""
private theorem g{group} (n b : ℕ) (hl : {first} ≤ b) (hu : b ≤ {last})
    (hn₁ : {CASE_BLOCK} * b + 3 ≤ n) (hn₂ : n ≤ {CASE_BLOCK} * b + {CASE_BLOCK + 2})
    (hn : n ≤ {END}) : claim n := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact block{block} n (by omega) (by omega)")

    print(f"""
theorem OMA.solution : OMA.R_oeis_a236442_R1.H1 := by
  intro n hn hmax
  change claim n
  let b := (n - 3) / {CASE_BLOCK}
  let g := b / {GROUP_SIZE}
  have hlo : {CASE_BLOCK} * b + 3 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ {CASE_BLOCK} * b + {CASE_BLOCK + 2} := by dsimp [b]; omega
  have hb₁ : {GROUP_SIZE} * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ {GROUP_SIZE} * g + {GROUP_SIZE - 1} := by dsimp [g]; omega
  have hb₃ : b < {len(starts)} := by dsimp [b]; omega
  have hg : g < {group_count} := by dsimp [g]; omega
  clear_value g b
  interval_cases g""")
    for group in range(group_count):
        print(f"  · exact g{group} n b (by omega) (by omega) hlo hhi hmax")


def main(row_block, reuse_primes):
    total, odd = partition_data()
    witnesses = find_witnesses(total, odd)
    if reuse_primes:
        witnesses = reuse_prime_dependencies(total, odd, witnesses)
    q_width = max(k for k, _, _ in witnesses.values())
    p_width = max(m for _, m, _ in witnesses.values())
    if p_width > q_width:
        raise ValueError("The odd table must cover both witness arguments")

    template = (HERE / "partition-count.lean.in").read_text()
    print(template.split("private def addPart", 1)[0], end="")
    permitted = template.split("private def permitted", 1)[1].split("private theorem countTable_size", 1)[0]
    print("private def permitted" + permitted, end="")
    semantics = template.split("private theorem partitionCount_restricted", 1)[1].split("private theorem q_eq_table", 1)[0]
    print("private theorem partitionCount_restricted" + semantics, end="")
    print((HERE / "list-count.lean.in").read_text())
    print((HERE / "lucas.lean.in").read_text().split("private theorem primesNil", 1)[0], end="")
    lucas = (HERE / "lucas.lean.in").read_text().split("private theorem prime_mem_factors", 1)[1]
    print("private theorem prime_mem_factors" + lucas, end="")
    print((HERE / "prime-table.lean.in").read_text())
    emit_rows("total", p_width, False, total, row_block)
    emit_rows("odd", q_width, True, odd, row_block)
    prime_indices, prime_count = emit_primes(witnesses)
    emit_cases(witnesses, prime_indices, prime_count, q_width, p_width)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row-block", type=int, default=ROW_BLOCK)
    parser.add_argument("--reuse-primes", action="store_true", help="prefer witnesses with certified prime factors")
    args = parser.parse_args()
    if args.row_block <= 0:
        parser.error("--row-block must be positive")
    main(args.row_block, args.reuse_primes)
