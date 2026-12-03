"""Generate a Lean certificate from the OEIS A248044 b-file."""
from math import factorial, isqrt
from pathlib import Path
import sys


def prime_counts(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    counts = [0]
    for is_prime in sieve:
        counts.append(counts[-1] + is_prime)
    return counts


def main(source):
    table = dict(
        tuple(map(int, line.split()))
        for line in source.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    )
    witnesses = {n: table[n] for n in range(1, 501)}
    targets = sorted({n + 1 for n in witnesses} | {m + 1 for m in witnesses.values()})
    counts = prime_counts(targets[-1] - 1)
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    print(template.replace("FACTORIAL_LITERAL", str(factorial(647))))
    print("private theorem pi_0 : Nat.primeCounting' 0 = 0 := rfl")
    lo = 0
    for target in targets:
        while lo < target:
            end = min(lo + 500, target)
            delta = counts[end] - counts[lo]
            print(f"""
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pi_{end} : Nat.primeCounting' {end} = {counts[end]} :=
  checkedStep {lo} {end - lo} {counts[lo]} {delta} (by decide) pi_{lo} (by decide)""")
            lo = end

    for n, m in witnesses.items():
        print(f"""
private theorem witness_{n} : claim {n} :=
  checkedWitness {n} {m} {counts[n+1]} {counts[m+1]} (by decide)
    pi_{n+1} pi_{m+1} (by decide)""")

    for block in range(50):
        start = 10 * block + 1
        print(f"""
private theorem block_{block} (n : ℕ) (hl : {start} ≤ n) (hu : n ≤ {start+9}) :
    claim n := by
  interval_cases n""")
        for n in range(start, start + 10):
            print(f"  · exact witness_{n}")
    print("""
theorem OMA.solution : OMA.R_oeis_a248044_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 10
  have hb : b < 50 := by dsimp [b]; omega
  have hl : 10 * b + 1 ≤ n := by dsimp [b]; omega
  have hu : n ≤ 10 * b + 10 := by dsimp [b]; omega
  change claim n
  clear_value b
  interval_cases b""")
    for block in range(50):
        print(f"  · exact block_{block} n (by omega) (by omega)")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
