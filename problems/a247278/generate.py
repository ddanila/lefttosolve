"""Generate a Lean certificate from the OEIS A247278 b-file."""
from math import factorial, isqrt
from pathlib import Path
import sys

LIMIT = 1_347_191
BLOCK_SIZE = 2000


def prime_data(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    primes = [0]
    counts = [0]
    for number, prime in enumerate(sieve):
        if prime:
            primes.append(number)
        counts.append(len(primes) - 1)
    return primes, counts


def main(source):
    table = dict(
        tuple(map(int, line.split()))
        for line in source.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    )
    witnesses = {n: table[n] for n in range(2, 3001)}
    primes, counts = prime_data(LIMIT)
    targets = {primes[k] for k in witnesses.values()}
    endpoints = sorted(targets | set(range(BLOCK_SIZE, max(targets), BLOCK_SIZE)))
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    print(template.replace("FACTORIAL_LITERAL", str(factorial(isqrt(LIMIT)))))
    print("private theorem p0 : Nat.primeCounting' 0 = 0 := rfl")
    previous = 0
    for end in endpoints:
        print("set_option maxRecDepth 16384 in")
        print("set_option maxHeartbeats 0 in")
        print(f"private theorem p{end} : Nat.primeCounting' {end} = {counts[end]} :=")
        print(f"  step p{previous} (by decide)")
        previous = end

    for block in range(100):
        start = 2 + 30 * block
        end = min(start + 29, 3000)
        print(f"""
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem b{block} (n : ℕ) (hl : {start} ≤ n) (hu : n ≤ {end}) :
    claim n := by
  interval_cases n""")
        for n in range(start, end + 1):
            k = witnesses[n]
            p = primes[k]
            square = n * k - p
            r = isqrt(square)
            if r * r != square:
                raise ValueError(f"Incorrect witness for {n}")
            print(f"  · exact w {n} {k} {r} p{p} (by decide)")

    for group in range(10):
        first = 10 * group
        last = first + 9
        print(f"""
private theorem g{group} (n b : ℕ) (hb : {first} ≤ b) (hu : b ≤ {last})
    (hl : 30 * b + 2 ≤ n) (hh : n ≤ 30 * b + 31) (hmax : n ≤ 3000) :
    claim n := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact b{block} n (by omega) (by omega)")

    print("""
theorem OMA.solution : OMA.R_oeis_a247278_R1.H1 := by
  intro n hn hmax
  let b := (n - 2) / 30
  let g := b / 10
  have hg : g < 10 := by dsimp [g, b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hn₁ : 30 * b + 2 ≤ n := by dsimp [b]; omega
  have hn₂ : n ≤ 30 * b + 31 := by dsimp [b]; omega
  change claim n
  clear_value g b
  interval_cases g""")
    for group in range(10):
        print(f"  · exact g{group} n b (by omega) (by omega) hn₁ hn₂ hmax")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
