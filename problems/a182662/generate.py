"""Generate the Lean witness certificate for OEIS A182662 R1.H1."""
from math import factorial, isqrt
from pathlib import Path

MAX_INDEX = 3000
PRIMALITY_LIMIT = 82_009


def prime_data(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    primes = [0]
    counts = [0]
    for number, flag in enumerate(sieve):
        if flag:
            primes.append(number)
        counts.append(len(primes) - 1)
    return sieve, primes, counts


def witnesses(sieve, primes):
    result = {}
    for n in range(1, MAX_INDEX + 1):
        if 12 % n == 0:
            continue
        for p in primes[1:]:
            if p >= n:
                raise ValueError(f"No witness for {n}")
            r = primes[n - p]
            midpoint = 3 * (p + r)
            if midpoint + 1 < len(sieve) and sieve[midpoint - 1] and sieve[midpoint + 1]:
                result[n] = (p, r)
                break
    return result


def main():
    sieve, primes, counts = prime_data(PRIMALITY_LIMIT)
    rows = witnesses(sieve, primes)
    targets = sorted({r for _, r in rows.values()})
    endpoints = sorted(set(targets) | set(range(250, targets[-1], 250)))
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    print(template.replace("FACTORIAL_LITERAL", str(factorial(isqrt(PRIMALITY_LIMIT)))))
    print("private theorem p0 : Nat.primeCounting' 0 = 0 := rfl")
    previous = 0
    for end in endpoints:
        print(f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p{end} : Nat.primeCounting' {end} = {counts[end]} :=
  step p{previous} (by decide)""")
        previous = end

    for block in range(100):
        first = 30 * block + 1
        last = first + 29
        print(f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b{block} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {last}) :
    claim n := by
  interval_cases n""")
        for n in range(first, last + 1):
            if n in rows:
                p, r = rows[n]
                print(f"  · exact w {n} {p} {r} p{r} (by decide)")
            else:
                print("  · intro hn; exact (hn (by decide)).elim")

    for group in range(10):
        first = 10 * group
        last = first + 9
        print(f"""
private theorem g{group} (n b : ℕ) (hb : {first} ≤ b) (hu : b ≤ {last})
    (hl : 30 * b + 1 ≤ n) (hh : n ≤ 30 * b + 30) :
    claim n := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact b{block} n (by omega) (by omega)")

    print("""
theorem OMA.solution : OMA.R_oeis_a182662_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 30
  let g := b / 10
  have hg : g < 10 := by dsimp [g, b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hn₁ : 30 * b + 1 ≤ n := by dsimp [b]; omega
  have hn₂ : n ≤ 30 * b + 30 := by dsimp [b]; omega
  change claim n
  clear_value g b
  interval_cases g""")
    for group in range(10):
        print(f"  · exact g{group} n b (by omega) (by omega) hn₁ hn₂")


if __name__ == "__main__":
    main()
