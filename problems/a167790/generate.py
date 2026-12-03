"""Generate the Lean certificates for the first 500 primes in A167790."""
from itertools import accumulate
from math import factorial, isqrt
from pathlib import Path

LIMIT = 145_267
CASES = 500
CHECKPOINT_GAP = 250
CASE_BLOCK = 25


def prime_data():
    sieve = bytearray(b"\x01") * (LIMIT + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((LIMIT - p * p) // p + 1)
    primes = [0] + [n for n, flag in enumerate(sieve) if flag]
    counts = list(accumulate(sieve, initial=0))
    sums = list(accumulate((n * flag for n, flag in enumerate(sieve)), initial=0))
    return primes, counts, sums


def main():
    primes, counts, sums = prime_data()
    witnesses = []
    for q in primes[1:CASES + 1]:
        k, bound = next(
            (k, p + 1)
            for k, p in enumerate(primes[1:], 1)
            if sums[p + 1] > q and sums[p + 1] % q == 0
        )
        witnesses.append((q, k, bound))

    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    print(template.replace("FACTORIAL_LITERAL", str(factorial(isqrt(LIMIT)))))
    count_targets = {q for q, _, _ in witnesses} | {bound for _, _, bound in witnesses}
    sum_targets = {bound for _, _, bound in witnesses}
    for prefix, definition, lemma, targets, values in [
        ("c", "Nat.primeCounting'", "step", count_targets, counts),
        ("s", "primeSum", "sumStep", sum_targets, sums),
    ]:
        print(f"private theorem {prefix}0 : {definition} 0 = 0 := rfl")
        previous = 0
        endpoints = targets | set(range(CHECKPOINT_GAP, max(targets), CHECKPOINT_GAP))
        for end in sorted(endpoints):
            print("set_option maxRecDepth 16384 in")
            print("set_option maxHeartbeats 0 in")
            print(f"private theorem {prefix}{end} : {definition} {end} = {values[end]} :=")
            print(f"  {lemma} {prefix}{previous} (by decide)")
            previous = end

    for start in range(1, CASES + 1, CASE_BLOCK):
        end = min(start + CASE_BLOCK - 1, CASES)
        print(f"""
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem block{start} (n : ℕ) (hl : {start} ≤ n) (hu : n ≤ {end}) :
    ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k := by
  interval_cases n""")
        for n in range(start, end + 1):
            q, k, bound = witnesses[n - 1]
            print(f"  · exact checkedWitness {n} {k} c{q} c{bound} s{bound} (by decide)")

    print(f"""
theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / {CASE_BLOCK}
  have hlo : {CASE_BLOCK} * b + 1 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ {CASE_BLOCK} * b + {CASE_BLOCK} := by dsimp [b]; omega
  have hb : b < {(CASES + CASE_BLOCK - 1) // CASE_BLOCK} := by dsimp [b]; omega
  clear_value b
  interval_cases b""")
    for start in range(1, CASES + 1, CASE_BLOCK):
        print(f"  · exact block{start} n (by omega) (by omega)")


if __name__ == "__main__":
    main()
