"""Generate the Lean certificate for OEIS A179481 R1.H1."""
from math import isqrt
from pathlib import Path

LIMIT = 500
BLOCK_SIZE = 25


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def first_period(n):
    modulus = 2 * n - 1
    x = 1
    for period in range(1, n):
        difference = modulus - x
        x = difference // (difference & -difference)
        if x == 1:
            return period
    raise ValueError(f"No first return found for index {n}")


def main():
    periods = {n: first_period(n) for n in range(2, LIMIT + 1)}
    previous = {}
    high = 2
    for n, period in periods.items():
        if not prime(2 * n - 1):
            if high >= n or period > periods[high]:
                raise ValueError(f"Composite record modulus at index {n}")
            previous[n] = high
        if period > periods[high]:
            high = n

    print(Path(__file__).with_name("certificate-prefix.lean.in").read_text())
    for n in sorted(previous.keys() | set(previous.values())):
        print(f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p{n} : per {n} = {periods[n]} :=
  per_eq (by decide) (by decide +kernel)""")

    for block in range(20):
        first = 2 + BLOCK_SIZE * block
        last = min(first + BLOCK_SIZE - 1, LIMIT)
        print(f"""
private theorem b{block} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {last}) :
    claim n := by
  interval_cases n""")
        for n in range(first, last + 1):
            if n in previous:
                j = previous[n]
                print(f"  · exact covered (j := {j}) (by decide) (by decide) p{n} p{j} (by decide)")
            else:
                print("  · intro _; norm_num")

    print("""
theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 := by
  intro n hn hmax
  let b := (n - 2) / 25
  have hb : b < 20 := by dsimp [b]; omega
  have hl : 25 * b + 2 ≤ n := by dsimp [b]; omega
  have hu : n ≤ 25 * b + 26 := by dsimp [b]; omega
  change claim n
  clear_value b
  interval_cases b""")
    for block in range(20):
        print(f"  · exact b{block} n (by omega) (by omega)")


if __name__ == "__main__":
    main()
