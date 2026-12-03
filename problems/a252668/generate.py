"""Generate the A252668 H1 proof from the verified digit-sum witnesses."""
from pathlib import Path
import sys

HERE = Path(__file__).parent
FIRST = 3
LAST = 900
BLOCK = 30


def witnesses():
    rows = [tuple(map(int, line.split())) for line in (HERE / 'witnesses.txt').read_text().splitlines()]
    if [n for n, _, _ in rows] != list(range(FIRST, LAST + 1)):
        raise ValueError(f'expected every index from {FIRST} through {LAST}')
    return rows


def emit_checks(rows):
    print('private theorem rank2 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three')
    for n, p, k in rows:
        digits = str(5 ** k)
        if sum(map(int, digits)) % p:
            raise ValueError(f'digit sum at exponent {k} is not divisible by {p}')
        leaves = (len(digits) + 15) // 16
        fuel = (leaves - 1).bit_length()
        print(f'''private theorem rank{n} : Nat.nth Nat.Prime {n - 1} = {p} :=
  primeStep_sound rank{n - 1} (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness{n} : claim {n} := witness {k} {fuel} rank{n} (by decide) (by decide +kernel)''')


def emit_solution():
    starts = list(range(FIRST, LAST + 1, BLOCK))
    for i, first in enumerate(starts):
        end = min(first + BLOCK - 1, LAST)
        print(f'''\nprivate theorem block{i} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {end}) : claim n := by
  interval_cases n''')
        for n in range(first, end + 1):
            print(f'  · exact witness{n}')
    print(f'''\ntheorem OMA.solution : OMA.R_oeis_a252668_R1.H1 := by
  intro n hn hu
  obtain ⟨j, hj, hl, hh⟩ : ∃ j ≤ {len(starts) - 1},
      {FIRST} + j * {BLOCK} ≤ n ∧ n < {FIRST} + (j + 1) * {BLOCK} :=
    ⟨(n - {FIRST}) / {BLOCK}, by omega, by omega, by omega⟩
  interval_cases j''')
    for i in range(len(starts)):
        print(f'  · exact block{i} n (by omega) (by omega)')


def main():
    sys.set_int_max_str_digits(0)
    print((HERE / 'digits.lean.in').read_text())
    emit_checks(witnesses())
    emit_solution()


if __name__ == '__main__':
    main()
