"""Generate the A252668 H1 proof from the verified digit-sum witnesses."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).parent
FIRST = 3
LAST = 900
BLOCK = 30
RANGES = ((3, 407), (408, 602), (603, 760), (761, 900))


def witnesses():
    rows = [tuple(map(int, line.split())) for line in (HERE / 'witnesses.txt').read_text().splitlines()]
    if [n for n, _, _ in rows] != list(range(FIRST, LAST + 1)):
        raise ValueError(f'expected every index from {FIRST} through {LAST}')
    return rows


def emit_checks(rows, first, last):
    print('private theorem rank2 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three')
    for n, p, k in rows:
        if n > last:
            break
        print(f'''private theorem rank{n} : Nat.nth Nat.Prime {n - 1} = {p} :=
  primeStep_sound rank{n - 1} (by decide +kernel)''')
        if n < first:
            continue
        digits = str(5 ** k)
        if sum(map(int, digits)) % p:
            raise ValueError(f'digit sum at exponent {k} is not divisible by {p}')
        leaves = (len(digits) + 15) // 16
        fuel = (leaves - 1).bit_length()
        print(f'''set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness{n} : claim {n} := witness {k} {fuel} rank{n} (by decide) (by decide +kernel)''')


def emit_solution(first_index, last_index, target):
    starts = list(range(first_index, last_index + 1, BLOCK))
    for i, first in enumerate(starts):
        end = min(first + BLOCK - 1, last_index)
        print(f'''\nprivate theorem block{i} (n : ℕ) (hl : {first} ≤ n) (hu : n ≤ {end}) : claim n := by
  interval_cases n''')
        for n in range(first, end + 1):
            print(f'  · exact witness{n}')
    print(f'''\ntheorem OMA.solution : {target} := by
  intro n hn hu
  obtain ⟨j, hj, hl, hh⟩ : ∃ j ≤ {len(starts) - 1},
      {first_index} + j * {BLOCK} ≤ n ∧ n < {first_index} + (j + 1) * {BLOCK} :=
    ⟨(n - {first_index}) / {BLOCK}, by omega, by omega, by omega⟩
  interval_cases j''')
    for i in range(len(starts)):
        print(f'  · exact block{i} n (by omega) (by omega)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', type=int, choices=range(1, 5), help='generate a single range of the reduction')
    part = parser.parse_args().part
    sys.set_int_max_str_digits(0)
    module = 'R_oeis_a252668_R1'
    first, last = RANGES[part - 1] if part else (FIRST, LAST)
    template = (HERE / 'digits.lean.in').read_text()
    if part:
        template = template.replace(f'import OMAReductions.{module}', f'import OMAReductions.{module}_H1_R1', 1)
        module += '_H1_R1'
    print(template)
    emit_checks(witnesses(), first, last)
    emit_solution(first, last, f'OMA.{module}.H{part or 1}')


if __name__ == '__main__':
    main()
