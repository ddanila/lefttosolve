#!/usr/bin/env python3
"""Propose generator certificates for a bounded prime range.

Compile PrimeShortlist first and put the output directory on LEAN_PATH.
Compile the printed Lean sources in order. Lean checks the prime coverage,
generator orders, and square-to-cube exclusions independently.
"""

import argparse
from math import isqrt
from pathlib import Path


def prime_factors(n):
    factors = []
    for divisor in range(2, isqrt(n) + 1):
        while n % divisor == 0:
            factors.append(divisor)
            n //= divisor
        if divisor * divisor > n:
            break
    if n > 1:
        factors.append(n)
    return factors


def prime_seeds(first, last):
    for p in range(first, last + 1):
        if prime_factors(p) != [p]:
            continue
        factors = prime_factors(p - 1)
        divisors = sorted(set(factors))
        generator = next(g for g in range(2, p)
                         if all(pow(g, (p - 1) // q, p) != 1 for q in divisors))
        yield f'  ⟨{p}, {generator}, {factors}⟩'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('output', type=Path)
    parser.add_argument('--batch-size', type=int, default=5)
    parser.add_argument('--direct-powers', action='store_true',
                        help='use the original square checker instead of its verified recurrence')
    args = parser.parse_args()
    if not (5 <= args.first <= args.last and args.batch_size > 0):
        parser.error('require 5 <= first <= last and a positive batch size')
    args.output.mkdir(parents=True, exist_ok=True)
    name = f'PrimeRange{args.first}_{args.last}'
    seeds = list(prime_seeds(args.first, args.last))
    checker = 'check' if args.direct_powers else 'checkRecurrence'
    soundness = ('not_quartic_zero_of_checked_seeds' if args.direct_powers
                 else 'not_quartic_zero_of_checked_recurrence_seeds')

    def emit(module, imports, body):
        path = args.output / f'{module}.lean'
        path.write_text(
            ''.join(f'import {dependency}\n' for dependency in imports)
            + f'\nnamespace OMA.A284760.{name}\nopen Finset\n'
            + 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
            + body + f'\nend OMA.A284760.{name}\n',
            encoding='utf-8',
        )
        print(path)

    parts = []
    for offset in range(0, len(seeds), args.batch_size):
        part = f'part{offset // args.batch_size}'
        module = f'{name}_{part}'
        entries = ',\n'.join(seeds[offset:offset + args.batch_size])
        emit(module, ['PrimeShortlist'], f'''def {part} : List PrimeShortlistSeed := [
{entries}]

theorem {part}_checked : {part}.all PrimeShortlistSeed.{checker} = true := by
  decide +kernel
''')
        parts.append(part)

    joined = ' ++ '.join(parts) or '[]'
    proof = f'{parts[0]}_checked' if parts else 'rfl'
    for part in parts[1:]:
        proof = f'append_checked _ _ ({proof}) {part}_checked'

    checks_module = f'{name}_Checks'
    emit(checks_module, [f'{name}_{part}' for part in parts] or ['PrimeShortlist'],
         f'''def seeds : List PrimeShortlistSeed := {joined}

private theorem append_checked (xs ys : List PrimeShortlistSeed)
    (hx : xs.all PrimeShortlistSeed.{checker} = true)
    (hy : ys.all PrimeShortlistSeed.{checker} = true) :
    (xs ++ ys).all PrimeShortlistSeed.{checker} = true := by
  simp only [List.all_append, hx, hy, Bool.true_and]

theorem checked : seeds.all PrimeShortlistSeed.{checker} = true :=
  {proof}
''')

    coverage_modules = []
    coverage_cases = []
    coverage_size = 32
    for first in range(args.first, args.last + 1, coverage_size):
        last = min(first + coverage_size - 1, args.last)
        module = f'{name}_Coverage{first}'
        emit(module, [checks_module], f'''private theorem covers_or : ∀ i : Fin {last - first + 1},
    {first} + i.val ∈ seeds.map PrimeShortlistSeed.p ∨ ¬ ({first} + i.val).Prime := by
  decide +kernel

theorem covered{first} (p : ℕ) (hfirst : {first} ≤ p) (hlast : p ≤ {last})
    (hp : p.Prime) : p ∈ seeds.map PrimeShortlistSeed.p := by
  have he : {first} + (p - {first}) = p := Nat.add_sub_of_le hfirst
  have hi : p - {first} < {last - first + 1} := by omega
  have hc := covers_or ⟨p - {first}, hi⟩
  change {first} + (p - {first}) ∈ seeds.map PrimeShortlistSeed.p ∨
    ¬ ({first} + (p - {first})).Prime at hc
  rw [he] at hc
  exact hc.resolve_right (fun hn => hn hp)
''')
        coverage_modules.append(module)
        lower = 'hfirst' if first == args.first else '(by omega)'
        if last == args.last:
            coverage_cases.append(f'    exact covered{first} p {lower} hlast Fact.out')
        else:
            coverage_cases.append(f'    by_cases h{last} : p ≤ {last}')
            coverage_cases.append(f'    · exact covered{first} p {lower} h{last} Fact.out')

    cases = '\n'.join(coverage_cases)
    emit(name, coverage_modules, f'''theorem excluded (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hfirst : {args.first} ≤ p)
    (hlast : p ≤ {args.last}) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  have hc : p ∈ seeds.map PrimeShortlistSeed.p := by
{cases}
  exact {soundness} n p seeds checked hc hn ho hpn

#print axioms excluded
''')


if __name__ == '__main__':
    main()
