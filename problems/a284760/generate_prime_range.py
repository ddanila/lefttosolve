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
    args = parser.parse_args()
    if not (5 <= args.first <= args.last and args.batch_size > 0):
        parser.error('require 5 <= first <= last and a positive batch size')
    args.output.mkdir(parents=True, exist_ok=True)
    name = f'PrimeRange{args.first}_{args.last}'
    seeds = list(prime_seeds(args.first, args.last))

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

theorem {part}_checked : {part}.all PrimeShortlistSeed.check = true := by
  decide +kernel
''')
        parts.append(part)

    joined = ' ++ '.join(parts) or '[]'
    checks = ', '.join(part + '_checked' for part in parts)
    check_proof = f'simp only [seeds, List.all_append, {checks}, Bool.true_and]' if parts else 'rfl'
    emit(name, [f'{name}_{part}' for part in parts] or ['PrimeShortlist'], f'''def seeds : List PrimeShortlistSeed := {joined}

private theorem checked : seeds.all PrimeShortlistSeed.check = true := by
  {check_proof}

private theorem covers : ∀ p : Fin {args.last + 1}, {args.first} ≤ p.val → p.val.Prime →
    p.val ∈ seeds.map PrimeShortlistSeed.p := by
  decide +kernel

theorem excluded (n p : ℕ) [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n)
    (hfirst : {args.first} ≤ p) (hlast : p ≤ {args.last}) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) :=
  not_quartic_zero_of_checked_seeds n p seeds checked
    (covers ⟨p, Nat.lt_succ_of_le hlast⟩ hfirst Fact.out) hn ho hpn

#print axioms excluded
''')


if __name__ == '__main__':
    main()
