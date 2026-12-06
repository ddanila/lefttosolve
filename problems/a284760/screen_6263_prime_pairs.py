#!/usr/bin/env python3
"""Propose divisor witnesses and modular-sum inputs for the 6263·q·r branch."""

import argparse
from math import isqrt
from textwrap import fill

from generate_prime_range import prime_factors

MODULUS = 6262
SURVIVOR = 3289
CHECKED_SLOT_GRIDS = {
    # floor: (first certified cutoff, grid limit, odd rows, slots, prime-floor module)
    9601: (206179581, 272543587, 3454, 3, 'PrimeBatch9600'),
    9803: (231258949, 341644353, 4341, 4, 'PrimeBatch9800'),
    10211: (264397453, 423970931, 5190, 5, 'PrimeBatch10200'),
    10427: (320022799, 500485573, 5973, 6, 'PrimeBatch10400'),
    10831: (413182573, 592076615, 6751, 7, 'PrimeBatch10800'),
    11003: (499472933, 672272297, 7463, 8, 'PrimeBatch11000'),
}
PRIME_FLOOR_MODULES = {floor: grid[-1] for floor, grid in CHECKED_SLOT_GRIDS.items()}
PRIME_FLOOR_MODULES[11213] = 'PrimeBatch11200'


def first_partner(floor, q):
    return floor + (SURVIVOR * pow(q, -1, MODULUS) - floor) % MODULUS


def scan(floor, limit):
    """Scan q ≤ r with q*r < limit, using the partner's residue class."""
    divisors = []
    pairs = []
    for q in range(floor, isqrt(limit - 1) + 1, 2):
        divisor = prime_factors(q)[0]
        if divisor < q:
            divisors.append(divisor)
            continue
        first = first_partner(floor, q)
        witness = 0
        for r in range(first, (limit - 1) // q + 1, MODULUS):
            if r < q:
                continue
            divisor = prime_factors(r)[0]
            if divisor < r:
                witness = divisor
                continue
            index = (6263 * r - 3) % (q - 1)
            modulus = q * q
            residue = sum(pow(i, index, modulus) for i in range(q)) % modulus
            pairs.append((q, r, index, modulus, residue))
        divisors.append(witness)
    return divisors, pairs


def slot_witnesses(floor, limit, slots):
    """Yield the smaller factor and a proper divisor witness per partner slot."""
    for q in range(floor, isqrt(limit - 1) + 1, 2):
        divisor = prime_factors(q)[0]
        if divisor < q:
            yield (q, *([divisor] * slots))
            continue
        first = first_partner(floor, q)
        witnesses = []
        for r in range(first, first + MODULUS * slots, MODULUS):
            divisor = prime_factors(r)[0] if q <= r and q * r < limit else r
            witnesses.append(divisor if divisor < r else 0)
        yield (q, *witnesses)


def lean_slot_screen(floor, limit, slots, pairs):
    """Emit the divisor table and Lean coverage checks for a slot grid."""
    rows = [list(row[1:]) for row in slot_witnesses(floor, limit, slots)]
    candidates = [(q, (r - first_partner(floor, q)) // MODULUS) for q, r, *_ in pairs]
    bound = f'primePairCandidates{limit}'
    size = 64
    lines = ['import Factor6263PairWindows', '', 'namespace OMA.A284760', '',
             f'def {bound} : List (ℕ × ℕ) :=',
             fill(str(candidates), 100, initial_indent='  ', subsequent_indent='   ')]
    for start in range(0, len(rows), size):
        block = rows[start:start + size]
        lines.append(f'\nprivate def slotDivisors{start} : List (List ℕ) :=')
        lines.append(fill(str(block), 100, initial_indent='  ', subsequent_indent='   '))
        lines.append(f'''
private theorem slotWindow{start} (i : Fin {len(block)}) (j : Fin {slots}) :
    let ds := slotDivisors{start}[i.val]?.getD []
    pairSlotCovered {floor} {limit} {bound}
      ({floor} + 2 * ({start} + i.val)) j.val (ds[j.val]?.getD 0) := by
  revert i j
  decide +kernel''')
    lines.append(f'''
theorem slotCoverage{limit} (i : Fin {len(rows)}) (j : Fin {slots}) :
    ∃ d, pairSlotCovered {floor} {limit} {bound}
      ({floor} + 2 * i.val) j.val d := by
  let k := i.val / {size}
  have hk : i.val / {size} = k := rfl
  have hki : i.val < {len(rows)} := i.isLt
  have hkmax : k ≤ {(len(rows) - 1) // size} := by omega
  interval_cases k''')
    for start in range(0, len(rows), size):
        count = min(size, len(rows) - start)
        lines.append(f'''  · let t : Fin {count} := ⟨i.val % {size}, by omega⟩
    have ht : {start} + t.val = i.val := by dsimp [t]; omega
    exact ⟨_, ht ▸ slotWindow{start} t j⟩''')
    lines.append(f'''
theorem pair_mem_candidates_below_{limit} (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hlo : {floor} ≤ q) (hqr : q ≤ r)
    (hbound : q * r < {limit}) (hclass : q * r ≡ 3289 [MOD 6262]) :
    ∃ j : Fin {slots}, r = partnerAtLeast {floor} q + 6262 * j.val ∧ (q, j.val) ∈ {bound} :=
  mem_pair_candidates_of_slot_coverage {floor} {limit} {len(rows)} {slots} q r {bound}
    (by decide) (by decide) (by decide) (by decide)
    hq hr hlo hqr hbound hclass slotCoverage{limit}

end OMA.A284760''')
    return '\n'.join(lines)


def lean_interval(floor, lower, upper, pairs, stronger_floor=None):
    """Emit the Lean wrapper for a further interval of a checked slot screen."""
    rows = [(q, r, k, modulus, residue, (r - first_partner(floor, q)) // MODULUS)
            for q, r, k, modulus, residue in pairs if lower <= q * r]
    exclusion_floor = stronger_floor or floor
    lines = [f'import Factor6263PairCertificates{lower}']
    if floor == 9403:
        interval = f'primePairCandidatesBetween {lower} {upper}'
        apply_bound = f'''
  quartic_zero_three_prime_product_ge_of_slot_interval {lower} {upper} (by decide)
    quartic_zero_three_prime_product_ge_{lower} candidatesExcluded q r hq hr hqr hqne hrne hn ho hz'''
    else:
        _, grid_limit, row_count, slots, floor_module = CHECKED_SLOT_GRIDS[floor]
        if stronger_floor is not None:
            floor_module = PRIME_FLOOR_MODULES[stronger_floor]
        lines += [f'import Factor6263PairScreen{grid_limit}', f'import {floor_module}']
        interval = f'pairCandidatesBetween {floor} {lower} {upper} primePairCandidates{grid_limit}'
        floor_bound = 'h' if stronger_floor is None else '(by omega)'
        apply_bound = f''' by
  have hqlo : {floor} ≤ q := by
    by_contra! h
    exact hqne (eq_6263_of_prime_dvd_lt_{exclusion_floor}_of_quartic_zero _ q hn ho hq {floor_bound}
      (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hz)
  exact quartic_zero_three_prime_product_ge_of_covered_interval
    {floor} {grid_limit} {row_count} {slots} {lower} {upper} primePairCandidates{grid_limit}
    (by decide) (by decide) (by decide) (by decide) (by decide)
    slotCoverage{grid_limit} quartic_zero_three_prime_product_ge_{lower} candidatesExcluded
    q r hq hr hqr hqne hrne hqlo hn ho hz'''
    lines += [f'-- Generate modular sums for products in [{lower}, {upper}) with',
              f'-- screen_6263_prime_pairs.py {floor} {upper} and generate_modular_sum.py',
              '-- using --block-size 1024 --blocks-per-module 4.']
    lines.extend(f'import ModularSum{m}_{k}_{q}' for q, _, k, m, _, _ in rows
                 if q >= exclusion_floor)
    lines.append(f'''
namespace OMA.A284760
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem candidatesExcluded (q j : ℕ)
    (hm : (q, j) ∈ {interval}) :
    let r := partnerAtLeast {floor} q + 6262 * j
    let n := 6263 * (q * r)
    q.Prime → r.Prime → ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  dsimp only
  intro hq hr
  have hc : {interval} =''')
    candidates = [(q, j) for q, _, _, _, _, j in rows]
    lines.append(fill(str(candidates), width=100, initial_indent='      ',
                      subsequent_indent='       ') + ' := by decide +kernel')
    lines.append('  rw [hc] at hm\n  simp at hm')
    if rows:
        lines.append('  rcases hm with ' + ' | '.join(['⟨rfl, rfl⟩'] * len(rows)))
    for q, r, k, modulus, residue, j in rows:
        if q < exclusion_floor:
            lines.append(f'''  · have he : partnerAtLeast {floor} {q} + 6262 * {j} = {r} := by decide +kernel
    rw [he]
    intro hz
    have hex := eq_6263_of_prime_dvd_lt_{exclusion_floor}_of_quartic_zero (6263 * ({q} * {r})) {q}
      (by decide) ⟨{6263*q*r//2}, by decide⟩ hq (by decide)
      (dvd_mul_of_dvd_right (dvd_mul_right {q} {r}) 6263) hz
    exact (by decide : ({q} : ℕ) ≠ 6263) hex''')
            continue
        lines.append(f'''  · have he : partnerAtLeast {floor} {q} + 6262 * {j} = {r} := by decide +kernel
    rw [he] at hr ⊢
    have hs : (∑ i ∈ range {q}, modularPower ({q} ^ 2) i {k}) % {q} ^ 2 = {residue} := by
      rw [show ({q} : ℕ) ^ 2 = {modulus} by decide]
      exact ModularSum{modulus}_{k}_{q}.residue
    exact not_quartic_zero_three_primes_of_middle_sum {q} {r} {k} {residue}
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs''')
    lines.append(f'''
/-- The checked modular sums extend the three-prime product floor. -/
theorem quartic_zero_three_prime_product_ge_{upper} (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    {upper} ≤ q * r :={apply_bound}

/-- Below this bound a composite quartic zero divisible by 6263 has a prime cofactor. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_{upper} (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * {upper})
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < {upper} ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n {upper} hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_{upper} hz

end OMA.A284760''')
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('floor', type=int, help='certified odd floor for q and r')
    parser.add_argument('limit', type=int, help='exclusive bound on q*r')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--witnesses', action='store_true',
                        help='print the divisor list for a single partner slot')
    output.add_argument('--slot-witnesses', type=int, metavar='SLOTS',
                        help='print q and one divisor witness for each partner slot')
    output.add_argument('--lean-slot-screen', type=int, metavar='SLOTS',
                        help='emit Lean divisor-coverage checks for a partner grid')
    output.add_argument('--lean-interval', type=int, metavar='LOWER',
                        help='emit a Lean wrapper building on an earlier checked cutoff')
    parser.add_argument('--prime-floor', type=int,
                        help='use a newer verified prime floor with --lean-interval')
    args = parser.parse_args()
    floor, limit = args.floor, args.limit
    if floor <= 101 or floor % 2 == 0:
        parser.error('floor must be odd and above the largest prime divisor of 6262')
    if limit <= floor * floor:
        parser.error('limit must exceed floor²')
    if args.witnesses and limit > floor * (floor + MODULUS):
        parser.error('--witnesses requires a bound forcing r < floor + 6262')
    slots = args.slot_witnesses if args.slot_witnesses is not None else args.lean_slot_screen
    if slots is not None:
        if slots < 1 or limit > floor * (floor + MODULUS * slots):
            parser.error('the requested slots must cover the entire product bound')
        if args.slot_witnesses is not None:
            for row in slot_witnesses(floor, limit, slots):
                print(*row, sep='\t')
            return
    if args.prime_floor is not None and (
        args.lean_interval is None or floor not in CHECKED_SLOT_GRIDS
        or args.prime_floor not in PRIME_FLOOR_MODULES or args.prime_floor <= floor
    ):
        parser.error('--prime-floor requires --lean-interval and a verified floor above the grid floor')
    if args.lean_interval is not None:
        grid = CHECKED_SLOT_GRIDS.get(floor, (0, 0))
        first, last = (154862549, 206179581) if floor == 9403 else grid[:2]
        if not first <= args.lean_interval < limit <= last:
            floors = ', '.join(map(str, (9403, *CHECKED_SLOT_GRIDS)))
            parser.error(f'--lean-interval requires bounds in a checked grid at one of these floors: {floors}')
    divisors, pairs = scan(floor, limit)
    if args.witnesses:
        print(divisors)
    elif args.lean_slot_screen is not None:
        print(lean_slot_screen(floor, limit, args.lean_slot_screen, pairs))
    elif args.lean_interval is not None:
        print(lean_interval(floor, args.lean_interval, limit, pairs, args.prime_floor))
    else:
        for row in pairs:
            print(*row, sep='\t')


if __name__ == '__main__':
    main()
