"""Enumerate Frobenius-type fusion-rule tables with dimensions in a finite range."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import gcd, isqrt, prod
import argparse


def solve(equations, lower, upper):
    """Enumerate all integral solutions within the current coefficient intervals."""
    changed = True
    while changed:
        changed = False
        for terms, target in equations:
            minimum = sum(lower[index] * weight for index, weight in terms.items())
            maximum = sum(upper[index] * weight for index, weight in terms.items())
            if not minimum <= target <= maximum:
                return
            for index, weight in terms.items():
                lo = max(lower[index], upper[index] - (maximum - target) // weight)
                hi = min(upper[index], lower[index] + (target - minimum) // weight)
                if lo > hi:
                    return
                if lo != lower[index] or hi != upper[index]:
                    lower[index], upper[index] = lo, hi
                    changed = True
    undecided = [index for index in range(len(lower)) if lower[index] != upper[index]]
    if not undecided:
        yield lower
        return
    index = min(undecided, key=lambda index: upper[index] - lower[index])
    for value in range(lower[index], upper[index] + 1):
        next_lower, next_upper = lower.copy(), upper.copy()
        next_lower[index] = next_upper[index] = value
        yield from solve(equations, next_lower, next_upper)


def tables(dimensions, dual):
    """Yield the associative and simple flags for every tensor with these dimensions."""
    unit = len(dimensions)
    nonunits = range(unit)
    basis = range(unit + 1)
    triples = tuple(product(nonunits, repeat=3))

    def orbit(triple):
        i, j, k = triple
        reverse_dual = (dual[k], dual[j], dual[i])
        return min(word[offset:] + word[:offset]
                   for word in (triple, reverse_dual) for offset in range(3))

    keys = sorted({orbit(triple) for triple in triples})
    key_index = {key: index for index, key in enumerate(keys)}
    index_of = {triple: key_index[orbit(triple)] for triple in triples}
    equations = []
    for i, j in product(nonunits, repeat=2):
        terms = Counter()
        for k, dimension in enumerate(dimensions):
            terms[index_of[i, j, dual[k]]] += dimension
        equations.append((terms, dimensions[i] * dimensions[j] - (dual[i] == j)))
    bounds = []
    for i, j, k in keys:
        a, b, c = dimensions[i], dimensions[j], dimensions[k]
        bounds.append(min(a * b // c, a * c // b, b * c // a))

    for tensor in solve(equations, [0] * len(bounds), bounds):
        def coefficient(i, j, k):
            if i == unit:
                return int(j == k)
            if j == unit:
                return int(i == k)
            if k == unit:
                return int(i == dual[j])
            return tensor[index_of[i, j, dual[k]]]

        associative = all(
            sum(coefficient(i, j, h) * coefficient(h, k, goal) for h in basis)
            == sum(coefficient(j, k, h) * coefficient(i, h, goal) for h in basis)
            for i, j, k in triples for goal in basis)
        if not associative:
            yield False, False
            continue

        def generates(generator):
            seen = {unit}
            pending = [unit]
            while pending:
                j = pending.pop()
                for i in {generator, dual[generator]}:
                    for k in nonunits:
                        if k not in seen and coefficient(i, j, k):
                            seen.add(k)
                            pending.append(k)
            return len(seen) == len(basis)

        yield True, all(generates(generator) for generator in nonunits)


def primes_through(limit):
    sieve = bytearray(b'\1') * (limit + 1)
    for value in range(2, isqrt(limit) + 1):
        if sieve[value]:
            for multiple in range(value * value, limit + 1, value):
                sieve[multiple] = 0
    return tuple(value for value in range(2, limit + 1) if sieve[value])


def divisors(number, primes):
    values = [1]
    for prime in primes:
        if prime * prime > number:
            break
        if number % prime:
            continue
        base = values.copy()
        power = 1
        while number % prime == 0:
            number //= prime
            power *= prime
            values.extend(value * power for value in base)
    if number > 1:
        values.extend(value * number for value in values.copy())
    return values


def simple_dimension_tuples(least_dimension, nonunits):
    """Use generation by a least-dimension element to bound consecutive dimensions."""
    square_residues = {value * value % least_dimension for value in range(least_dimension)}
    max_subtotal = 1 + sum(least_dimension ** (2 * i) for i in range(1, nonunits))
    primes = primes_through(isqrt(max_subtotal))

    def extend(prefix):
        maximum = least_dimension * prefix[-1]
        if len(prefix) == nonunits - 1:
            subtotal = 1 + sum(value * value for value in prefix)
            if (-subtotal) % least_dimension not in square_residues:
                return
            for candidate in divisors(subtotal, primes):
                if prefix[-1] <= candidate <= maximum:
                    yield (*prefix, candidate)
            return
        for dimension in range(prefix[-1], maximum + 1):
            yield from extend((*prefix, dimension))

    yield from extend((least_dimension,))


def report_dual_pair(dimensions, repeated):
    first, second = [i for i, value in enumerate(dimensions) if value == repeated]
    dual = list(range(4))
    dual[first], dual[second] = second, first
    count = sum(1 for _ in tables(dimensions, dual))
    total = 1 + sum(value**2 for value in dimensions)
    print(f'Dimensions={(1, *dimensions)} total={total} tensors={count}')


def three_term_candidates(terms, possible_gcds=()):
    """Bound the smallest degree and enumerate divisors for the middle degree."""
    (u, ws), (v, wm), (w, wl) = terms
    gcd_bound = prod(coefficient**2 + weight for coefficient, weight in terms)
    least_limit = 5 * (abs(u) + abs(v) + 1) * gcd_bound // abs(w)
    max_subtotal = w*w * (1 + ws*least_limit**2) + wl*(1 + abs(u)*least_limit)**2
    primes = primes_through(isqrt(max_subtotal))
    for least in range(2, least_limit + 1):
        matching_gcds = [g for g in possible_gcds if (ws*least - u) % g == 0]
        if possible_gcds and not matching_gcds:
            continue
        subtotal = w*w * (1 + ws*least**2) + wl*(1 + u*least)**2
        for middle in divisors(subtotal, primes):
            if middle <= least:
                continue
            largest, remainder = divmod(-1 - u*least - v*middle, w)
            if remainder or largest <= middle:
                continue
            if possible_gcds and not any((wm*middle - v) % g == (wl*largest - w) % g == 0
                                         for g in matching_gcds):
                continue
            yield (least, middle, largest), (ws, wm, wl)


def two_term_candidates(terms, possible_gcds=()):
    """Bound the smaller member of the divisor pair z, B/z."""
    (u, wx), (v, wy), (_, wz) = terms
    left_bound = v*v + wy
    gcd_bound = left_bound * (u*u + wx)
    ratio_bound = 1 + 2*wx*abs(v) + 2*wy*abs(u)
    small_limit = 2 * wz * gcd_bound * ratio_bound
    max_modulus = left_bound * (v*v*small_limit**2 + wz*left_bound)
    primes = primes_through(isqrt(max_modulus))
    for small in range(1, small_limit + 1):
        for complementary in (False, True):
            if not complementary and (small < 2 or (
                possible_gcds and all(wz*small % g for g in possible_gcds)
            )):
                continue
            if complementary:
                modulus = left_bound * (v*v*small**2 + wz*left_bound)
            else:
                modulus = v*v*wz*small**2 + left_bound
            for x in divisors(modulus, primes):
                if x < 2:
                    continue
                y, remainder = divmod(-1 - u*x, v)
                if remainder or y < 2:
                    continue
                subtotal = 1 + wx*x**2 + wy*y**2
                if subtotal % small:
                    continue
                other = subtotal // small
                if other < small:
                    continue
                z = other if complementary else small
                if z < 2 or len({x, y, z}) != 3:
                    continue
                if possible_gcds and not any((wx*x - u) % g == (wy*y - v) % g == wz*z % g == 0
                                             for g in possible_gcds):
                    continue
                yield (x, y, z), (wx, wy, wz)


def quadratic_codegrees_possible(values, terms, total, codegree):
    """Test the lattice-index condition for the two real quadratic codegrees."""
    common = gcd(*(weight*value - coefficient
                   for value, (coefficient, weight) in zip(values, terms)))
    product, product_remainder = divmod(total*codegree, common**2)
    trace, trace_remainder = divmod(total*codegree - codegree - 2*total, common**2)
    if product_remainder or trace_remainder:
        return False
    denominator = codegree * (total - 2) - 2*total
    if denominator <= 0:
        return False
    max_factor = 4*common**2 * total // denominator
    for factor in range(2, max_factor + 1):
        if isqrt(factor)**2 == factor or factor*product % 4 or factor*trace % 4:
            continue
        square = factor*trace**2 - 16*product
        if square > 0 and isqrt(square)**2 == square:
            return True
    return False


def check_codegree(codegree, quadratic_filter=False):
    """Exhaust the character orthogonality and dimension constraints at an exact codegree."""
    candidates = set()
    possible_gcds = ()
    if quadratic_filter:
        possible_gcds = tuple(g for g in divisors(codegree, primes_through(isqrt(codegree)))
                              if 34*g*g >= 15*codegree - 34)
    for repeated_value in range(isqrt(codegree) + 1):
        twice_square_sum = codegree - repeated_value**2 - 2
        if twice_square_sum < 0 or twice_square_sum % 2:
            continue
        square_sum = twice_square_sum // 2
        if (1 + square_sum + repeated_value**2) % 2:
            continue
        for first_value in range(isqrt(square_sum) + 1):
            second_square = square_sum - first_value**2
            second_value = isqrt(second_square)
            if second_value**2 != second_square or first_value > second_value:
                continue
            magnitudes = (repeated_value, first_value, second_value)
            for signs in product(*[(-1, 1) if value else (1,) for value in magnitudes]):
                terms = tuple((value * sign, weight)
                              for value, sign, weight in zip(magnitudes, signs, (2, 1, 1)))
                coefficients = [coefficient for coefficient, _ in terms]
                if not min(coefficients) < 0 < max(coefficients):
                    continue
                if 0 in coefficients:
                    orders = [sorted(terms, key=lambda term: term[0] == 0)]
                    generate = two_term_candidates
                else:
                    orders = set(permutations(terms))
                    generate = three_term_candidates
                for ordered in orders:
                    for values, weights in generate(ordered, possible_gcds):
                        total = 1 + sum(weight*value**2 for value, weight in zip(values, weights))
                        if any(total % value for value in values):
                            continue
                        if quadratic_filter and not quadratic_codegrees_possible(values, ordered, total, codegree):
                            continue
                        dimensions = tuple(sorted(value for value, weight in zip(values, weights)
                                                  for _ in range(weight)))
                        candidates.add((dimensions, values[weights.index(2)]))
    for dimensions, repeated in sorted(candidates):
        report_dual_pair(dimensions, repeated)
    print(f'Codegree {codegree}: {len(candidates)} dimension tuples')


def reciprocal_sums(remainder, length, minimum=1):
    """Enumerate increasing integer denominators for an exact unit fraction sum."""
    if length == 1:
        final = 1 / remainder
        if final.denominator == 1 and final >= minimum:
            yield (int(final),)
        return
    lower = max(minimum, int(1 / remainder) + 1)
    upper = int(length / remainder)
    for denominator in range(lower, upper + 1):
        for suffix in reciprocal_sums(remainder - Fraction(1, denominator), length - 1, denominator):
            yield (denominator, *suffix)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('maximum_dimension', type=int, nargs='?')
    parser.add_argument('--maximum-least-dimension', type=int)
    parser.add_argument('--rational-codegrees', action='store_true')
    codegree = parser.add_mutually_exclusive_group()
    codegree.add_argument('--codegree-seven', action='store_const', const=7, dest='codegree')
    codegree.add_argument('--codegree-eight', action='store_const', const=8, dest='codegree')
    codegree.add_argument('--two-term-codegree', type=int, choices=(8, 11, 12), dest='codegree')
    codegree.add_argument('--codegree', type=int)
    parser.add_argument('--quadratic-filter', action='store_true',
                        help='require an irrational quadratic pair for the remaining real codegrees')
    args = parser.parse_args()
    if args.codegree is not None:
        if args.maximum_dimension is not None or args.maximum_least_dimension is not None or args.rational_codegrees:
            parser.error('an exact codegree check cannot be combined with a dimension scan')
        if args.codegree < 2:
            parser.error('the codegree must be at least two')
        check_codegree(args.codegree, args.quadratic_filter)
        return
    if args.quadratic_filter:
        parser.error('--quadratic-filter needs an exact codegree')
    if sum((args.maximum_dimension is not None, args.maximum_least_dimension is not None,
            args.rational_codegrees)) != 1:
        parser.error('specify a dimension bound or a codegree check')
    for nonunits in range(2, 5):
        counts = dict(tuples=0, tensors=0, associative=0, simple=0)
        if args.rational_codegrees:
            totals = {denominators[-1] for denominators in reciprocal_sums(Fraction(1), nonunits + 1)}
            print(f'Rank {nonunits + 1}: {len(totals)} possible totals, maximum {max(totals)}')
            tuples = (dimensions for dimensions in combinations_with_replacement(
                range(2, isqrt(max(totals) - 1) + 1), nonunits)
                if 1 + sum(value**2 for value in dimensions) in totals)
        elif args.maximum_dimension is not None:
            tuples = combinations_with_replacement(range(2, args.maximum_dimension + 1), nonunits)
        else:
            tuples = (dimensions for least in range(2, args.maximum_least_dimension + 1)
                      for dimensions in simple_dimension_tuples(least, nonunits))
        for dimensions in tuples:
            total = 1 + sum(value * value for value in dimensions)
            if any(total % value for value in dimensions):
                continue
            counts['tuples'] += 1
            for dual in permutations(range(nonunits)):
                if any(dual[dual[i]] != i or dimensions[dual[i]] != dimensions[i]
                       for i in range(nonunits)):
                    continue
                for associative, simple in tables(dimensions, dual):
                    counts['tensors'] += 1
                    counts['associative'] += associative
                    counts['simple'] += simple
                    if simple:
                        print(f'Simple table: dimensions={(1, *dimensions)} dual={dual} total={total}', flush=True)
        print(f'Rank {nonunits + 1}: {counts}', flush=True)


if __name__ == '__main__':
    main()
