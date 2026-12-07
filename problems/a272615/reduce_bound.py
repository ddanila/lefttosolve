"""Certify the continued-fraction reduction and the final A272615 search."""

from fractions import Fraction
from itertools import chain
from math import gcd

from flint import arb, ctx

ctx.prec = 768
log_two, log_three = arb(2).log(), arb(3).log()
tau = log_two / log_three
matveev_bound = 10**55
coefficient_bound = 10**56


def convergent(minimum_denominator):
    tail = tau
    previous_numerator, numerator = 0, 1
    previous_denominator, denominator = 1, 0
    while denominator < minimum_denominator:
        digit = tail.floor().unique_fmpz()
        assert digit is not None
        digit = int(digit)
        previous_numerator, numerator = numerator, digit * numerator + previous_numerator
        previous_denominator, denominator = denominator, digit * denominator + previous_denominator
        if denominator < minimum_denominator:
            tail = 1 / (tail - digit)
    return numerator, denominator


def remove_two_and_three(n):
    two_exponent = 0
    while n % 2 == 0:
        n //= 2
        two_exponent += 1
    while n % 3 == 0:
        n //= 3
    return n, two_exponent


def check_stage(
    name, ratios, gap_cutoff, minimum_denominator,
    exponent_bound=matveev_bound, index_bound=coefficient_bound,
):
    p, q = convergent(minimum_denominator)
    exponential = arb(-gap_cutoff).exp()
    assert log_three > 1 and 9 * exponential < arb("0.5")
    budget = 18 * q * exponential + index_bound * abs(q * tau - p)
    assert index_bound < q and gcd(p, q) == 1 and budget < arb("0.5")

    count = 0
    for ratio in ratios:
        numerator_core, numerator_twos = remove_two_and_three(ratio.numerator)
        denominator_core, denominator_twos = remove_two_and_three(ratio.denominator)
        if numerator_core == denominator_core == 1:
            # The rational factor is a power of 2 times a power of 3.
            shift = numerator_twos - denominator_twos
            assert exponent_bound + abs(shift) < index_bound
        else:
            mu = (arb(ratio.numerator).log() - arb(ratio.denominator).log()) / log_three
            scaled = q * mu
            nearest = (scaled + arb("0.5")).floor().unique_fmpz()
            assert nearest is not None
            assert abs(scaled - nearest) > budget, (name, ratio)
        count += 1

    print(f"{name}: {count} certified ratios")


def descending_digits(value, base):
    previous_digit = 0
    while value:
        value, digit = divmod(value, base)
        if digit < previous_digit:
            return False
        previous_digit = digit
    return True


def main():
    # Crude numerical inequalities used in the Matveev reduction in README.md.
    assert 8 * arb("1.4") * 30**6 * 3**5 + arb(9).log() < 10**15
    assert matveev_bound > 20 * 10**45 * (1 + arb(matveev_bound).log()) ** 3

    check_stage("Dominant terms", [Fraction(2)], 150, 10**57)
    assert 220 * log_two > 150 and 140 * log_three > 150
    left = [1 - Fraction(1, 2**delta) for delta in range(1, 221)]
    right = [Fraction(1, 3**gap) for gap in range(141)]
    check_stage("One correction", chain((2 / l for l in left), (2 - r for r in right)), 230, 10**80)

    assert 335 * log_two > 230 and 212 * log_three > 230
    left = [1 - Fraction(1, 2**delta) for delta in range(1, 336)]
    right = [Fraction(1, 3**gap) for gap in range(213)]
    check_stage(
        "Two corrections",
        chain(
            ((2 - r) / l for l in left for r in right),
            (2 - r - s for g, r in enumerate(right) for h, s in enumerate(right) if 1 <= h and g <= h),
        ),
        320,
        10**108,
    )

    assert (320 + log_three + arb(matveev_bound).log() + 2 * log_two) / log_two < 700
    # Once a+1 < 700, small convergents give substantially tighter gap cutoffs.
    check_stage("Small dominant terms", [Fraction(2)], 20, 10**4, 700, 2000)
    assert 30 * log_two > 20 and 19 * log_three > 20
    left = [1 - Fraction(1, 2**delta) for delta in range(1, 31)]
    right = [Fraction(1, 3**gap) for gap in range(20)]
    check_stage(
        "Small one correction",
        chain((2 / l for l in left), (2 - r for r in right)),
        38,
        10**9,
        700,
        2000,
    )
    assert 55 * log_two > 38 and 35 * log_three > 38
    left = [1 - Fraction(1, 2**delta) for delta in range(1, 56)]
    right = [Fraction(1, 3**gap) for gap in range(36)]
    check_stage(
        "Small two corrections",
        chain(
            ((2 - r) / l for l in left for r in right),
            (2 - r - t for g, r in enumerate(right) for h, t in enumerate(right) if 1 <= h and g <= h),
        ),
        55,
        10**17,
        700,
        2000,
    )
    assert 3**6 > 700
    assert (55 + 6 * log_three + 2 * log_two) / log_two < 92
    hits = []
    for a in range(1, 100):
        for b in range(a):
            value = (1 << a) - (1 << b)
            if descending_digits(value, 3) and descending_digits(value, 4):
                hits.append(value)
    assert sorted(hits) == [1, 2, 3, 4, 8, 12, 63, 240]
    print(f"Direct check below exponent 100: {sorted(hits)}")


if __name__ == "__main__":
    main()
