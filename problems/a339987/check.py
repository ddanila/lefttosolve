"""Check A339987 by counting graphs of the prescribed labeled degrees."""

from functools import cache
from math import comb, exp, log, pi, prod


@cache
def graphs(counts):
    if not any(counts):
        return 1
    degree = max(i for i in range(1, 4) if counts[i - 1])
    remaining = list(counts)
    remaining[degree - 1] -= 1
    total = 0
    for ones in range(min(degree, remaining[0]) + 1):
        for twos in range(min(degree - ones, remaining[1]) + 1):
            threes = degree - ones - twos
            if threes > remaining[2]:
                continue
            choices = prod(comb(c, k) for c, k in zip(remaining, (ones, twos, threes)))
            next_counts = (
                remaining[0] - ones + twos,
                remaining[1] - twos + threes,
                remaining[2] - threes,
            )
            total += choices * graphs(next_counts)
    return total


def term(n):
    return comb(2 * n, n - 1) * graphs((n + 1, 0, n - 1))


def polynomial(n, coefficients):
    return sum(c * n**i for i, c in enumerate(coefficients))


def recurrence_coefficients(n):
    def p(*coefficients):
        return polynomial(n, coefficients)

    odd_factors = [2 * n + j for j in (1, 3, 5, 7, 9)]
    return (
        32 * (n + 1) * (n + 2) * prod(odd_factors) * p(11589, 10844, 3300, 328),
        -8 * (n + 2) * prod(odd_factors[1:]) * p(148119, 232328, 129460, 30664, 2624),
        -16 * (n + 3) * prod(odd_factors[2:]) * p(341634, 712135, 569267, 219308, 40852, 2952),
        8 * (n + 4) * prod(odd_factors[3:]) * p(527520, 1057879, 818282, 306380, 55672, 3936),
        -2 * (n + 5) * odd_factors[4] * p(601452, 1117119, 786236, 264028, 42472, 2624),
        3 * (n + 4) * (n + 6) * p(3717, 5228, 2316, 328),
    )


def estimate_log(n):
    return ((5 * n - 0.5) * log(2) + (2 * n - 1.5) * log(n)
            - 0.5 * log(pi) - (n - 1) * log(3) - 2 * n - 21 / 16)


if __name__ == "__main__":
    a = [0] + [term(n) for n in range(1, 41)]
    for n in range(1, 36):
        assert sum(c * a[n + i] for i, c in enumerate(recurrence_coefficients(n))) == 0
    print("The recurrence holds at n = 1 through 35.")
    print("First terms:", a[1:7])
    print("Ratio at n = 40:", exp(log(a[40]) - estimate_log(40)))
