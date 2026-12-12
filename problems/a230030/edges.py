"""Finite residue checks for sparse squares. See README.md for the bound."""
from itertools import combinations, product
from math import gcd


def valid(exponents, coeffs, modulus):
    square = {}
    terms = list(zip(exponents, coeffs, strict=True))
    for i, a in terms:
        for j, b in terms:
            square[i+j] = square.get(i+j, 0) + a*b
    return all(x % modulus in (0, 1, 5, 6) if modulus == 25 else x % 5 in (0, 1)
               for x in square.values())


def patterns(size):
    for tail in combinations(range(1, 50), size-1):
        if gcd(*tail) != 1:
            continue
        exps = (0,) + tail
        # The second term must be 3, so its square needs another summand.
        # Apply the same observation at the other end.
        if 2*tail[0] not in exps or 2*tail[-2]-tail[-1] not in exps:
            continue
        for sign in (1, 4):
            for middle in product(range(1, 5), repeat=size-3):
                coeffs = (1, 3) + middle + (sign,)
                if coeffs[-2] == 3*sign % 5 and valid(exps, coeffs, 5):
                    yield exps, coeffs


def main():
    for size in (3, 4, 5):
        result = list(patterns(size))
        print(size, result)
        expected = {3: [((0, 1, 2), (1, 3, 1))],
                    4: [((0, 1, 2, 3), (1, 3, 3, 1))], 5: []}
        if result != expected[size]:
            raise ValueError(result)
    lifts = [(1, b, c, e) for b, c, e in product(range(3, 25, 5),
             range(3, 25, 5), range(1, 25, 5))
             if valid(range(4), (1, b, c, e), 25)]
    print("Cubic lifts modulo 25:", lifts)
    if lifts:
        raise ValueError(lifts)


if __name__ == "__main__":
    main()
