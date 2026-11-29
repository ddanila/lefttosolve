"""Verify the quotient conjecture on the published primorial-log indices."""

from argparse import ArgumentParser


def primes():
    found = []
    candidate = 2
    while True:
        if all(candidate % p for p in found if p * p <= candidate):
            found.append(candidate)
            yield candidate
        candidate += 1


def decode(index):
    factors = []
    reconstructed = 1
    for p in primes():
        if not index:
            break
        index, exponent = divmod(index, p)
        if exponent:
            factors.append((p, exponent))
            reconstructed *= p**exponent
    return reconstructed, factors


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bfile", help="OEIS A351087 b-file")
    args = parser.parse_args()
    checked = 0
    with open(args.bfile, encoding="utf-8") as rows:
        for row in rows:
            values = row.partition("#")[0].split()
            if not values:
                continue
            _, logarithm = map(int, values)
            if logarithm == 0:
                continue
            number, factors = decode(logarithm)
            derivative = sum(exponent * (number // p) for p, exponent in factors)
            quotient, remainder = divmod(derivative, logarithm)
            assert remainder == 0, (logarithm, derivative)
            assert (quotient == 1) == all(exponent == 1 for _, exponent in factors), (
                logarithm, number, factors, quotient
            )
            checked += 1
    print(f"Verified {checked} positive primorial-log indices.")


if __name__ == "__main__":
    main()
