"""Check squarefree A400171 inputs with a bounded largest prime factor."""

from argparse import ArgumentParser
from itertools import takewhile

from check_primorial import primes


def integral_inputs(max_prime):
    smaller = []
    product, derivative, logarithm = 1, 0, 0
    checked = 0
    solutions = []
    for largest in takewhile(lambda p: p <= max_prime, primes()):
        minimum_log = product
        product, derivative, logarithm = (
            largest * product, largest * derivative + product, logarithm + product
        )

        # Retain the largest prime and enumerate omitted smaller primes.
        # The derivative falls when a prime is omitted, while the logarithm
        # retains at least the contribution of the largest prime.
        def visit(first, number, derivative, logarithm):
            nonlocal checked
            if derivative < minimum_log:
                return
            checked += 1
            quotient, remainder = divmod(derivative, logarithm)
            if remainder == 0:
                solutions.append((number, derivative, logarithm, quotient))
            for i in range(first, len(smaller)):
                p, contribution = smaller[i]
                # The new derivative is strictly below d / p.
                if derivative <= p * minimum_log:
                    break
                next_number = number // p
                next_derivative = (derivative - next_number) // p
                visit(i + 1, next_number, next_derivative, logarithm - contribution)

        visit(0, product, derivative, logarithm)
        smaller.append((largest, minimum_log))
    return checked, sorted(solutions)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("max_prime", type=int, help="inclusive largest-prime bound")
    args = parser.parse_args()
    checked, solutions = integral_inputs(args.max_prime)
    print(f"Checked {checked} squarefree candidates after derivative pruning.")
    for k, derivative, logarithm, quotient in solutions:
        print(k, derivative, logarithm, quotient)
    assert all(quotient == 1 for _, _, _, quotient in solutions), solutions


if __name__ == "__main__":
    main()
