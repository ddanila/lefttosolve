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
            # At the root all primes through largest are present. When
            # that includes 2 and 3, 3 divides the logarithm but cannot
            # divide the derivative. The first omission must be 2 or 3.
            has_two_and_three = first == 0 and largest >= 3
            # An even logarithm cannot divide an odd derivative.
            if not has_two_and_three and (logarithm & 1 or not derivative & 1):
                checked += 1
                quotient, remainder = divmod(derivative, logarithm)
                if remainder == 0:
                    solutions.append((number, derivative, logarithm, quotient))
            omission_limit = min(2, len(smaller)) if has_two_and_three else len(smaller)
            for i in range(first, omission_limit):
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
    print(f"Checked exact divisibility for {checked} squarefree candidates after pruning.")
    for k, derivative, logarithm, quotient in solutions:
        print(k, derivative, logarithm, quotient)
    assert all(quotient == 1 for _, _, _, quotient in solutions), solutions


if __name__ == "__main__":
    main()
