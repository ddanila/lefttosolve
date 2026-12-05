"""Search the sixes case of OEIS A401895 by extending both ends."""

import argparse


def search(max_length: int) -> None:
    # Orient the pair so the first factor ends in 7 and starts in 8.
    # For depth d, scale = 10**d. Track the leading-product gap
    # 6*scale**2 - 9*high_a*high_b and the exact trailing quotient
    # (9*low_a*low_b + 6) // scale alongside the four prefixes.
    frontier = [(7, 8, 7, 8, 96, 51)]
    scale = 10
    checked = 0
    for depth in range(1, max_length // 2 + 1):
        for length in (2 * depth, 2 * depth + 1):
            if length > max_length or length % 297 not in (0, 66, 165, 264):
                continue
            checked += 1
            target = 6 * (10 ** (2 * length) - 1) // 9
            for high_reverse, high_number, low_number, low_reverse, _, _ in frontier:
                if length % 2 == 0:
                    number = high_number * scale + low_number
                    reverse = high_reverse * scale + low_reverse
                    if number * reverse == target:
                        raise SystemExit(f"counterexample at length {length}: {number}")
                else:
                    for middle in range(10):
                        number = (10 * high_number + middle) * scale + low_number
                        reverse = (10 * high_reverse + middle) * scale + low_reverse
                        if number * reverse == target:
                            raise SystemExit(f"counterexample at length {length}: {number}")
        if depth % 100 == 0 or depth == max_length // 2:
            print(f"depth {depth}: {len(frontier)} surviving prefixes", flush=True)
        if depth == max_length // 2:
            break
        # A repdigit product has 9*product + 6 = 6*10^(2*length).
        # Modulo the next power of ten the new low digit of the reverse
        # is uniquely determined. The coefficients of the two new low
        # digits are 9*8 = 2 and 9*7 = 3 modulo 10.
        next_scale = 10 * scale
        extended = []
        for high_a, high_b, low_a, low_b, gap, quotient in frontier:
            remainder = quotient % 10
            for digit_a in range(10):
                digit_b = -7 * (remainder + 2 * digit_a) % 10
                higher_a = 10 * high_a + digit_a
                higher_b = 10 * high_b + digit_b
                next_gap = 100 * gap - 90 * (high_a * digit_b + high_b * digit_a)
                next_gap -= 9 * digit_a * digit_b
                if 0 < next_gap < 9 * (higher_a + higher_b + 1) + 6:
                    next_quotient = (
                        quotient + 9 * (low_a * digit_b + low_b * digit_a + scale * digit_a * digit_b)
                    ) // 10
                    extended.append((higher_a, higher_b, low_a + scale * digit_a,
                                     low_b + scale * digit_b, next_gap, next_quotient))
        frontier = extended
        scale = next_scale
    print(f"no counterexample through length {max_length} ({checked} admissible lengths)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_length", type=int)
    search(parser.parse_args().max_length)
