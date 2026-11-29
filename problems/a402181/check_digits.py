"""Check membership and the shifted enumeration through exponent 15,000."""

import math
import sys


def is_power_of_two(n):
    return n > 0 and (n & (n - 1)) == 0


def main():
    sys.set_int_max_str_digits(0)
    joined, digit_sum = [], []
    for exponent in range(15_001):
        decimal = str(1 << exponent)
        total = sum(map(int, decimal))
        if is_power_of_two(total):
            digit_sum.append(exponent)
        if "0" in decimal:
            if is_power_of_two(total):
                joined.append(exponent)
        else:
            product = math.prod(map(int, decimal))
            if is_power_of_two(int(f"{total}{product}")) or is_power_of_two(
                int(f"{product}{total}")
            ):
                joined.append(exponent)

    assert [k for k in joined if k < 85] == [6]
    assert [k for k in digit_sum if k < 85] == [0, 1, 2, 3, 9, 36]
    assert joined[1:] == digit_sum[6:]
    print(f"Verified through exponent 15000. Common tail: {joined[1:]}")


if __name__ == "__main__":
    main()
