"""Check the base periods for the A213536 gcd walk."""

from math import gcd


def maximum_displacement(odd_part: int) -> tuple[int, int]:
    period = 2 * odd_part
    divisors = [
        gcd(index + (6 if index % 2 else 2), odd_part)
        for index in range(period)
    ]
    greatest = (0, 0)
    for start in range(1, period, 2):
        value = start
        for divisor in divisors:
            value += gcd(divisor, value)
        greatest = max(greatest, (value - start, start))
    return greatest


def main() -> None:
    total_starts = 0
    maximum = (0, 1, 0)
    for odd_part in range(15, 600, 30):
        period = 2 * odd_part
        displacement, start = maximum_displacement(odd_part)
        if 15 * displacement > 26 * period:
            raise RuntimeError(
                f"Bound failed for period {period} at start {start}"
            )
        if displacement * maximum[1] > maximum[0] * period:
            maximum = (displacement, period, start)
        total_starts += odd_part
    displacement, period, start = maximum
    print(
        f"Checked {total_starts} starts. Maximum ratio "
        f"{displacement}/{period} at period {period}, start {start}."
    )


if __name__ == "__main__":
    main()
