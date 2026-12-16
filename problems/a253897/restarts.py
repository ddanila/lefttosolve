"""Measure exact returns after the common 50-term prefix."""
from math import factorial, gcd, isqrt


def explore(limit):
    product = factorial(50)
    total = 1275
    used = set(range(1, 51))
    missing = 51
    last = 50
    record = 0
    for length in range(51, limit + 1):
        x = missing
        # Cancel gcd(total+x, x) before checking divisibility.
        while x in used or product % ((total + x) // gcd(total, x)):
            x += 1
        if last == length - 1:
            assert x <= length + 2 * isqrt(length + 1)
        used.add(x)
        product *= x
        total += x
        while missing in used:
            missing += 1
        if missing == length + 1:
            assert total == length * (length + 1) // 2
            if length - last > record:
                record = length - last
                print(f"record gap {record} from {last} to {length}")
            last = length
    print(f"last restart {last}, least unused {missing}")


if __name__ == "__main__":
    explore(12000)
