"""Check the block-length criterion for repunit divisors with denominator ≤ 1,000."""

from math import gcd


def decimal_order(denominator):
    residue = 10 % denominator
    period = 1
    while residue != 1:
        residue = 10 * residue % denominator
        period += 1
    return period


def shortest_block(denominator, period):
    core = (10**period - 1) // denominator
    blocks = (str(j * core).zfill(period) for j in range(1, denominator + 1))
    return min((int(max(block)), -block.index(max(block)), block) for block in blocks)


def verify_family(denominator, exponent, period, digit, offset, block):
    shift = 0
    while denominator > 2**exponent * 10**shift:
        shift += 1
    first_budget = 9 * (period - shift + 1) - exponent
    length = digit * period + offset
    if length < first_budget:
        return "strict"
    assert exponent == 0 and length == first_budget
    if digit < 9:
        # The shorter-length bound becomes strict at the next period.
        core = (10**period - 1) // denominator
        assert core == 10 ** (period - shift + 1) - 1
        return "benchmark at first period"
    # The budget has the form 9m-loss for every repeated block.
    # A full set of positions would contribute at least eight in every column.
    loss = 9 * period - first_budget
    assert 0 <= loss <= period and min(block) < "8"
    return "proper subset"


def main():
    checked = 0
    for denominator in range(2, 1001):
        if gcd(denominator, 10) != 1:
            continue
        period = decimal_order(denominator)
        digit, offset, block = shortest_block(denominator, period)
        for exponent in range(4):
            reason = verify_family(denominator, exponent, period, digit, offset, block)
            checked += 1
            if reason != "strict":
                print(denominator, exponent, period, reason)
    print(f"Verified {checked} denominator and shift families")


if __name__ == "__main__":
    main()
