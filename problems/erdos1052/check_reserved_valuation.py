"""Check bounded unitary perfect cases with a forced odd prime power."""

import argparse

from fractions import Fraction
from itertools import count

from check_prime_count import final_pairs, prime_power_base


def ratio(power):
    return Fraction(power + 1, power)


def completions(powers, product, bases, slots, minimum, required_base, lower):
    if product >= 2:
        if product == 2 and required_base in bases:
            yield powers
        return
    if slots == 0:
        return

    need_reserved = required_base not in bases

    def available_base(power):
        base = prime_power_base(power)
        if base not in bases and (base != required_base or power >= lower):
            return base
        return None

    if slots <= 2:
        single = product / (2 - product)
        if single.denominator == 1 and single >= minimum:
            power = int(single)
            base = available_base(power)
            if base is not None and (not need_reserved or base == required_base):
                yield powers + (power,)
        if slots == 2:
            for x, y in final_pairs(powers, 2 / product):
                if x < minimum:
                    continue
                a, b = available_base(x), available_base(y)
                if (a is not None and b is not None and a != b
                        and (not need_reserved or required_base in (a, b))):
                    yield powers + (x, y)
        return

    for power in count(minimum):
        factor = ratio(power)
        if product * factor**slots < 2:
            break
        if need_reserved and product * factor**(slots - 1) * ratio(max(power, lower)) < 2:
            break
        base = available_base(power)
        if base is not None:
            yield from completions(powers + (power,), product * factor,
                                   bases | {base}, slots - 1, power + 1, required_base, lower)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("valuation", type=int, choices=(7, 8), nargs="?", default=7)
    args = parser.parse_args()
    if args.valuation == 7:
        result = completions((128, 3), ratio(128) * ratio(3), {2, 3}, 6, 5, 43, 43**2)
    else:
        result = completions((256,), ratio(256), {2}, 8, 3, 257, 257)
    print(list(result))
