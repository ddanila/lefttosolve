"""Check the valuation-seven case with 3 exact and a repeated 43."""

from fractions import Fraction
from itertools import count

from check_prime_count import final_pairs, prime_power_base


def ratio(power):
    return Fraction(power + 1, power)


def completions(powers, product, bases, slots):
    if product >= 2:
        if product == 2 and 43 in bases:
            yield powers
        return
    if slots == 0:
        return

    # The first two powers are fixed seeds, kept in descending order so
    # powers[-1] bounds the next power even before the first search step.
    minimum = max(5, powers[-1] + 1)
    need_43 = 43 not in bases

    def available_base(power):
        base = prime_power_base(power)
        if base not in bases and (base != 43 or power >= 43**2):
            return base
        return None

    if slots <= 2:
        single = product / (2 - product)
        if single.denominator == 1 and single >= minimum:
            power = int(single)
            base = available_base(power)
            if base is not None and (not need_43 or base == 43):
                yield powers + (power,)
        if slots == 2:
            for x, y in final_pairs(powers, 2 / product):
                if x < minimum:
                    continue
                a, b = available_base(x), available_base(y)
                if (a is not None and b is not None and a != b
                        and (not need_43 or 43 in (a, b))):
                    yield powers + (x, y)
        return

    for power in count(minimum):
        factor = ratio(power)
        if product * factor**slots < 2:
            break
        if need_43 and product * factor**(slots - 1) * ratio(max(power, 43**2)) < 2:
            break
        base = available_base(power)
        if base is not None:
            yield from completions(powers + (power,), product * factor,
                                   bases | {base}, slots - 1)


if __name__ == "__main__":
    print(list(completions((128, 3), ratio(128) * ratio(3), {2, 3}, 6)))
