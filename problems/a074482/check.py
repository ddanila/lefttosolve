"""Audit necessary conditions for periodic quotient differences."""

from itertools import product


def feasible(word):
    p = len(word)
    scale = 2**p - 1
    # scale * e_i from the repeating binary expansion
    e = sum(d * 2 ** (p - i - 1) for i, d in enumerate(word))
    values = []
    for d in word:
        values.append(e)
        if not 0 <= p * e + sum(word) * scale <= p * scale:
            return False
        e = 2 * e - scale * d
    assert e == values[0]
    # v_(t+p) - v_t integral requires p * e_t integral.
    if any(p * a % scale for a in values):
        return False
    # f_0 = sum(e_i / 2^i) for i starting at zero.
    f = sum(a * 2 ** (p - i) for i, a in enumerate(values))
    return any(((t + 1) * e * scale + f) % (scale**2) == 0 for t in range(p))


for length in range(1, 13):
    for word in product((-1, 0, 1), repeat=length):
        if 0 <= 2 * sum(word) <= length:
            assert feasible(word) == (not any(word)), word
    print(length, "only the zero word")
