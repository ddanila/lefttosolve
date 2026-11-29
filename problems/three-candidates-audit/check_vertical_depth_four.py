"""Finite locality certificate for the vertical depth-four recurrence."""
from itertools import product

def shift(row, delta):
    return {j + delta for j in row}

def exactly_one(*rows):
    return {j for j in set.union(*rows) if sum(j in row for row in rows) == 1}

def outer_next(row):
    return row ^ shift(row, 1)

def layers(outer, before_outer, older_outer):
    one, two, three, four = set(), set(), set(), set()
    for _ in range(8):
        next_four = exactly_one(
            four, shift(four, 1), shift(older_outer, 1), shift(older_outer, 2),
            three, shift(three, 2), one, shift(one, 2), outer, shift(outer, 1),
        ) - shift(before_outer, 1)
        next_three = exactly_one(three, shift(three, 1),
                                 shift(two, -1), shift(two, 1),
                                 shift(outer, -1), shift(outer, 1))
        next_two = exactly_one(two, shift(two, 1), one, shift(one, 2))
        next_one = exactly_one(one, shift(one, 1), shift(outer, -1), shift(outer, 1))
        older_outer, before_outer, outer = before_outer, outer, outer_next(outer)
        one, two, three, four = next_one, next_two, next_three, next_four
        yield four

def block(previous):
    older = set.union(*(shift(previous, delta) for delta in range(0, 8, 2)))
    before = outer_next(older)
    return list(layers(outer_next(before), before, older))

if __name__ == '__main__':
    for bits in product((False, True), repeat=6):
        previous = {j for j, bit in zip(range(-24, 24, 8), bits) if bit}
        assert not set(range(8)) & block(previous)[-1], bits
    print("reset verified")

    def power_row(k):
        return {-2, -1, k + 1, k + 2} | {j for j in range(k + 1) if j % 4 in (0, 3)}

    seed_rows = list(layers({0}, set(), set()))
    assert not seed_rows[-1]
    assert seed_rows[6] == power_row(7)
    for endpoint in range(0, 65, 16):
        assert block(set(range(0, endpoint + 1, 16)))[6] == power_row(endpoint + 15)
    print("Vertical depth-four power rows verified")
