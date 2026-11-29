"""Check A354775 from the greedy Binary Two-Up definition."""

def consecutive_power_indices(limit):
    terms = [0]
    used = {0}
    blocked = 0
    first = 1
    for index in range(1, limit + 1):
        while first < (index + 1) // 2:
            # The active terms have pairwise disjoint bits.
            blocked ^= terms[first]
            first += 1
        value = 0
        while value in used:
            # Next larger integer with no blocked bit.
            value = (value + 1 + blocked) & ~blocked
        terms.append(value)
        used.add(value)
        blocked |= value
        quotient, remainder = divmod(value, 3)
        if remainder == 0 and quotient > 0 and quotient.bit_count() == 1:
            yield index


if __name__ == "__main__":
    limit = 25_000
    expected = [5, 9, 25, 37, 49, 67, 73, 91]
    power = 8
    while 12 * power + 1 <= limit:
        expected.extend(index for index in (12 * power + 1, 18 * power + 1) if index <= limit)
        power *= 2
    observed = list(consecutive_power_indices(limit))
    assert observed == expected
    differences = [b - a for a, b in zip(observed, observed[1:])]
    assert differences[8:] == [48 * 2 ** (j // 2) for j in range(len(differences) - 8)]
    print(f"Greedy calculation agrees through index {limit:,}, with {len(observed)} matches.")
