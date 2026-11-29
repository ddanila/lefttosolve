"""Reproduce the first two dip indices and check later listed examples."""

from itertools import pairwise
from math import isqrt


def first_hit(q):
    state = q * q
    count = 0
    while state != q:
        next_state = (state + q * q // state) // 2
        assert q <= next_state < state
        state = next_state
        count += 1
    return count


def backward_first_hit(q):
    initial_gap = q * q - q
    limit = 0
    count = 0
    while limit < initial_gap:
        next_input = limit + 1
        limit = next_input + isqrt(next_input**2 + 2 * q * next_input - 1)
        count += 1
    return count


def gap_after(q, steps):
    gap = q * q - q
    for _ in range(steps):
        gap = gap * gap // (2 * (q + gap))
    return gap


def main():
    listed = (1984, 45904, 29977903, 226862248179812039, 446296790519814655,
              1728559809418909171, 6701508294047630105, 101002758808388906869,
              90301588682150969903661, 178336877678380570906580,
              178336877678380570912544, 10613823417787443078256323,
              1255781892287261751206323215, 9730468973526866305515404627)
    for q in listed:
        assert first_hit(q) == backward_first_hit(q)
        assert first_hit(q + 1) == backward_first_hit(q + 1)
        assert backward_first_hit(q) == backward_first_hit(q + 1) + 1
        threshold = 1 + isqrt(2 * q)
        if threshold == 1 + isqrt(2 * (q + 1)):
            penultimate = first_hit(q + 1) - 1
            assert gap_after(q, penultimate) == threshold + 1
            assert gap_after(q + 1, penultimate) == threshold
    observed = []
    previous = first_hit(1)
    # This short prefix includes the first two dips.
    for q in range(1, 100_000):
        current = first_hit(q + 1)
        assert current == backward_first_hit(q + 1)
        assert abs(previous - current) <= 1
        if previous > current:
            observed.append(q)
        previous = current
    assert tuple(observed) == listed[:2]
    assert all(a < b for a, b in pairwise(listed))
    print(f"Verified the first two dips by exhaustive search: {observed}")
    print(f"Verified {len(listed)} published dip indices as witnesses.")


if __name__ == "__main__":
    main()
