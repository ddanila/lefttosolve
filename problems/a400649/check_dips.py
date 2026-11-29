"""Reproduce the first two dip indices and check later listed examples."""

from itertools import pairwise


def first_hit(q):
    state = q * q
    count = 0
    while state != q:
        next_state = (state + q * q // state) // 2
        assert q <= next_state < state
        state = next_state
        count += 1
    return count


def main():
    listed = (1984, 45904, 29977903, 226862248179812039, 446296790519814655,
              1728559809418909171, 6701508294047630105, 101002758808388906869,
              90301588682150969903661, 178336877678380570906580,
              178336877678380570912544, 10613823417787443078256323,
              1255781892287261751206323215, 9730468973526866305515404627)
    assert all(first_hit(q) == first_hit(q + 1) + 1 for q in listed)
    observed = []
    previous = first_hit(1)
    # This short prefix includes the first two dips.
    for q in range(1, 100_000):
        current = first_hit(q + 1)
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
