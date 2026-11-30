"""Verify the finite three-vessel certificate used for the depth-ten tail."""

from functools import cache


@cache
def survives(depth, state):
    if state[0] == 0:
        return False
    if depth == 0:
        return True
    for receiver in range(3):
        doubled = list(state)
        doubled[receiver] *= 2
        if not survives(depth - 1, tuple(sorted(doubled))):
            return False
        for donor in range(receiver + 1, 3):
            poured = doubled.copy()
            poured[donor] -= state[receiver]
            if not survives(depth - 1, tuple(sorted(poured))):
                return False
    return True


if __name__ == "__main__":
    certificates = {
        1: ((7, 10, 13), 43),
        2: ((7, 10, 13), 69),
        3: ((4, 7, 38), 315),
        4: ((31, 37, 38), 676),
        5: ((41, 51, 66), 2204),
        6: ((74, 99, 116), 7597),
        7: ((155, 184, 190), 24659),
        8: ((607, 615, 641), 165318),
        9: ((1135, 1182, 1234), 634125),
        10: ((1871, 3563, 3623), 3715386),
    }
    for depth, (triple, bound) in certificates.items():
        assert survives(depth, triple)
        assert bound == sum(triple[:2]) + (2**depth) * triple[-1]
        print(f"The depth-{depth} certificate covers every total above {bound:,}.")
