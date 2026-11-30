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
    triple = (1871, 3563, 3623)
    depth = 10
    assert survives(depth, triple)
    bound = sum(triple[:2]) + (2**depth) * triple[-1]
    print(f"The depth-{depth} certificate covers every total above {bound:,}.")
