"""Verify an A284516 prefix against the least extendible choice rule."""

from argparse import ArgumentParser

DIGITS = "0123456789"
RADIUS = len(DIGITS)


def append(context, digit):
    """Append one digit, or reject a too-close copy or missed copy deadline."""
    gap = int(digit)
    if gap and digit in context[-gap:]:
        return None

    for radius in range(1, min(RADIUS, len(context)) + 1):
        center = context[-radius]
        if int(center) + 1 != radius or center == digit:
            continue
        if len(context) < 2 * radius or context[-2 * radius] != center:
            return None

    return (context + digit)[-2 * RADIUS:]


def successors(context, choices=DIGITS):
    for digit in choices:
        child = append(context, digit)
        if child is not None:
            yield child


class Continuations:
    def __init__(self):
        self.live = set()
        self.dead = set()

    def reaches_cycle(self, start):
        stack = [(start, successors(start))]
        active = {start}
        while stack:
            context, edges = stack[-1]
            child = next(edges, None)
            if child is None:
                self.dead.add(context)
                active.remove(context)
                stack.pop()
            elif child in active or child in self.live:
                self.live.update(active)
                return True
            elif child not in self.dead:
                active.add(child)
                stack.append((child, successors(child)))
        return False

    def accepts(self, context):
        return any(
            child in self.live or (child not in self.dead and self.reaches_cycle(child))
            for child in successors(context, DIGITS[1:])
        )


def candidate_contexts(context, upper):
    """Visit locally legal candidates in increasing numerical order."""

    def extend(context, prefix, remaining):
        if not remaining:
            yield prefix, context
            return
        choices = DIGITS if prefix else DIGITS[1:]
        for digit in choices:
            child = append(context, digit)
            if child is not None:
                yield from extend(child, 10 * prefix + int(digit), remaining - 1)

    for length in range(1, len(str(upper)) + 1):
        for candidate, child in extend(context, 0, length):
            if candidate > upper:
                return
            yield candidate, child


def verify(rows):
    if next(rows, None) != (1, 1):
        raise ValueError("the first row must be 1 1")
    continuations = Continuations()
    used = {1}
    context = "1"
    checked = 1
    for index, expected in rows:
        if index != checked + 1:
            raise ValueError(f"expected index {checked + 1}, got {index}")
        found, next_context = next(
            (
                (candidate, child)
                for candidate, child in candidate_contexts(context, expected)
                if candidate not in used and continuations.accepts(child)
            ),
            (None, None),
        )
        if found != expected:
            raise ValueError(f"index {index}: expected {expected}, found {found}")
        context = next_context
        used.add(expected)
        checked = index
    return checked


if __name__ == "__main__":
    from itertools import islice
    from pathlib import Path

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path)
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    with args.bfile.open() as source:
        rows = (tuple(map(int, line.split())) for line in source if line.strip() and not line.startswith("#"))
        print(f"Verified {verify(islice(rows, args.limit)):,} terms")
