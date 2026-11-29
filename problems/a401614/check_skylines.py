"""Find exact skyline minima and test degree-preserving vertex deletion."""

from itertools import count


def visibility_degrees(heights):
    degrees = [0] * len(heights)
    for i, left in enumerate(heights):
        best_num, best_den = 0, 0
        for j in range(i + 1, len(heights)):
            rise, distance = heights[j] - left, j - i
            if best_den == 0 or rise * best_den >= best_num * distance:
                best_num, best_den = rise, distance
                degrees[i] += 1
                degrees[j] += 1
    return tuple(degrees)


def skylines(size, budget):
    def extend(prefix, degrees, slopes, remaining):
        j = len(prefix)
        if j == size:
            if remaining == 0:
                yield prefix
            return
        unchosen = size - j - 1
        minimum = 1 if j == 0 or unchosen == 0 else 2
        reserved = 2 * unchosen - 1 if unchosen else 0
        for h in range(minimum, min(size - 1, remaining - reserved) + 1):
            next_degrees = list(degrees)
            next_slopes = list(slopes)
            seen = 0
            for i, previous in enumerate(prefix):
                rise, distance = h - previous, j - i
                num, den = slopes[i]
                if not den or rise * den >= num * distance:
                    next_degrees[i] += 1
                    next_slopes[i] = rise, distance
                    seen += 1
                if not next_degrees[i] <= previous <= next_degrees[i] + unchosen:
                    break
            else:
                if seen <= h <= seen + unchosen:
                    yield from extend(
                        (*prefix, h), (*next_degrees, seen),
                        (*next_slopes, (0, 0)), remaining - h,
                    )

    yield from extend((), (), (), budget)


def budget_deletion(heights):
    """Try one deletion followed by recomputing degrees once."""
    for i in range(len(heights)):
        shortened = heights[:i] + heights[i + 1 :]
        candidate = visibility_degrees(shortened)
        if sum(candidate) + 2 <= sum(heights) and visibility_degrees(candidate) == candidate:
            return True
    return False


def main():
    expected = (2, 4, 6, 10, 14, 16, 20, 22, 26, 30, 34, 38, 42, 44)
    failed_deletion = None
    for size, target in enumerate(expected, start=2):
        for budget in count(2 * (size - 1), 2):
            solutions = list(skylines(size, budget))
            if solutions:
                break
        assert budget == target
        assert all(visibility_degrees(s) == s for s in solutions)
        if failed_deletion is None:
            failed_deletion = next((s for s in solutions if not budget_deletion(s)), None)
        print(f"{size}: minimum {budget}, {len(solutions)} optimal skylines")
    print(f"First optimum where one deletion and degree recomputation fail: {failed_deletion}")

    obstruction = (1, 6, 3, 3, 4, 4, 2, 3)
    assert visibility_degrees(obstruction) == obstruction
    assert not budget_deletion(obstruction)
    print(f"Valid nonoptimal skyline defeating the deletion rule: {obstruction}")


if __name__ == "__main__":
    main()
