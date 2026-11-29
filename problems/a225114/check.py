"""Compare row counting and continued-fraction coefficients for A225114."""

def row_counts(limit):
    last = [[0] * (limit + 1) for _ in range(limit + 1)]
    for area in range(1, limit + 1):
        for width in range(1, area + 1):
            last[area][width] = int(area == width) + sum(
                last[area - width][previous] * (min(previous, width) + 1)
                for previous in range(1, area - width + 1)
            )
    return [1] + [sum(row) for row in last[1:]]


def inverse(series):
    result = [1]
    for degree in range(1, len(series)):
        result.append(-sum(series[j] * result[degree - j] for j in range(1, degree + 1)))
    return result


def continued_fraction(limit):
    tail = [1] + [0] * limit
    for k in range(2 * limit, 0, -1):
        exponent = (k + 1) // 2
        tail = [1] + [0] * (exponent - 1) + [-value for value in inverse(tail)[:limit + 1 - exponent]]
    return inverse([1] + [-value for value in inverse(tail)[1:]])


if __name__ == "__main__":
    assert row_counts(30) == continued_fraction(30)
    print("Independent coefficients agree through degree 30.")
