"""Independently check the binary lunar divisor count and its generating function."""

def lunar_product(divisor, cofactor):
    product = 0
    while cofactor:
        if cofactor & 1:
            product |= divisor
        divisor <<= 1
        cofactor >>= 1
    return product


def counts(n):
    target = (1 << n) - 3
    for width in range(1, n + 1):
        other_width = n + 1 - width
        odd_masks = range((1 << (other_width - 1)) | 1, 1 << other_width, 2)
        maximal = ((1 << other_width) - 1) & ~2
        for divisor in range((1 << (width - 1)) | 1, 1 << width, 2):
            exhaustive = any(lunar_product(divisor, b) == target for b in odd_masks)
            reduced = (
                maximal.bit_length() == other_width
                and lunar_product(divisor, maximal) == target
            )
            assert exhaustive == reduced
            yield other_width, exhaustive


def coefficients(length, degree):
    result = []
    for i in range(degree + 1):
        numerator = (1, -2, 1)[i] if i <= 2 else 0
        terms = ((1, 2), (length - 1, -1), (length, 1), (length + 2, -1))
        result.append(numerator + sum(c * result[i - j] for j, c in terms if j <= i))
    return result


if __name__ == "__main__":
    expected = [2, 2, 2, 4, 6, 10, 16, 31, 55, 100, 185, 345, 644, 1209, 2274, 4298]
    for n, total in enumerate(expected, 3):
        by_width = [0] * (n + 1)
        for other_width, counted in counts(n):
            by_width[other_width] += counted
        assert by_width[1:3] == [1, 0]
        for length in range(3, n + 1):
            assert by_width[length] == coefficients(length, n - length)[-1]
        assert sum(by_width) == total
    print("Exhaustive lunar products, maximal cofactors, and generating-function summands agree for n=3..18.")
