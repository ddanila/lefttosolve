"""Verify eventual even numerators for a finite range in the 45 mod 144 class."""

LIMIT = 10**12


def odd_prefix(offset, depth):
    modulus = 1 << (2 * depth + 1)
    numerator = (45 + 144 * offset) % modulus
    for _ in range(depth):
        # If x changes by a multiple of the old modulus, x*floor(x/4)
        # changes by a multiple of one fourth of that modulus.
        modulus //= 4
        numerator = numerator * (numerator // 4) % modulus
        if numerator % 2 == 0:
            return False
    return True


def main():
    # The first successor is odd throughout the starting progression.
    residues = [0]
    stride = 1
    depth = 1
    while residues:
        depth += 1
        next_stride = stride * (2 if depth == 2 else 4)
        residues = [
            offset
            for residue in residues
            for offset in range(residue, min(next_stride, LIMIT + 1), stride)
            if odd_prefix(offset, depth)
        ]
        stride = next_stride
        if len(residues) <= 5:
            print(f"Depth {depth}: surviving offsets {residues}")
    print(f"Every start with 0 <= t <= {LIMIT:,} hits an even numerator by step {depth}.")


if __name__ == "__main__":
    main()
