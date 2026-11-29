"""Exclude disagreements by finding a decimal zero in each power of two."""

from argparse import ArgumentParser


def verify(last_exponent):
    width = 256
    modulus = 10**width
    residue = 1 << 87
    first_truncated = (modulus - 1).bit_length()
    for exponent in range(87, last_exponent + 1):
        suffix = str(residue)
        # A short suffix after truncation represents actual zero padding.
        if "0" not in suffix and not (exponent >= first_truncated and len(suffix) < width):
            raise AssertionError(
                f"No zero found in the checked suffix of 2^{exponent}"
            )
        residue *= 2
        if residue >= modulus:
            residue -= modulus


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("last_exponent", type=int, nargs="?", default=100_000_000)
    args = parser.parse_args()
    if args.last_exponent < 87:
        parser.error("last_exponent must be at least 87")
    verify(args.last_exponent)
    print(f"Every exponent from 87 through {args.last_exponent} gives a decimal zero.")


if __name__ == "__main__":
    main()
