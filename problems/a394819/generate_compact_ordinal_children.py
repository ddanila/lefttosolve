"""Emit the encoded child rows used by the recursive Faro join evaluator."""

import argparse

from generate_ordinal_certificate import ordinal_certificate


def emit(width):
    namespace = f"FaroNineRecursiveChildrenW{width}"
    print(f"import FaroJoinOrdinals\n\nnamespace {namespace}\n")
    print("def fields : Array (Nat × Nat × Nat) := #[")
    print("  (0, 0, 0),")
    print("  (1, 0, 0),")
    for blocks in range(2, 9):
        count, representatives, _ = ordinal_certificate(blocks, width)
        bits = (count - 1).bit_length()
        payload = sum(ordinal << (bits * index) for index, ordinal in enumerate(representatives))
        suffix = "," if blocks < 8 else "]"
        print(f"  ({len(representatives)}, {bits}, {payload:#x}){suffix}")
    print(f"\nend {namespace}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(6, 7))
    emit(parser.parse_args().width)
