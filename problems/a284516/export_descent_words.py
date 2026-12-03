"""Render the short-word overrides emitted by check_reset as a Lean diagram."""

import argparse
from pathlib import Path

from export_reset_policy import varints


def decode(data):
    tokens = iter(varints(data))
    try:
        root = next(tokens)
        count = next(tokens)
        words = []
        for _ in range(count):
            code = str(next(tokens))
            if not 4 <= len(code) <= 7 or not code.startswith("1"):
                raise ValueError("invalid descent word")
            words.append(code[1:])
        rows = []
        for marker in tokens:
            mask, digit = divmod(marker, 16)
            if digit >= 10 or not 0 < mask < 1 << (2 * digit + 3):
                raise ValueError("invalid descent diagram row")
            children = [next(tokens) for _ in range(mask.bit_count())]
            rows.append((marker, children))
    except StopIteration as ex:
        raise ValueError("truncated descent diagram") from ex

    bound = len(words) + len(rows)
    if not 0 <= root <= bound or any(ref > bound for _, row in rows for ref in row):
        raise ValueError("descent diagram reference out of bounds")
    return root, words, rows


def emit(data):
    root, words, rows = decode(data)
    width = max(1, (len(words) + len(rows)).bit_length())
    word_source = ", ".join("[" + ", ".join(word) + "]" for word in words)
    print("import PackedDescent\n\nnamespace A284516DescentWords\n")
    print("set_option maxRecDepth 8192 in")
    print("def witnessData : PackedDescent.DescentWords :=")
    print(f"  ⟨#[{word_source}], #[")
    for start in range(0, len(rows), 64):
        print("    (fun _ => #[")
        for marker, children in rows[start:start + 64]:
            slots = sum(child << (width * index) for index, child in enumerate(children))
            print(f"      ({marker}, {slots}),")
        print("    ]),")
    print(f"  ], {width}, {root}⟩\n\nend A284516DescentWords")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    emit(parser.parse_args().certificate.read_bytes())
