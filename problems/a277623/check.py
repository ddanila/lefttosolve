"""Check the two exact gap rules and the greedy order of an OEIS b-file."""
import argparse
from itertools import count
from pathlib import Path


def after_digits(value, debt):
    for char in str(value):
        digit = int(char)
        if digit % 2:
            if debt:
                return None
            debt = digit
        elif debt:
            debt -= 1
        else:
            return None
    return debt


def verify(path):
    seen = {1}
    term_debt = digit_debt = 1
    odd_boundaries = []
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    if rows[0] != (1, 1):
        raise ValueError("the sequence must start at 1")
    for expected_index, (index, value) in enumerate(rows[1:], 2):
        if index != expected_index:
            raise ValueError(f"missing index {expected_index}")
        for candidate in count(2 if term_debt else 1, 2):
            if candidate in seen:
                continue
            remaining = after_digits(candidate, digit_debt)
            if remaining is not None:
                break
        if candidate != value:
            raise ValueError(f"term {index} is {value}, expected {candidate}")
        if value % 2:
            odd_boundaries.append((index, value, digit_debt))
            term_debt = value
        else:
            term_debt -= 1
        digit_debt = remaining
        seen.add(value)
    return len(rows), odd_boundaries


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path)
    rows, boundaries = verify(parser.parse_args().bfile)
    print(f"Verified {rows} terms")
    for index, value, debt in boundaries:
        print(index, value, debt)
