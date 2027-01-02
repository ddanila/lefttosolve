"""Cross-check A394657 by trial division and direct unordered-pair counts."""

import argparse
from ast import literal_eval
from hashlib import sha256
from math import isqrt
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
PROOF = HERE.parents[1] / "proofs" / "oeis-a394657.R1.H2.R1.H2.R1.H1.lean"
LIMIT = 20_600


def smooth(d):
    assert d > 0
    for p in (2, 3):
        while d % p == 0:
            d //= p
    return d == 1


def trial(limit):
    """Scan all integers in order. Never enumerate the smooth gaps."""
    terms = [2]
    for q in range(3, limit + 1, 2):
        if all(q % d for d in range(3, isqrt(q) + 1, 2)) and smooth(q - terms[-1]):
            terms.append(q)
    return terms


def read_oeis(seq, digest):
    data = subprocess.check_output([
        "curl", "-fsS", "--compressed", "--max-time", "20", f"https://oeis.org/A{seq}/b{seq}.txt",
    ])
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"A{seq} has changed. Check its current entry before comparing.")
    return [tuple(map(int, row.split())) for row in data.splitlines()
            if row.strip() and not row.startswith(b"#")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oeis", action="store_true", help="compare both public OEIS tables")
    args = parser.parse_args()
    terms = trial(2 * LIMIT)
    assert len(terms) == 2800 and terms[-1] == 41189
    assert terms[29:31] == [113, 131]
    text = PROOF.read_text()
    bits = int(re.search(r"def chain : ℕ := (0x[0-9a-f]+)", text)[1], 16)
    small = literal_eval(re.search(r"def small : List ℕ := (\[.*\])", text)[1])
    assert bits == sum(1 << p for p in terms)
    assert len(small) == 94 and set(small) <= set(terms) and max(small) == 887

    # Iterate unordered pairs in order of their smaller entry.
    first, counts = [0] * (LIMIT + 1), [0] * (LIMIT + 1)
    for i, p in enumerate(terms):
        if p > LIMIT:
            break
        for q in terms[i:]:
            if p + q > 2 * LIMIT:
                break
            if (p + q) % 2:
                continue
            n = (p + q) // 2
            if not counts[n]:
                first[n] = p
            counts[n] += 1
    assert counts[1:4] == [0, 1, 1] and counts[65] == 6
    assert all(counts[3:]) and set(first[3:]) == set(small)
    assert [n for n, p in enumerate(first) if p >= 887] == [13808]
    assert 26729 in terms and 887 + 26729 == 2 * 13808
    least = min(counts[10301:])
    at = [n for n in range(10301, LIMIT + 1) if counts[n] == least]
    assert (least, at) == (53, [11021, 11024])
    print(f"{len(terms)} terms, last {terms[-1]}, {len(small)} distinct least summands")
    print("Every n from 3 to 20600 works. Unique worst case 27616 = 887 + 26729.")
    print(f"Fewest unordered representations on the assigned interval = {least} at n = {at}")
    if args.oeis:
        a = read_oeis(393798, "5ab78fcc70153b31cbb150a9f7b412e9c6dc9fbe08718bcb6124798d3b702456")
        b = read_oeis(394657, "ecfa14b3659ef48008acdfd626cea3e49d9c0fe33248345c29fb75a13767d3e3")
        assert a == list(enumerate(terms[:62], 1))
        assert b == list(enumerate(counts[1:86], 1))
        print("Matched all 62 A393798 terms and all 85 A394657 counts.")


if __name__ == "__main__":
    main()
