"""Independent finite checks; run with Python 3. No Lean certification implied."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def single_row(width):
    # Literal eight-colour definition, including strict earlier occurrences.
    states = {(0, 1): 1}
    for _ in range(1, width):
        nxt = defaultdict(int)
        for (last, seen), count in states.items():
            for c in range(8):
                if c == last or c + last == 7:
                    continue
                if c in (2, 3, 4, 5, 6) and not seen & (1 << 1):
                    continue
                if c in (3, 4, 5) and not seen & (1 << 2):
                    continue
                if c == 4 and not seen & (1 << 3):
                    continue
                nxt[c, seen | (1 << c)] += count
        states = nxt
    return sum(states.values())


def labelled_counts(width, height):
    # Four-pair colourings, counted by direct row compatibility, not the formula.
    rows = [p for p in product(range(4), repeat=width)
            if all(p[j] != p[j+1] for j in range(width-1))]
    def successors(p):
        def extend(q):
            j = len(q)
            if j == width:
                yield tuple(q)
                return
            forbidden = set(p[max(0, j-1):min(width, j+2)])
            if q:
                forbidden.add(q[-1])
            for c in range(4):
                if c not in forbidden:
                    yield from extend(q + [c])
        return tuple(extend([]))
    edges = {p: successors(p) for p in rows}
    counts = dict.fromkeys(rows, 1)
    out = []
    for n in range(1, height+1):
        out.append(sum(counts.values()))
        nxt = defaultdict(int)
        for p, count in counts.items():
            for q in edges[p]:
                nxt[q] += count
        counts = nxt
    return out


report = []
for width in range(4, 8):
    seq = f'a{233160+width}'
    data = dict(tuple(map(int, line.split())) for line in
                (ROOT/'sources'/f'{seq}-bfile.txt').read_text().splitlines()
                if line.strip() and not line.startswith('#'))
    initial = single_row(width)
    assert initial == data[1]
    def a(n):
        return initial if n == 1 else 2**(width*n-6)*(2**n+2**width-4)
    assert all(a(n) == v for n, v in data.items())
    b = 2**width
    numerator = [a(1), a(2)-3*b*a(1), a(3)-3*b*a(2)+2*b*b*a(1)]
    assert numerator == {4: [11, -464, 3840], 5: [48, -4096, 67584],
                         6: [236, -41216, 1425408],
                         7: [1248, -446464, 32636928]}[width]
    assert all(data[n] == 3*b*data[n-1]-2*b*b*data[n-2]
               for n in data if n >= 4)
    counts = labelled_counts(width, 12)
    assert all(counts[n-1] == 6*(2**n+2**width-4) for n in range(2, 13))
    assert all(counts[n-1]*2**(width*n)//384 == a(n) for n in range(2, 13))
    report.append(dict(id=seq, width=width, literal_one_row=initial,
                       bfile_terms_checked=len(data), labelled_heights_checked=[2, 12],
                       gf_numerator=numerator, formula_and_recurrence=True))
print(json.dumps(report, indent=2))
