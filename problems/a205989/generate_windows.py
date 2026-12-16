"""Generate Lean data and proof hints. Lean rechecks every hint by reduction."""
import json
from collections import Counter
from pathlib import Path
from windows import clause


def factors(n):
    result = []
    p = 2
    while n > 1:
        if n % p:
            p += 1
        else:
            result.append(p)
            n //= p
    return result


def tree(rows):
    active = {}
    for i, row in rows.items():
        if 1 in row:
            continue
        row = row - {0}
        if not row:
            return f'.close {i}'
        active[i] = row
    i = min(active, key=lambda k: len(active[k]))
    force = len(active[i]) == 1
    e = (next(iter(active[i])) if force else
         Counter(x for row in active.values() for x in sorted(row)).most_common(1)[0][0])
    bit = e.bit_length() - 1

    def child(value):
        return tree({j: frozenset(x ^ e ^ value if (x >> bit) & 1 else x for x in row)
                     for j, row in active.items()})

    if force:
        return f'.force {i} {bit} {e} ({child(1)})'
    return f'.split {bit} {e} ({child(1)}) ({child(0)})'


def render(e, low, high, rows):
    data = []
    for t, b, y in rows:
        h = (-1000 * e * y) % t
        u = t * b - h
        choices = [factors(s) for s in range(low*u//100+1, (high*(u+t)+99)//100)
                   if s % t == y]
        data.append(f'  ⟨{factors(t)}, {b}, {y}, {h}, {choices}⟩')
    proof = tree({i: clause(e, low, high, *r) for i, r in enumerate(rows)})
    name = f'w{e}_{low}'
    return (f'def {name} : List Row := [\n' + ',\n'.join(data) + ']\n\n'
            f'def {name}Cert : Cert := {proof}\n\n'
            f'theorem {name}Ok : verify {e} {low} {high} {name} {name}Cert = true := by decide +kernel\n')


if __name__ == '__main__':
    root = Path(__file__).parent
    records = json.loads((root / 'windows.json').read_text())
    text = 'import Rows\n\nnamespace ShortCover.Parity\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n\n'
    text += '\n'.join(render(*row) for row in records)
    (root / 'Certificates.lean').write_text(text + '\nend ShortCover.Parity\n')
