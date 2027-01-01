"""Generate sparse proof data from endpoint propagation, for checking by Lean."""

import argparse
from collections import defaultdict, deque
from itertools import pairwise
from pathlib import Path


class Search:
    def __init__(self):
        self.data = {0: 0}
        self.when = {0: 0}
        self.source = {0: 0}
        self.adj = defaultdict(list)
        self.bad = {}

    def try_value(self, m, t):
        """Commit a consistent closure or return a contradiction trace."""
        # A queue item is (position, value, signed center). A positive
        # center means left-to-right propagation. Zero starts the trial.
        work = deque([(m, t, 0)])
        trial = {}
        how = {}
        trail = []

        def read(i):
            return trial.get(i, self.data.get(i))

        while work:
            i, v, parent = work.popleft()
            if read(i) is not None and read(i) == v:
                continue
            if read(i) is not None or v <= 0:
                conflict = (i, v, parent)
                break
            trial[i] = v
            how[i] = parent
            left, right = max(0, i - v), i + v
            self.adj[left].append((i, right, v))
            self.adj[right].append((i, left, -v))
            trail.append((i, left, right))
            if read(left) is not None:
                work.append((right, read(left) + v, i))
            if read(right) is not None:
                work.append((left, read(right) - v, -i))
            for c, y, d in self.adj.get(i, ()):
                work.append((y, v + d, c if d > 0 else -c))
        else:
            assert len(trial) <= 64
            for j, (i, v) in enumerate(trial.items()):
                self.when[i] = m * 65536 + j
                self.source[i] = how[i]
            self.data.update(trial)
            return
        # Only record those instructions needed for the eventual collision.
        out = []
        done = set()

        def visit(i):
            if i in done or i not in trial:
                return
            done.add(i)
            if how[i]:
                derive(how[i])

        def derive(c):
            visit(abs(c))
            v = read(abs(c))
            visit(max(0, c - v) if c > 0 else -c + v)
            out.append(c)

        i, v, parent = conflict
        visit(i)
        derive(parent)
        for i, left, right in reversed(trail):
            self.adj[left].pop()
            self.adj[right].pop()
        return out

    def build(self, N):
        for m in range(1, N + 1):
            if m not in self.data:
                d = 1
                while (log := self.try_value(m, d)) is not None:
                    self.bad[m, d] = log
                    d += 1
                assert d == self.data[m]
            assert self.when[m] <= m * 65536


def pages(words):
    """Emit a binary table, splitting indices by their least significant bit."""
    if not words:
        return "(.word 0)"
    if len(words) == 1 and 0 in words:
        return f"(.word 0x{words[0]:x})"
    even, odd = {}, {}
    for i, x in words.items():
        (odd if i % 2 else even)[i // 2] = x
    return "(.fork " + pages(even) + "\n" + pages(odd) + ")"


def layout(a):
    """Encode each entry and the trials at the associated free sites."""
    rows = defaultdict(int)
    for i, v in a.data.items():
        base, off = divmod(a.when[i], 65536)
        r = 64 * base + off
        c = abs(a.source[i])
        assert off < 64 and r < 2**20 and c < 2**17 and v < 2**16
        rows[i // 128] |= (v | r << 16 | c << 36) << (53 * (i % 128))
    logs = defaultdict(int)
    for (m, d), instrs in a.bad.items():
        assert len(instrs) <= 13 and max(map(abs, instrs)) < 65536
        code = sum(abs(c) << (16 * j) for j, c in enumerate(instrs))
        logs[m] |= code << (208 * (d - 1))
    return f"""import Proposed

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
namespace A381003.Prefix

noncomputable def entries : Pages :=
{pages(rows)}

noncomputable def trials : Pages :=
{pages(logs)}

noncomputable def tab : Cert :=
  ⟨unpack entries, trials.get, 10000, {max(a.data) + 1}, {max(i + v for i, v in a.data.items())}⟩

noncomputable def passing (i : ℕ) : Bool :=
  tab.check i && (decide (10000 < i) || tab.val i == proposed i)

end A381003.Prefix
"""


def values(a):
    rows = defaultdict(int)
    for i in range(10001):
        v = a.data[i]
        assert v < 8192
        rows[i // 128] |= v << (13 * (i % 128))
    return f"""import Prefix

/-!
The proposed first 10,001 values of A381003, packed into 13-bit slots.
The mathematical statement about these values is in Verified.lean.
-/
namespace A381003.Prefix

def digits : Pages :=
{pages(rows)}

def proposed (i : ℕ) := (digits.get (i/128) >>> (13*(i%128))) % 8192

end A381003.Prefix
"""


def parts():
    # Keep kernel reduction depth and peak memory bounded on each interval.
    bounds = [
        *range(0, 10000, 500),
        *range(10000, 26000, 2000),
        *range(26000, 119368, 4000),
        119368,
    ]
    return list(pairwise(bounds))


def proof(pieces):
    def chain(p):
        if len(p) == 1:
            return f"pass{p[0][0]}"
        split = len(p) // 2
        return f"(join {chain(p[:split])}\n    {chain(p[split:])})"

    out = """import Packed

namespace A381003.Prefix
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

"""
    for lo, hi in pieces:
        out += f"""theorem pass{lo} : Holds passing {lo} {hi} :=
  testing _ _ _ (by decide +kernel)

"""
    out += f"""theorem passed : Holds passing {pieces[0][0]} {pieces[-1][1]} :=
  {chain(pieces)}

end A381003.Prefix
"""
    return out


def prepare():
    """Generate the three inputs deterministically. Lean checks the results."""
    a = Search()
    a.build(10000)
    outputs = {"Proposed": values(a), "Packed": layout(a), "Batches": proof(parts())}
    return a, outputs


def render(a):
    """Output the conjectured prefix in the OEIS b-file format."""
    return "".join(f"{i} {a.data[i]}\n" for i in range(10001)).encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write the generated Lean modules to this directory"
    )
    parser.add_argument(
        "--table", type=Path, help="compare proposed terms with an OEIS b-file"
    )
    args = parser.parse_args()
    state, modules = prepare()
    if args.table and args.table.read_bytes() != render(state):
        raise SystemExit("The proposed terms differ from the supplied file")
    print(
        f"{len(state.data):,} entries, {len(state.bad):,} rejected trials, "
        f"{sum(map(len, state.bad.values())):,} instructions, "
        f"longest trial {max(map(len, state.bad.values()))}"
    )
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        for name, text in modules.items():
            (args.out / (name + ".lean")).write_text(text)
