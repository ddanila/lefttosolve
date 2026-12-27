"""Reproduce the 230-to-229 state change from the checked Lean files.

Run with scripts/capped.sh timeout 1800 python3 problems/constant14/check_compression.py.
The finite checks explain the construction. Lean checks the unbounded simulation.
"""

from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
ORIGINAL = "Constant14.c14_le_748.R3.H3.R2"
COMPRESSED = "Constant14.c14_upper_bound_improved.R1.H2.R1"

# The same straight-line instruction sequence, with different parentheses.
PAIRS = {
    104: (46, 91),
    105: (104, 103),
    113: (83, 101),
    114: (113, 112),
    119: (98, 114),
    120: (119, 118),
    142: (141, 164),
    143: (62, 142),
    165: (99, 143),
}


def read_files(name, size):
    reduction = (ROOT / "reductions" / f"{name}.lean").read_text()
    sources = [(ROOT / "proofs" / f"{name}.H{j}.lean").read_text() for j in (1, 2)]
    literal, = re.findall(r"let w := (0x[0-9a-f]+) >>>", reduction)
    assert all(src.count(literal) == 2 for src in sources)
    packed = int(literal, 16)
    table = {}
    for q in range(size):
        for bit in (0, 1):
            word = (packed >> (10 * (2 * q + bit))) & 1023
            table[q, bit] = (word >> 2, (word >> 1) & 1, word & 1)
            assert word >> 2 <= size
    assert packed >> (20 * size) == 0
    assert [k for k, (t, _, _) in table.items() if t == size] == [(68, 1)]

    def program(src):
        pairs = src.split("def ndl :", 1)[1].split("def infl :", 1)[0]
        codes = re.findall(r"\(\.([A-Z]) ?([0-9]*)\)", pairs)
        info = src.split("def infl :", 1)[1].split("end ", 1)[0]
        states = list(map(int, re.findall(r"^  \(([0-9]+), \[", info, re.M)))
        assert len(codes) == 378 and len(states) == 189
        nodes = list(zip(codes[::2], codes[1::2]))
        return nodes, states

    nodes, states = program(sources[0])
    assert program(sources[1]) == (nodes, states)
    return table, nodes, states, sources[0]


def flatten(nodes, j):
    if j in (38, 41, 45, 51, 56, 59, 61, 64, 145, 163):
        return [j]
    result = []
    for kind, arg in nodes[j]:
        if kind == "N":
            result.extend(flatten(nodes, int(arg)))
        else:
            assert (kind, arg) == ("I", "1")
            result.append("increment")
    return result


def check():
    old, tree, state, external = read_files(ORIGINAL, 230)
    new, updated, moved, external_new = read_files(COMPRESSED, 229)
    assert flatten(tree, 169) == flatten(updated, 169)
    assert {i for i in range(189) if tree[i] != updated[i]} == set(PAIRS)
    candidate = old.copy()
    for j, pair in PAIRS.items():
        assert updated[j] == tuple(("N", str(x)) for x in pair)
        for bit, child in enumerate(pair):
            candidate[state[j], bit] = state[child], bit, 1

    # Node 141 is entered on 0, node 101 on 1. They used states 118 and 152.
    assert state[141] == 118 and state[101] == 152
    assert candidate[118, 0] == candidate[152, 0] == (155, 0, 1)
    for entry, context in [(141, 0), (101, 1)]:
        incoming = {bit for edges in updated for bit, dst in enumerate(edges)
                    if dst == ("N", str(entry))}
        assert incoming == {context}
        via, written, right = candidate[148, context]
        assert (written, right) == (context, 1)
        assert candidate[via, 1] == candidate[state[entry], 1]
    candidate[118, 1] = (148, 1, 0)
    del candidate[152, 0], candidate[152, 1]

    def rename(q):
        return {152: 118, 229: 152, 230: 229}.get(q, q)

    assert moved == [rename(q) for q in state]
    assert new == {(rename(q), b): (rename(v), w, d)
                   for (q, b), (v, w, d) in candidate.items()}

    # The two binary stacks hold the tape, with the current cell at right % 2.
    chunks = re.findall(r" : brun (\d+) ", external)
    assert chunks == re.findall(r" : brun (\d+) ", external_new)
    steps = sum(2 ** int(x) for x in chunks)
    assert steps == 408419
    state_id = left = right = 0
    for _ in range(steps):
        key = state_id, right & 1
        assert old[key] == new[key]
        state_id, write, direction = new[key]
        if direction == 1:
            left, right = 2 * left + write, right >> 1
        else:
            left, right = left >> 1, (left & 1) + 2 * write + 4 * (right >> 1)
    assert (state_id, left, right.bit_length()) == (84, 1, 707)
    print(f"Identical program order and first {steps:,} transitions. "
          f"Verified all {len(new)} rows of the 229-state machine.")


if __name__ == "__main__":
    check()
