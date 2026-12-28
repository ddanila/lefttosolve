"""Reproduce the finite checks for MO 346655 from Jain's pinned source."""
from collections import Counter
import hashlib
from itertools import combinations, pairwise
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ENUM = "scripts/draw_enum.c"
OBS = "results/alpha2/learn2/obstructions.jsonl"
LOG = "results/obstructions/c_port/log_1.txt"
CERT = "certs/K7_2planar_drawing_{}.json"
PINS = {
    ENUM: "1968fc89cf7c10a20e9535335a23c4992f07434e202f34dd72d6038d7f099e6a",
    OBS: "377d71793bc48ed3d3570fd3dd52b1f0c9c49ccbc9a4b966510eb5e86d6afcff",
    LOG: "b27e29daddb955fdbe4a6c6ee37b9c4c2dc1f4037956dd228d1a7e72d1292cf4",
    CERT.format(0): "9b6f1b8576efa76c4a4dcb4f038e2b136ec544ccb1b06d823818768cb3145a41",
    CERT.format(1): "181ab999ad9a83157e55af6cb1716e75bb520c9e674d9fbc45c9005a5d8c9871",
}


def source(path):
    data = (Path(sys.argv[1]) / path).read_bytes()
    if hashlib.sha256(data).hexdigest() != PINS[path]:
        raise ValueError(f"Different source file {path}")
    return data.decode("ascii")


def graph6(n, edge):
    bits = "".join(str(int(edge(i, j))) for j in range(n) for i in range(j))
    blocks = (bits[i:i + 6].ljust(6, "0") for i in range(0, len(bits), 6))
    return chr(63 + n) + "".join(chr(63 + int(b, 2)) for b in blocks)


def block(i, j):
    return (i // 3 - j // 3) % 5 in (0, 1, 4)


def check_obstruction(exe):
    small, large = (graph6(n, block) for n in (12, 13))
    obs = json.loads(source(OBS).splitlines()[173])
    assert (obs["n"], obs["m"], obs["g6"]) == (13, 45, large)
    assert sum(block(i, j) for i, j in combinations(range(13), 2)) == 45
    cases = [graph6(n, lambda i, j: True) for n in (7, 8)] + [small, large]
    result = subprocess.run([exe, "-v"], input="\n".join(cases) + "\n",
                            capture_output=True, text=True, check=True)
    records = [json.loads(row) for row in result.stdout.splitlines()]
    assert [r["g6"] for r in records] == cases
    assert [r["two_planar"] for r in records] == [True, False, True, False]
    assert result.stderr.endswith(source(LOG))
    print("C5[K3] contains", large, "with 0 drawings. All three controls agree.")


# Write out every final rotation system without changing search or deduplication.
DUMP = r"""
        if (cur_t == last_t) {
            for (int x = 0; x < D->nn; ++x) {
                for (int i = 0; i < D->deg[x]; ++i) {
                    if (i) fputc(',', stderr);
                    fprintf(stderr, "%u", (unsigned)D->rot[x][i]);
                }
                fputc(x+1 == D->nn ? '\n' : ' ', stderr);
            }
        }
"""


def paths(rot):
    """Trace real edges through opposite ports and check the drawing on the sphere."""
    assert all(len(set(ns)) == len(ns) == (6 if a < 7 else 4)
               for a, ns in enumerate(rot))
    darts = {(a, b) for a, ns in enumerate(rot) for b in ns}
    assert darts == {(b, a) for a, b in darts} and all(a != b for a, b in darts)
    left = darts.copy()
    faces = 0
    while left:
        a, b = start = min(left)
        faces += 1
        while True:
            left.remove((a, b))
            a, b = b, rot[b][rot[b].index(a) - 1]
            if (a, b) == start:
                break
    assert len(rot) - len(darts) // 2 + faces == 2
    edges = {}
    seen = set()
    for i in range(7):
        for j in rot[i]:
            chain = [i, j]
            while chain[-1] >= 7:
                a, b = chain[-2:]
                assert len(chain) < 4
                chain.append(rot[b][rot[b].index(a) - 2])
            if i < chain[-1]:
                key = i, chain[-1]
                assert key not in edges and len(chain) == len(set(chain))
                edges[key] = chain
                for a, b in pairwise(chain):
                    assert (a, b) not in seen
                    seen.update(((a, b), (b, a)))
    assert seen == darts and set(edges) == set(combinations(range(7), 2))
    for p, q in combinations(edges.values(), 2):
        assert len(set(p) & set(q)) <= 1
    return list(edges.values())


def saturated(rot):
    chains = paths(rot)
    walls = {e for p in chains if len(p) == 4 for e in pairwise(p)}
    walls |= {(b, a) for a, b in walls}
    return chains, walls


def certificates():
    # c_i uses integer 7+i. A test edge crosses the Jordan curve once.
    cases = [([10, 11, 3, 14, 13, 15, 5], [4, 10, 8, 1]),
             ([7, 9, 8, 5, 15, 10, 3], [4, 7, 2])]
    counts = []
    for case, (cycle, line) in enumerate(cases):
        def index(x):
            return int(x[1:]) + (7 if x[0] == "c" else 0)

        data = json.loads(source(CERT.format(case)))
        order = sorted(data["rotation"], key=index)
        assert list(map(index, order)) == list(range(len(order)))
        rot = [[index(v) for v in data["rotation"][x]] for x in order]
        chains, walls = saturated(rot)
        counts.append(sum(len(p) == 4 for p in chains))
        assert len(cycle) == len(set(cycle))
        assert {x for x in cycle if x < 7} == {3, 5}
        assert set(pairwise(cycle + cycle[:1])) <= walls
        assert {line[0], line[-1]}.isdisjoint(cycle)
        assert line in chains or line[::-1] in chains
        assert set(cycle) & set(line) == {cycle[0]}
        neighbours = rot[cycle[0]]
        assert (neighbours.index(cycle[1]) - neighbours.index(cycle[-1])) % 4 == 2
    assert counts == [7, 6]
    print("Both K7 certificates have a separating cycle through v3 and v5.")


def check_regions(exe):
    result = subprocess.run([exe, "-a"], input=graph6(7, lambda i, j: True) + "\n",
                            capture_output=True, text=True, check=True)
    assert json.loads(result.stdout)["two_planar"] is True
    stats = Counter()
    for row in result.stderr.splitlines():
        rot = [[int(v) for v in adj.split(",")] for adj in row.split()]
        chains, walls = saturated(rot)
        # Omit crossings that lie only on edges with fewer than two crossings.
        reached = {0}
        for _ in rot:
            reached |= {b for a, b in walls if a in reached}
        assert set(range(7)) <= reached == {a for a, _ in walls}
        rest = walls.copy()
        sizes = []
        while rest:
            a, b = start = min(rest)
            boundary = set()
            while True:
                rest.remove((a, b))
                if b < 7:
                    boundary.add(b)
                k = rot[b].index(a)
                while True:
                    k = (k + 1) % len(rot[b])
                    if (b, rot[b][k]) in walls:
                        break
                a, b = b, rot[b][k]
                if (a, b) == start:
                    break
            sizes.append(len(boundary))
        assert len(reached) - len(walls) // 2 + len(sizes) == 2
        assert max(sizes) < 7
        stats[sum(len(p) == 4 for p in chains), max(sizes)] += 1
    assert stats == {(7, 6): 2520, (6, 3): 1680}
    print("K7 counts by number of saturated edges and largest boundary", dict(stats))


def build(work, code, name, *options):
    exe = work / name
    subprocess.run(["cc", "-Wall", "-Wextra", "-O2", *options, "-x", "c",
                    "-", "-o", exe], input=code, text=True, check=True)
    return exe


def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Run python3 check.py PATH_TO_TWO_PLANAR_CHI without -O")
    for path in PINS:
        source(path)
    certificates()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        code = source(ENUM)
        marker = "    if (set_insert(code, n)) {"
        assert code.count(marker) == 1
        check_regions(build(work, code.replace(marker, marker + DUMP), "dump"))
        check_obstruction(build(work, code, "original"))
        check_obstruction(build(work, code, "control", "-DCANON_ROOTED",
                                "-fsanitize=undefined", "-fno-sanitize-recover=all"))


if __name__ == "__main__":
    main()
