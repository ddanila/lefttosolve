"""Verify every admissible order and every distinct pair of rows."""
from hashlib import sha256
from pathlib import Path
import re
import sys

BASE = Path(__file__).resolve().parents[2]
PROOF = BASE / "proofs/arxiv-2307.09736.R1.H1.R1.H2.R1.H1.lean"


def admissible():
    """Only orders n+1 can satisfy the exclusions in [n, n+3]."""
    orders = {2**k for k in range(10)}
    for p in range(2, 301):
        if any(p % d == 0 for d in range(2, p)):
            continue
        q = p
        while q <= 150:
            if q % 4 == 1:
                m = 2 * (q + 1)
                while m <= 303:
                    orders.add(m)
                    m *= 2
            q *= p
    return [n for n in range(3, 301, 4) if n + 1 not in orders]


def signs(mask, v):
    return [1 - 2 * ((mask >> i) & 1) for i in range(v)]


def propus(v, ma, mb, md):
    """Expand each circulant and reversed circulant in the Propus array."""
    a, b, d = [signs(m, v) for m in (ma, mb, md)]
    blocks = [[], [], [], []]
    for i in range(v):
        x = [a[(j - i) % v] for j in range(v)]
        y = [b[(-i - j) % v] for j in range(v)]
        z = [d[(-i - j) % v] for j in range(v)]
        u = [b[(i + j) % v] for j in range(v)]
        w = [d[(i + j) % v] for j in range(v)]
        blocks[0].append(x + y + y + z)
        blocks[1].append(y + [-c for c in w + x] + u)
        blocks[2].append(y + [-c for c in x] + w + [-c for c in u])
        blocks[3].append(z + u + [-c for c in u + x])
    return [row for block in blocks for row in block]


def bordered():
    """Rebuild the order-260 certificate from the three length-64 sign rows.

    Source: vatskishan03/Hadamard, symmetric/260/certificate.json, commit
    d885022144ba6bf4efa8315e14871a3736947527. Bit 1 represents -1.
    """
    a, b, d = [signs(m, 64) for m in
               (0xfc264ad116a4c87e, 0xd8cc128d7446fa7a, 0x9f43075c75c185f2)]
    # The published array uses b[i-j] for the unreversed blocks.
    b = [b[-i] for i in range(64)]
    assert [sum(a), sum(b), sum(d)] == [2, 0, 0]
    k = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
    # -K S K^T / 4, with S the block row sums.
    def corner(x, y):
        return (-x[0]*y[0] + x[1]*y[2] + x[2]*y[1] + x[3]*y[3]) // 2

    rows = [[corner(x, y) for y in k] + [e for e in x for _ in range(64)] for x in k]
    blocks = [[], [], [], []]
    for i in range(64):
        x = [a[(j - i) % 64] for j in range(64)]
        y = [b[(j - i) % 64] for j in range(64)]
        z = [d[(j - i) % 64] for j in range(64)]
        bt = [b[(i - j) % 64] for j in range(64)]
        dt = [d[(i - j) % 64] for j in range(64)]
        br = [b[(-i - j) % 64] for j in range(64)]
        dr = [d[(-i - j) % 64] for j in range(64)]
        blocks[0].append(k[0] + x + y + y + z)
        blocks[1].append(k[1] + bt + dr + [-c for c in x + br])
        blocks[2].append(k[2] + bt + [-c for c in x + dr] + br)
        blocks[3].append(k[3] + dt + [-c for c in br] + br + [-c for c in x])
    rows.extend(row for block in blocks for row in block)
    csv = "".join(",".join(map(str, row)) + "\n" for row in rows)
    assert sha256(csv.encode()).hexdigest() == (
        "948586d6b68bc9a3c52ce2259903ad13f46ec54a800ee5cb8511b5a69d83eabe")
    return rows


def paley():
    residues = {j * j % 283 for j in range(1, 283)}
    return [[1] * 284] + [
        [1] + [1 if (i + j) % 283 in residues else -1 for j in range(283)]
        for i in range(283)]


def packed(row):
    return sum(1 << j for j, x in enumerate(row) if x == -1)


def check():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(30000)
    src = PROOF.read_text()
    triples = re.findall(r"propus \(v := (\d+)\) (\d+) (\d+) (\d+)", src)
    mats = {4 * int(t[0]): propus(*map(int, t)) for t in triples}
    for v, m in [(260, bordered()), (284, paley())]:
        value = int(re.search(rf"def bits{v} : ℕ := (\d+)", src).group(1))
        assert value == sum(packed(row) << (i * v) for i, row in enumerate(m))
        mats[v] = m
    cases = admissible()
    surv = re.search(r"def survivingList : List ℕ :=\s*\[([^]]+)\]", src)
    assert cases == [int(x) for x in surv.group(1).split(",")]
    pairs = 0
    for n in cases:
        order = n + 1
        if order not in mats:
            prev = mats[order // 2]
            mats[order] = [r + r for r in prev] + [r + [-x for x in r] for r in prev]
        m = mats[order]
        assert len(m) == order and all(len(r) == order and set(r) <= {-1, 1} for r in m)
        assert m == list(map(list, zip(*m)))
        rows = [packed(r) for r in m]
        cut = (1 << n) - 1
        for i, a in enumerate(rows):
            for b in rows[:i]:
                assert (a ^ b).bit_count() * 2 == order
                if i < n:
                    assert abs(n - 2 * ((a ^ b) & cut).bit_count()) == 1
                    pairs += 1
    print(len(cases), "orders:", *cases)
    print(pairs, "distinct row pairs after deletion, all absolute inner products 1")


if __name__ == "__main__":
    check()
