"""Generate Lucas certificates for Range.lean. Run with Python 3."""
from pathlib import Path


def find(n):
    count = 10**n
    for odd in range(1, 100000, 2):
        a = max(1, (count // odd).bit_length())
        m = odd << a
        p = m + 1
        if 2*p > 3*count or pow(10, m//2, p) != p-1:
            continue
        factors = [(2, a)]
        rest = odd
        for r in range(3, 60, 2):
            c = 0
            while rest % r == 0:
                rest //= r
                c += 1
            if c:
                factors.append((r, c))
        if rest == 1 and all(pow(10, m//r, p) != 1 for r, _ in factors):
            return p, factors
    raise ValueError(f"No certificate for {n=}")


def generate():
    for n in range(2, 101):
        p, factors = find(n)
        yield "set_option maxRecDepth 8192 in"
        yield f"private theorem witness{n} : close {n} :="
        yield f"  certified {n} {p} {factors} (by decide +kernel)"
        yield ""
    yield "private theorem witnesses (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 100) : close n := by"
    yield "  interval_cases n"
    for n in range(2, 101):
        yield f"  · exact witness{n}"


if __name__ == "__main__":
    path = Path(__file__).with_name("Range.lean")
    before, rest = path.read_text().split("-- BEGIN GENERATED\n")
    _, after = rest.split("-- END GENERATED\n")
    path.write_text(before + "-- BEGIN GENERATED\n" + "\n".join(generate())
                    + "\n-- END GENERATED\n" + after)
