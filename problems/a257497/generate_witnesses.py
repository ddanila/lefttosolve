"""Generate packed Lean witnesses for A257497 R1.H1."""

from math import isqrt


def packed_rows():
    count = 3000
    limit = 9 * count + 7
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = b"\0" * ((limit - p * p) // p + 1)

    twin_parameter = {}
    for m in range(count):
        for r in range(3):
            center = 9 * m + 3 * r
            if center >= 3 and prime[center - 1] and prime[center + 1]:
                twin_parameter[m] = r
                break

    pentagonals = sorted(
        ((z * (3 * z - 1) // 2, z) for z in range(-50, 51) if z),
        reverse=True,
    )
    for n in range(1, count + 1):
        codes = [
            3 * (z + 50) + twin_parameter[n - value]
            for value, z in pentagonals
            if n - value in twin_parameter
        ]
        yield codes[0] + 512 * (codes[1] if len(codes) > 1 else 0)


def main():
    rows = list(packed_rows())
    twins = [0] * len(rows)
    for n, row in enumerate(rows, 1):
        for code in (row % 512, row // 512):
            if code == 0:
                continue
            z, r = code // 3 - 50, code % 3
            m = n - z * (3 * z - 1) // 2
            twins[m] = r + 1

    for name, table in (("twinBlocks", twins), ("rows", rows)):
        print(f"private def {name} : ℕ → List ℕ")
        for start in range(0, len(table), 30):
            chunk = ", ".join(map(str, table[start : start + 30]))
            print(f"  | {start // 30} => [{chunk}]")
        print("  | _ => []")
        print()


if __name__ == "__main__":
    main()
