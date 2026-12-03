"""Generate packed Lean witnesses for A257497 R1.H1."""

from math import isqrt


def representations():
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
        yield [
            (n - value, z, twin_parameter[n - value])
            for value, z in pentagonals
            if n - value in twin_parameter
        ][:2]


def main():
    choices = list(representations())
    twin_parameters = sorted({(m, r) for row in choices for m, _, r in row})
    ids = {m: index for index, (m, _) in enumerate(twin_parameters)}
    assert len(ids) == len(twin_parameters)
    rows = []
    for row in choices:
        codes = [128 * ids[m] + z + 50 for m, z, _ in row]
        rows.append(codes[0] + 65536 * (codes[1] if len(codes) > 1 else 0))

    print("private def twinValues : ℕ → ℕ")
    for i, (m, _) in enumerate(twin_parameters):
        print(f"  | {i} => {m}")
    print("  | _ => 0")
    for i, (m, r) in enumerate(twin_parameters):
        center = 9 * m + 3 * r
        print(f"\nprivate theorem twin_{i} : T (twinValues {i}) := by")
        print(f"  refine ⟨{r}, by decide, ?_, ?_⟩")
        print(f"  · change Nat.Prime {center - 1}; norm_num")
        print(f"  · change Nat.Prime {center + 1}; norm_num")
    print(f"\nprivate theorem twinsCorrect (i : ℕ) (hi : i < {len(ids)}) : T (twinValues i) := by")
    print("  interval_cases i")
    for i in range(len(ids)):
        print(f"  · exact twin_{i}")

    print("\nprivate def rows : ℕ → List ℕ")
    for start in range(0, len(rows), 30):
        chunk = ", ".join(map(str, rows[start : start + 30]))
        print(f"  | {start // 30} => [{chunk}]")
    print("  | _ => []")


if __name__ == "__main__":
    main()
