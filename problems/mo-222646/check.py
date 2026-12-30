from hashlib import sha256
from pathlib import Path
import math
import sys


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def declaration(text, name):
    key = f"def {name} "
    require(text.count(key) == 1, f"expected one declaration of {name}")
    return text.split(key)[1].split("\n\n")[0]


def check_sources(upstream, pdf, tex):
    local = Path(__file__).with_name("Implication.lean").read_text()
    inputs = [
        ("statements/mo-222646.lean", "PRSq",
         "439075a12ff988f534a2b145e4e6a8c2a00395413c0e0abf339a25122a4af4a7"),
        ("reductions/mo-222646.R1.lean", "H2",
         "92aa25fc20295f9275fb08d983a0e9bba808cfdfc4d137dea5c093459fd7b9c8"),
    ]
    for file, name, digest in inputs:
        data = (upstream / file).read_bytes()
        require(sha256(data).hexdigest() == digest, file)
        require(declaration(local, name) == declaration(data.decode(), name), name)
    require(sha256(pdf.read_bytes()).hexdigest() ==
            "a699e0885edb8fb632f19dd5a7b0b801561b097d0e4755edde85add9074b160b", "PDF")
    require(sha256(tex.read_bytes()).hexdigest() ==
            "ce8efd5b5df744ffc1f524aa159de260e1e2b71f630a1c5b3adf1aab85d42ccd", "TeX")


def valuation(n):
    require(n > 0, "positive argument")
    return (n & -n).bit_length() - 1


def check_examples():
    # Simplified support conditions only. These do not assert recurrence.
    count = 0
    for q in (4, 8, 12, 16, 20, 128, 256, 512):
        for j in (0, 1, 3):
            b = q // 2 + j * (q**2 // 2)
            for Q in (b + 2, 2 * q**2, 6 * q**2):
                require(Q > b and Q % 2 == b % 2 == 0, (Q, b))
                for n in (1, 2, 5, 11):
                    for ratio in (10_000, 12_345, 20_000):
                        m = ratio * n
                        require(9 < math.log(m / n) < 18, (m, n))
                        u, v = Q * m + 1, Q * n + b
                        require(u >= 5 * v, "sector")
                        for t in (1, 2, 3, 10, 2**40):
                            x = t * 2 * u * v
                            y = t * (u**2 - v**2)
                            z = t * (u**2 + v**2)
                            require(0 < 2 * x < y < z, "size")
                            require(x**2 + y**2 == z**2, "equation")
                            require(valuation(y) == valuation(z) == valuation(t) < valuation(x),
                                    "type II")
                            count += 1
    # The unqualified Pythagorean conclusion permits either orientation.
    require(2 * 20 < 99 and 20**2 + 99**2 == 101**2 and valuation(99) < valuation(20),
            "type II control")
    require(2 * 9 < 40 and 9**2 + 40**2 == 41**2 and valuation(9) < valuation(40),
            "type I control")
    require(count == 4320, count)
    return count


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: check.py UPSTREAM PDF Pythagorean.tex")
    check_sources(*map(Path, sys.argv[1:]))
    print("Both Lean definitions and the PDF and TeX hashes match")
    print(f"{check_examples()} scaled examples passed with both orientation controls")
