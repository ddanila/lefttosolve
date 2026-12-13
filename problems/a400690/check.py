"""Small wheel cross-check and a positive control for both lifting paths."""
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import tempfile


def choices(b):
    return prod(sum(gcd(6*z+s, 5005) == 1 for s in (-1, 1)) for z in range(b, b+20))


def check():
    counts = Counter(choices(b) for b in range(5005))
    print("assignments per residue", sorted(counts.items()))
    print("eligible residues", 5005-counts[0])
    assert all(2 <= b % 35 <= 14 for b in range(5005) if choices(b))
    # @shayan621993 reported these two 13-block runs on the step desk.
    # Both starts pass the stronger 20-block alignment used by the search.
    expected = {61501443, 874166593}
    text = Path(__file__).with_name("blocks.cpp").read_text()
    short = text.replace("1u<<20", "1u<<13").replace("j<20", "j<13").replace("U,20", "U,13")
    results = []
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)/"short.cpp"
        exe = Path(work)/"short"
        for variant in (short, short.replace("stop>=11", "stop>=8")):
            source.write_text(variant)
            subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp",
                            str(source), "-o", str(exe)], check=True)
            out = subprocess.check_output([str(exe), "8"], text=True)
            found = set()
            for row in out.splitlines():
                if row.startswith("WITNESS "):
                    b, *primes = map(int, row.split()[1:])
                    assert len(primes) == 13
                    for j, p in enumerate(primes):
                        assert abs(p-6*(b+j)) == 1
                        assert all(p % d for d in range(2, isqrt(p)+1))
                    found.add(b)
            assert expected <= found
            results.append(found)
    assert results[0] == results[1]
    print("matching 13-block starts", sorted(results[0]))


if __name__ == "__main__":
    check()
