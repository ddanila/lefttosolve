"""Compare both programs with direct enumeration for small boundaries."""
import os
from pathlib import Path
import subprocess
import tempfile


def direct(n):
    a = [x*(3*x-2) for x in range(-n, n+1) if x*(3*x-2) <= n]
    sums = [x+y for x in a for y in a if x <= y and x+y <= n]
    support = set(sums)
    shifts = sorted({3**u+3**v for u in range(12) for v in range(12)
                     if 3**u+3**v <= n})
    unseen = set(range(2, n+1))
    body = []
    for i, s in enumerate(shifts, 1):
        hit = unseen.intersection(t+s for t in support)
        if hit:
            body.append(f"rank {i} shift {s} count {len(hit)} max {max(hit)}")
            unseen -= hit
    assert not unseen
    return len(sums), len(support), body, f"covered {n-1} exceptions 0"


def main():
    directory = Path(__file__).resolve().parent
    limits = [2, 3, 5, 6, 8, 63, 64, 65, 79, 83, 242, 243, 244, 512, 729,
              730, 1024, 4095, 4096, 4097, 10000, 98416]
    with tempfile.TemporaryDirectory() as tmp:
        for src in ("check", "sieve"):
            exe = Path(tmp)/src
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                            "-fopenmp", str(directory/(src+".cpp")), "-o", str(exe)],
                           check=True)
            for n in limits:
                count, norms, body, end = direct(n)
                out = subprocess.run([str(exe), str(n)], capture_output=True,
                                     check=True, text=True,
                                     env=dict(os.environ, OMP_NUM_THREADS="2"))
                if src == "check":
                    start = f"pairs {count} distinct {norms}"
                    end += " first 0 last 0"
                else:
                    start = f"norms {norms}"
                assert out.stdout.splitlines() == [start, *body, end], (src, n)
            print(src, len(limits), "limits matched direct enumeration")


if __name__ == "__main__":
    main()
