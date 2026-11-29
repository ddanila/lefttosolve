"""Generate polynomial totals for independent kernel-checkable face batches."""

from collections import Counter
from itertools import combinations
import sys

from check import net
from clamped_distances import period_product
from distance_bounds import lift_distances
from polytope import facet_triangles, growth_polytope


BATCH = 8
COMMON = Counter({d: 3 for d in (9, 12, 16, 21, 30)})


def chunk_totals(archive):
    graph = net(archive)
    _, points, facets = growth_polytope(graph)
    representatives = {}
    for normal, bound in facets:
        for face in facet_triangles(points, normal, bound):
            rays = [points[p][1:] for p in face]
            for length in range(4):
                for subset in combinations(rays, length):
                    rep = tuple(sum(v[i] for _, v in subset) for i in range(3))
                    periods = Counter(d for d, _ in subset)
                    assert representatives.setdefault(rep, periods) == periods
    distances = lift_distances(graph, representatives)
    cells = sorted(representatives)
    assert len(cells) == 297
    for i in range(0, len(cells), BATCH):
        polynomial = Counter()
        for z in cells[i:i+BATCH]:
            factors = period_product((COMMON - representatives[z]).elements())
            starts = Counter(distances[u, *z] for u in graph)
            for degree, count in starts.items():
                for j, value in enumerate(factors):
                    polynomial[degree+j] += count*value
        degree = max(k for k, value in polynomial.items() if value)
        yield [polynomial[k] for k in range(degree+1)]


def lean_certificate(chunks):
    count = len(chunks)
    print("""import FaceChunks
import Mathlib.Tactic.IntervalCases

namespace A299898

open Coefficients OMA.S_oeis_a299898

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def chunkTotal : ℕ → Code""")
    for i, row in enumerate(chunks):
        lines = [", ".join(map(str, row[j:j+16])) for j in range(0, len(row), 16)]
        print(f"  | {i} => [" + ",\n      ".join(lines) + "]")
    print("  | _ => []\n")
    for i in range(count):
        print(f"private theorem computed{i} : chunkCode {i} = chunkTotal {i} := by decide +kernel")
    print(f"""
private theorem chunks_checked : ∀ i < {count}, chunkCode i = chunkTotal i := by
  intro i hi
  interval_cases i""")
    for i in range(count):
        print(f"  · exact computed{i}")
    print(f"""
private def totalCode : Code := sumCodes ((List.range {count}).map chunkTotal)

private theorem assembled : denote compactCode = denote totalCode :=
  checked_chunks {count} chunkTotal (by decide +kernel) chunks_checked

private theorem cross_checked :
    truncateZeros (multiply denominatorCode totalCode) =
      truncateZeros (multiply numeratorCode (factors commonPeriods)) := by
  decide +kernel

theorem rational_faceSum (pairs : PairsChecked) : denominator * faceSum = numerator := by
  apply rational_of_cleared_polynomial (denote totalCode)
  · rw [← assembled, evaluated_compactCode pairs]
    exact clear_faceSum
  · have equal := congrArg denote cross_checked
    simpa only [denote_truncateZeros, denote_multiply, denote_denominatorCode,
      denote_numeratorCode, denote_factors] using equal

#print axioms rational_faceSum

end A299898""")


def main(archive, index):
    chunks = list(chunk_totals(archive))
    if index == "--lean":
        lean_certificate(chunks)
    elif index is not None:
        print(chunks[int(index)])
    else:
        for row in chunks:
            print(row)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
