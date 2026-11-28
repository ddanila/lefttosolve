"""Independent quadrant BFS and exact algebra for the three knight-sum claims.

Requires SymPy. This audit does not constitute a Lean proof of the distance formula.
"""
from collections import deque
from pathlib import Path
import json
import re
import sympy as s

HERE = Path(__file__).resolve().parent
MOVES = [(a, b) for a, b in [(1, 2), (2, 1), (-1, 2), (-2, 1),
                            (1, -2), (2, -1), (-1, -2), (-2, -1)]]


def bfs(limit):
    # No artificial upper boundary: stop only once every target has been reached.
    distances = {(0, 0): 0}
    queue = deque([(0, 0)])
    remaining = (limit + 1)**2 - 1
    while remaining:
        x, y = queue.popleft()
        for dx, dy in MOVES:
            p = x + dx, y + dy
            if min(p) < 0 or p in distances:
                continue
            distances[p] = distances[x, y] + 1
            queue.append(p)
            if max(p) <= limit:
                remaining -= 1
    return distances


def region_table(limit):
    # Chang's R/L and M summations, read as coordinates (h,k)=(n-k,k).
    t = {(h, k): 0 for h in range(limit + 1) for k in range(limit + 1)}
    for j in range(limit // 2 + 1):
        for i in range(limit // 4 + 1):
            for r in range(4):
                k = 2*j + 4*i + r
                if k <= limit:
                    t[j, k] += 2*i + j + r
                    t[k, j] += 2*i + j + r
    for i in range(limit + 1):
        for r in range(3):
            for q in range(i + r + 1):
                h, k = 3+i+q, 3+2*i+r-q
                if max(h, k) <= limit:
                    t[h, k] += i + 2 + r
    # These coordinates come from X(z,v), not its inconsistent prose labels.
    for p, value in [((1, 0), 2), ((0, 1), 2), ((1, 1), 4),
                     ((2, 2), 4), ((2, 3), 3), ((3, 2), 3)]:
        if max(p) <= limit:
            t[p] += value
    return t


def terms(seq):
    lines = (HERE / 'sources' / f'{seq}-oeis.txt').read_text().splitlines()
    return [int(v) for line in lines if line[:2] in ('%S', '%T', '%U')
            for v in re.findall(r'\d+', line[3:])]


def coefficients(expr, x):
    p = s.Poly(s.expand(expr), x)
    return [int(p.nth(i)) for i in range(p.degree() + 1)]


def check_gf(values, numerator, denominator, x):
    p, q = coefficients(numerator, x), coefficients(denominator, x)
    for n in range(len(values)):
        assert sum(c * values[n-i] for i, c in enumerate(q) if i <= n) == (
            p[n] if n < len(p) else 0), n


def main():
    limit = 200
    distances = bfs(limit)
    regions = region_table(limit)
    assert all(distances[p] == v for p, v in regions.items())
    assert distances[1, 1] == 4
    diagonal = [sum(distances[i, n-i] for i in range(n+1)) for n in range(limit+1)]
    assert all(v % 2 == 0 for v in diagonal)
    half = [v // 2 for v in diagonal]
    shell = [sum(distances[n, i] for i in range(n+1)) +
             sum(distances[i, n] for i in range(n)) for n in range(limit+1)]
    square, total = [], 0
    for v in shell:
        total += v
        square.append(total)
    for seq, values in [('a047876', diagonal), ('a047877', half),
                        ('a047881', square), ('a047879', shell)]:
        observed = terms(seq)
        assert values[:len(observed)] == observed

    x, y, z, v = s.symbols('x y z v')
    source = (HERE / 'sources/a049604-oeis.txt').read_text().splitlines()
    published = next(line.split('F(z,v) = ')[1].rstrip('.') for line in source
                     if line.startswith('%F O.g.f.'))
    f = s.sympify(published.replace('^', '**'), locals={'z': z, 'v': v})
    q = x**10-2*x**7-x**6+x**4+2*x**3-1
    p = 2*x*(x**13+x**11-x**9-2*x**8-4*x**7-x**6+x**5+2*x**4-4*x**2-4*x-3)
    assert s.cancel(f.subs({z: x, v: 1})-p/q) == 0
    check_gf(diagonal, p, q, x)
    check_gf(half, p/2, q, x)

    # Reweight the published region parametrizations by max(h,k).
    r = sum(x**j*(2*x**4/((1-x**4)**2*(1-x**2)) +
                  x**2/((1-x**4)*(1-x**2)**2) +
                  j/((1-x**4)*(1-x**2))) for j in range(4))
    g = (1+x*y)/((1-x*y)*(1-x*y*y))
    h = (y*s.diff(g, y)+2*g).subs(y, x)
    boundary = s.factor(2*r+(x+x*x+x**3)*h+6*x+2*x*x)
    bp = 2*x*(x**10+3*x**9-x**8-4*x**7-5*x**6-4*x**5-2*x**3-4*x**2-5*x-5)
    bq = (x-1)**3*(x+1)**2*(x*x+1)*(x*x+x+1)
    assert s.cancel(boundary-bp/bq) == 0
    check_gf(shell, bp, bq, x)
    d = 1-x-x*x+2*x**5-x**8-x**9+x**10
    residue = s.cancel(boundary/(1-x)*d)
    assert s.denom(residue) == 1
    assert s.degree(residue, x) == 11
    check_gf(square, residue, d, x)
    report = dict(maximum_index=limit, bfs_target_square=[0, limit],
                  bfs_target_cells=(limit+1)**2, bfs_artificial_upper_boundary=False,
                  region_matches_bfs=True, archived_terms_match=True,
                  diagonal_gf_exact_match=True, half_gf_exact_match=True,
                  shell_gf_matches_published_empirical_formula=True,
                  square_recurrence_residual=str(residue),
                  square_recurrence_valid_for='n > 11 (algebra from region formulas)',
                  sequences=dict(a047876=diagonal, a047877=half, a047881=square),
                  sympy_version=s.__version__, lean_proof=False)
    (HERE / 'reviews/check.json').write_text(json.dumps(report, indent=2)+'\n')
    print('PASS: 40,401 quadrant BFS distances; exact GF algebra; all claims through n=200')


if __name__ == '__main__':
    main()
