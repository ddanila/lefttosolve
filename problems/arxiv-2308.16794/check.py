#!/usr/bin/env python3
"""Replay Appendix A of Fang, arXiv 2612.20528v1, from the published TeX.

Only integers and fractions enter comparisons. Decimal values in the final
message are display approximations. The program does not run TeX or extract
any files from archives.
"""

import argparse
import hashlib
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import re
import tarfile

SOURCE_SHA = "51667d6acbc274b8d1a5aad42c00d5faff9b5eaf82fdbe4960103b257d55cdf5"
B = Q(1, 25)
SIGMA = Q(17, 100)
D_BOUNDS = [(Q(0), Q(6, 100)), (Q(6, 100), Q(9, 100)), (Q(9, 100), Q(14, 100))]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def get_tex(path):
    if path.suffix == ".tex":
        tex = path.read_bytes()
    else:
        with tarfile.open(path, "r:*") as archive:
            member = archive.getmember("fang1212a.tex")
            require(member.isfile() and member.size < 100_000, "unexpected file")
            tex = archive.extractfile(member).read()
    require(hashlib.sha256(tex).hexdigest() == SOURCE_SHA, "wrong TeX digest")
    return tex.decode("utf-8")


def rows(tex):
    body = tex.split(r"\label{tab:rational}", 1)[1].split(r"\end{tabular}", 1)[0]
    panels = [[], []]
    for line in body.splitlines():
        if not re.match(r"^\d+ *&", line.strip()):
            continue
        vals = [int(x) for x in re.findall(r"\d+", line)]
        require(len(vals) in (6, 12), "bad column count")
        panels[0].append(vals[:6])
        if len(vals) == 12:
            panels[1].append(vals[6:])
    require(tuple(map(len, panels)) == (12, 11), "bad panel lengths")
    result = panels[0] + panels[1]
    edge = 100
    for lo, hi, *_, bound in result:
        require(lo == edge and lo < hi and 0 < bound < 1300, "coverage or bound")
        edge = hi
    require(edge == 503, "missing last interval")
    return result


def log_unit(a):
    """Enclose log(a) by 12 positive terms and a geometric tail, even at 2."""
    require(1 <= a <= 2, "outside log interval")
    w = (a - 1) / (a + 1)
    lo = 2 * sum(w ** (2*j + 1) / (2*j + 1) for j in range(12))
    return lo, lo + 2 * w**25 / (25 * (1 - w*w))


LOG2 = log_unit(Q(2))


def log_bounds(a):
    require(a > 0, "log of nonpositive value")
    n = 0
    while a < 1:
        a *= 2
        n -= 1
    while a >= 2:
        a /= 2
        n += 1
    lo, hi = log_unit(a)
    return lo + min(n*t for t in LOG2), hi + max(n*t for t in LOG2)


def case(l, u, zeta, dm, dp):
    """Upper bound in (23), lower margin for (22), and first-row controls."""
    require(0 < zeta < 1 and dm < dp, "bad parameter")
    scaled = 10**12 * (2*SIGMA)**2 * (1 - u + B*u*u*(1 - B*u/4))
    m = isqrt(scaled.numerator // scaled.denominator)
    require(m*m <= scaled < (m+1)**2, "bad square root floor")
    ell = Q(m, 10**6)
    w0 = (1 - B*u)**2
    rho = (w0 - ell) / (w0 + ell)
    x, xs = (1 - 2*l + h*B*l*l for h in (4, 2))
    sig = rho**2 + 2*B*(x + xs)/(1 - 2*B*u + ell)**2
    r = 1 + rho*x
    v = max(1 - 2*u, Q(0))**2
    w = max(Q(0), min(4*l*(1-l), 4*u*(1-u)) - dp)
    a0 = 2/(sig*r) * sum((w/r**2)**n / ((2*n+1)*(2*n+3)) for n in range(12))
    y = 1 - zeta*zeta
    alo, ahi = (t / (2*zeta) for t in log_bounds((1+zeta)/(1-zeta)))
    require(1 <= alo <= ahi <= a0, f"failed (22) at {l}, {dm}")

    # Take the upper endpoint for I+ and the lower endpoint for I-.
    ap, am = min(y, v + dp), max(y, v)
    ip, im = Q(0), Q(0)
    if ap > v:
        sub = v * log_bounds(y/v)[0] if v else Q(0)
        ip = (ap - v + ap*log_bounds(y/ap)[1] - sub) / 2
    z = v + dm
    if z > am:
        im = (z*log_bounds(z/y)[0] - z - am*log_bounds(am/y)[1] + am) / 3
    scale = B*u*u*(1-2*l+B*u*u)
    require(scale > 0 and l > 0, "bad multiplier")
    rhs = max(Q(0), (ahi*scale + (ip-im)/4) / l)
    return rhs, a0 - ahi, (ell, ahi, a0)


def verify(table):
    results = []
    for low, high, *zetas, bound in table:
        for i, (dm, dp) in enumerate(D_BOUNDS):
            upper, margin, controls = case(Q(low, 1000), Q(high, 1000),
                                          Q(zetas[i], 10**6), dm, dp)
            require(upper * 100_000 <= bound < 1300, f"failed (23) at {low}, {i}")
            if not results:
                ell, ahi, a0 = controls
                require(ell == Q(309970, 10**6) and ahi < Q(1391593, 10**6)
                        and a0 > Q(1391594, 10**6) and upper < Q(12889, 10**6),
                        "first-row calibration")
            results.append((upper, margin, low, high, i))
    require(len(results) == 69, "wrong number of cases")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="arXiv source archive or fang1212a.tex")
    args = parser.parse_args()
    table = rows(get_tex(args.source))
    results = verify(table)
    print(f"{len(table)} intervals, {len(results)} cases, all bounds verified")
    print(f"Smallest (22) margin at least {float(min(x[1] for x in results)):.9g} (approx.)")
    value, _, lo, hi, i = max(results)
    print(f"Largest (23) upper bound {float(value):.11f} (approx.) "
          f"at {lo}..{hi} thousandths, band {i+1}")


if __name__ == "__main__":
    main()
