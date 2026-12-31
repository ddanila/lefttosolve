#!/usr/bin/env python3
"""Independent rational checks of the A282342 tail's numerical interface."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import sys


N = 177843590339381623423137292296355
Y = 91 * 10**30
PINS = {
    'work.pdf': '2a0d5b3f886658a66f004049b65e55fa6fa5e17ede3ef6156d8bef3908e2e2ae',
    'OMAReductions/R_oeis_a282342_R2.lean':
        'f14057afcad27c4941673f9dec78483e6143aebe7b194b77bc4529467802eb5a',
    'jl/certificates/theorem_certificate.json':
        '4d38f14c3cc3e5bea6a59944bec92a7a993e0c9a16d29260be95084a93f81492',
    'jl/certify_theorem.py':
        'f2a02da0420d30d259f4f82396a1ffe7ca0ee885cd870f608d9de7be74d7334b',
    'jl/prime_digit_sums_constraint_checker_with_search.py':
        '38e5688e815701d5ebf37f133cc99d47bbaf80facdf63fdbf3d7c5a28335f4c9',
}


def logbounds(t):
    """Use the positive atanh series with a geometric tail."""
    assert t >= 1
    v = Q(t-1, t+1)
    partial = sum(2 * v**k / k for k in range(1, 101, 2))
    return partial, partial + 2 * v**101 / (101 * (1-v*v))


def expbounds(t):
    """Taylor series through degree 320, with all further ratios bounded."""
    assert 0 < t < 321
    s = u = Q(1)
    for k in range(1, 321):
        u *= t/k
        s += u
    return s, s + u*t/321 / (1-t/322)


def independent():
    lo, hi = logbounds(2)
    a, b = logbounds(Q(5, 4))
    a += 3*lo
    b += 3*hi
    assert Q(69, 100) < lo and hi < Q(7, 10)
    assert Q(23, 10) < a < b < Q(12, 5)
    assert N-1 < Q(9, 2)*(Y/b+1) <= Q(9, 2)*(Y/a+1) < N
    assert (2*N//9)*a > Y
    print('Ceiling from the working bound:', N)

    # Type I with a factor 2 for summation by parts on the log-weighted sum.
    # Uniform bound in the Lambda sum, then in the unweighted prime sum.
    assert 10**2 * Q(12, 5) <= 16**2
    psi = 3*3 + 16 + 1
    L = Q(46, 10)
    assert lo * Q(145, 100) > 1
    assert (Q(37, 10) * lo)**5 * 100**4 > 100**5
    for degree, small in [(Q(1, 2), Q(145, 100)), (1, 0), (Q(4, 5), Q(77, 10))]:
        assert psi + psi/(degree*L) + small/L**2 < 38
    assert 3*38 == 114

    # The corrected C1--C8 envelope at log L = 72.75.
    t = Q(291, 4)
    nu = Q(2859, 10000)
    lower = 4*10**8
    assert expbounds(t)[1] < 394*10**29
    assert (394*10**29+1)*b < Y
    assert 4*10**8 < expbounds(nu*t)[0] < expbounds(nu*t)[1] < 2*10**9
    assert expbounds(t)[0] > 8*10**9+4
    assert 1 + hi + (lower+1)*b/3 < lower
    assert 30**2*10 < (4*lower)**2
    assert expbounds(Q(8))[0] > 1200 and 8 < a*lower/6
    assert expbounds(Q(11))[0] > 120*114*4
    assert expbounds(Q(11, 10))[0] > 3
    assert 11 + (nu+3)*t + 3*Q(11, 10) < 254
    assert 254 + hi < a*lower/12
    assert nu + 3 < a*nu*lower/12
    print('Verified the 114 envelope and the conversion to the published cutoff')


def evidence(folder):
    for name, digest in PINS.items():
        assert sha256((folder/name).read_bytes()).hexdigest() == digest, name
    data = json.loads((folder/'jl/certificates/theorem_certificate.json').read_text())
    rows = data['numeric_certificate']['checks']
    assert data['ok'] and len(rows) == 22 and all(r['ok'] for r in rows)
    c5, = [r for r in rows if r['name'].startswith('C1-C8 permanent envelope')]
    assert int(c5['CDMR']) == 114
    constants = data['proof_relevant_constants']
    assert int(constants['M_rigorous_certified']) == N
    assert Q(constants['Y45_upper']) == Q(constants['Y_star_upper']) == Y
    assert max(Q(v) for k, v in constants.items() if k.startswith('Y')) == Y
    print('Verified the five file hashes and 22 certificate rows')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    independent()
    if len(sys.argv) > 1:
        evidence(Path(sys.argv[1]))
