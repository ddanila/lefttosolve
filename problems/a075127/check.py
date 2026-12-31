#!/usr/bin/env python3
"""Independent exact checks of the A075127 specialization. Run without -O."""
import sys
from fractions import Fraction as Q
from hashlib import sha1
from math import isqrt
from pathlib import Path


def source(folder):
    pins = {
        'A075127.md': 'd0c79060e28183ca845e8641905327d1f844bc84',
        'main.tex': '45b9668f2eb9f6341586a3dc16d1b65d7ddaf8f5',
        'src/statements/oeis-a075127.lean': '2acbe9b9aaed5c67bcb3f49242ecad573e497946',
        'src/reductions/oeis-a075127.R1.lean': '4212a812cfc8a61ea8e66401e5bc795723eb0a00',
        'src/reductions/oeis-a075127.R1.H2.R1.lean': '912dc80b1f30428eefc199024dac222a6192a195',
        'src/proofs/oeis-a075127.R1.H1.lean': 'cd89a02226a0377b73afaf6075ae17f835a3e099',
        'src/proofs/oeis-a075127.R1.H2.R1.H1.lean': '197d425ca026a5f644bb27e13eff17a55dbd5ba6',
        'src/proofs/oeis-a075127.R1.H2.R1.H2.lean': '77f3dc6d2b66c8631af1170f629625b65ff9ccc3',
    }
    for path, want in pins.items():
        b = (folder/path).read_bytes()
        assert sha1(f'blob {len(b)}\0'.encode() + b).hexdigest() == want, path
    print(len(pins), 'source blobs match')


def liu(archive):
    # Compare the specializations against the author's advertised final release.
    from hashlib import sha256
    from zipfile import ZipFile
    assert sha256(archive.read_bytes()).hexdigest() == (
        '836f00a43b60f8c8605b0a1f36a469822f978c06d963ea4bc5bbc6978b542b8a')
    local = Path(__file__).with_name('Liu.lean').read_text()
    with ZipFile(archive) as z:
        assert z.testzip() is None
        def read(name):
            return z.read('CyclotomicFormsLean/'+name+'.lean').decode()
        text = read('VerifyStatement')
        assert text[text.index('def form '):text.index('def eisenstein ')].strip() in local
        families = text.split('admissible p x y z ε n ↔\n')[1].split(' :=\n')[0]
        assert families in local
        assert '(Aligned.classification.1 p x y z ε n hp ho he hn)' in text
        assert 'theorem classification : ClassificationTheorem := by' in read(
            'CyclotomicForms/Aligned')
        assert 'IsSolution p x y z ε n ↔ Classified p x y z ε n' in read(
            'CyclotomicForms/Section12/Main')
        print(len(z.namelist()), 'release entries checked and theorem statements compared')


def log_bounds(x, terms=160):
    """Truncate the atanh series below, bound the tail by a geometric series."""
    t = Q(x-1, x+1)
    assert 0 < t < 1
    s = sum(2 * t**j / j for j in range(1, 2*terms, 2))
    return s, s + 2 * t**(2*terms+1) / ((2*terms+1)*(1-t**2))


def estimates():
    g, g4 = Q(10009, 100000), Q(10729, 100000)
    assert Q(1162675, 10**7) > g and g4 > g > Q(1, 12)
    # Verify the polynomial identity in the archimedean estimate on X.
    # Both sides have degree at most six, so seven values suffice.
    for u in range(7):
        d = 1 - 3*u*u + 2*u**3
        assert 5*d**2 - 4*(1-3*u*u) == (
            5*(d-Q(2, 3))**2 + Q(4, 9)*((30*u+6)*(u-Q(2, 5))**2 + Q(1, 25)))
    lo2, hi2 = log_bounds(2)
    _, hi3 = log_bounds(3)
    _, hi5 = log_bounds(5)
    assert (4*hi2 + hi5)/12 < Q(3652, 10000) < Q(368, 1000)
    # Check arithmetic after applying the first-order coefficient lemma at two.
    v = Q(1, 4)
    dr = min(1-v-2, v-1, 0) - v
    assert dr == -Q(3, 2)
    gain = min(0, Q(1, 3) + dr/2)
    loss = g4 - gain
    assert loss == g4 + Q(5, 12) < Q(13, 24)
    assert 3*g4 - Q(1, 6) < Q(1, 6) < Q(13, 24)
    rhs = Q(368, 1000) + (Q(1, 4)+Q(5, 36))*hi3 - Q(31891, 100000) + Q(13, 24)*hi2
    assert (rhs + g/242) / (g-Q(1, 12)) < 75*lo2
    assert (rhs + g*Q(8, 235)) / (g-Q(1, 12)) < 75*lo2
    print('local arithmetic and both logarithmic cutoffs verified')


def bracket(n, q):
    """Integer Newton iteration from above. Test both endpoints on return."""
    z = 1 << ((n.bit_length()+q-1)//q)
    while True:
        t = ((q-1)*z + n//z**(q-1))//q
        if t >= z:
            assert z**q < n < (z+1)**q, (n, q, z)
            return
        z = t


def exhaustive():
    # The manuscript's (S) alone. Composite exponents stay in the scan.
    total = checks = 0
    for p in range(5, 75):
        m = 3
        while (x := m**p) < 2**75:
            total += 1
            n = (x-1)//2
            assert x == 2*n + 1 and 1 < n < 2**74
            for q in range(3, 75):
                bracket(n, q)
                checks += 1
            m += 2
    assert total == 20942 and checks == total*72
    print(total, 'base/exponent pairs,', checks, 'strict power brackets')


def branches():
    primes = [p for p in range(3, 75) if all(p % k for k in range(2, isqrt(p)+1))]
    total, small = 0, [0, 0]
    for p in primes:
        if not 5 <= p < 48:
            continue
        for q in primes:
            for a in range(26):
                for i, c in enumerate((a**q, p**(q-1)*a**q)):
                    total += 1
                    m = 2*c+1
                    if a and m < 32768 and m**p < 2**75:
                        bracket((m**p-1)//2, q)
                        small[i] += 1
    assert total == 13520
    print(total, 'Lean tuples, surviving plain/twisted', small)


def sequence():
    terms = [9, 243, 289, 9801, 332929, 11309769, 384199201, 13051463049,
             443365544449, 15061377048201, 511643454094369, 17380816062160329,
             590436102659356801, 20057446674355970889, 681362750825443653409]
    limit = terms[6]
    powers = {1}
    for b in range(2, isqrt(limit)+1):
        m = b*b
        while m <= limit:
            powers.add(m)
            m *= b
    assert sorted(n for n in powers if n%2 and n//2 in powers) == terms[:7]
    x, y = 1, 0
    a = [243]
    for _ in range(100):
        x, y = 3*x+4*y, 2*x+3*y
        assert x*x == 2*y*y+1
        a.append(x*x)
    a = [0] + sorted(a)
    assert a[1:16] == terms
    prod = [sum(c*a[n-j] for j, c in enumerate([-1, 35, -35, 1]) if j <= n)
            for n in range(len(a))]
    assert prod[:6] == [0, -9, 72, 7901, -8182, 234] and not any(prod[6:])
    print('all powers through', limit, 'and 101 positive-index coefficients verified')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    if len(sys.argv) > 1:
        source(Path(sys.argv[1]))
    if len(sys.argv) > 2:
        liu(Path(sys.argv[2]))
    estimates()
    branches()
    exhaustive()
    sequence()
