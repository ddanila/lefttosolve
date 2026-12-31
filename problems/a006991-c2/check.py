#!/usr/bin/env python3
"""Check A006991's two formulations against pinned sources and two exact counts."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import html
import json
import re
import sys


DIGESTS = {
    'tc/TunnellPort/Counts.lean': 'a34af200d1bf6672dc5030822955085bdf2ec28441911dc263b67e0a7aaccfcd',
    'tc/TunnellPort/Reduction.lean': 'a3cc25941e29de930970eb80ee8ea96e5ccb0c6aef99b89da376ed542f2c0374',
    'tc/TunnellPort/Unconditional.lean': '7b31dad0210c8f1641119b1ae07096bd3bf025998e47ea141ccff87969061c7e',
    'tc/verification/axioms.log': '032eb2a578bfc8e4a9c4671415d20361e6f3dcc04dc32b1d9f2d49dfc79e7107',
    'tc/verification/conleche.log': '68bd4f73fca9758eeafbd73749a6e5fee8cd2ec3e40f4cb28fb76e61cc791ef3',
    'tc/verification/nanoda.log': '53c0dc222a03cf2e567c7854a10f648582503c0f69ce44b3a19f2324d4d9b5e0',
    'tc/verification/shared-comparison.txt': '4ad215e897dd25908bd130702e0902ea09916cc2d4407427d8e6122ccda72daf',
    'tc/verification/merge.py': 'e2238abad41f8c10cb5eb405fec68adbb376c465a8153c45eccc5efb0442c329',
    'tc/verification/shared-differences.ndjson': 'cd1d2969bf248db404f561199a49d5a06de12594c29d5b33a66e525ed11e43e5',
    'mit': 'f9ce4aae2dbb9b7570d1e5ed391908942c955cd105300e1be448dc69cd6fa698',
    'live.lean': '5a6cf555f77c19ebc5541cb9dfdcdc866d907e99d4f6dc3e3745cf1353949600',
}
BSD = '25d68c071b4859f800ddbe07a3d51f37830104d2'


def norm(s):
    return ' '.join(s.split())


def verify(p, bridge):
    def read(name):
        return (p/name).read_text(encoding='utf-8')

    for name, digest in DIGESTS.items():
        assert sha256((p/name).read_bytes()).hexdigest() == digest, name
    count = read('tc/TunnellPort/Counts.lean')
    criterion = read('tc/TunnellPort/Unconditional.lean')
    reduction = read('tc/TunnellPort/Reduction.lean')
    axioms = read('tc/verification/axioms.log')
    kernel = read('tc/verification/nanoda.log')
    assert 'import OMAStatements.S_oeis_a006991_c2' in bridge
    assert 'Four ↔ (type_of% @OMA.S_oeis_a006991_c2.main)' in bridge
    definitions = count[count.index('def congruentNumber'):count.index('theorem congruentNumber_iff_area')]
    assert definitions.strip() in bridge
    for name in ('congruentNumber', 'A', 'B', 'C', 'D'):
        assert f'def CongruentNumber.{name} ' in kernel
    for name, parity, x, y in (('odd', 'Odd', 'A', 'B'), ('even', 'Even', 'C', 'D')):
        balance = f'2 * ({x} n).ncard = ({y} n).ncard'
        for suffix, conclusion in [('', 'congruentNumber n → ' + balance),
                                   ('_converse', balance + ' → congruentNumber n')]:
            t = 'Tunnell_' + name + suffix
            prop = f'∀ n : ℕ, Squarefree n → {parity} n → ' + conclusion
            assert '(' + prop + ')' in bridge
            assert t + ' : ' + prop.replace('∀ n : ℕ,', '∀ (n : ℕ),') in axioms
            assert f'theorem CongruentNumber.{t} ' in kernel
            expected = (f'theorem {t} (n : ℕ) (hsqf : Squarefree n) (h{name} : {parity} n) : '
                        f'{conclusion} := Conditional.{t} weakBSDOverQ n hsqf h{name}')
            assert expected in norm(criterion)

    # The single shared name difference replaces the port's temporary BSD
    # assumption by the proof from the solution. Only inspect the published
    # merge script as text. It is not executed here.
    assert "RESULT {'identical': 112728, 'different': 1}" in read('tc/verification/shared-comparison.txt')
    diff = json.loads(read('tc/verification/shared-differences.ndjson'))
    bsd = 'WeierstrassCurve.Affine.Rat.weakBSD'
    assert diff['name'] == bsd and diff['kind'] == 'thm'
    assert diff['action'] == 'drop' and diff['ours_kind'] == 'axiom'
    merge = norm(read('tc/verification/merge.py'))
    assert 'if name in solution: if name in shared: drop.add(i)' in merge
    assert 'rows = lines(path, tee=out)' in merge
    assert 'theorem ' + bsd in kernel
    assert set(re.findall(r'^axiom ([\w.]+?)(?:\.\{| )', kernel, re.M)) == {
        'propext', 'Quot.sound', 'Classical.choice'}
    assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in axioms
    assert 'Checked 522413 declarations with no errors' in kernel
    assert 'accepted 499622 declarations (--verified)' in read('tc/verification/conleche.log')
    assert 'theorem weakBSDOverQ : WeakBSDOverQ := @' + bsd in criterion
    assert BSD in read('mit')
    page = norm(html.unescape(re.sub('<[^>]+>', ' ', read('mit'))))
    assert 'every check passed for all six challenges (48 of 48 checks exit 0)' in page
    statement = reduction.split('def WeakBSDOverQ', 1)[1].split('\n\n', 1)[0]
    assert 'weakBSDStmt ' + norm(statement) in page


def counts(a, b, c, upper):
    # Enumerate signed triples and bin by the represented value.
    result = Counter()
    r = isqrt(upper // a)
    for x in range(-r, r+1):
        left = upper - a*x*x
        t = isqrt(left // b)
        for y in range(-t, t+1):
            subtotal = a*x*x + b*y*y
            u = isqrt((upper-subtotal) // c)
            for z in range(-u, u+1):
                result[subtotal+c*z*z] += 1
    return result


def finite(a, c, m):
    # Different method. Fix nonnegative x,z. Solve for y with an integer square root.
    total = 0
    for x in range(isqrt(m // a)+1):
        for z in range(isqrt((m-a*x*x) // c)+1):
            r = m-a*x*x-c*z*z
            y = isqrt(r)
            if y*y == r:
                assert max(x, y, z) <= m
                total += 2**sum(t != 0 for t in (x, y, z))
    return total


def arithmetic(bound=2048):
    ntests = 0
    for a, b, c in [(2, 1, 32), (2, 1, 8), (8, 2, 64), (8, 2, 16)]:
        values = counts(a, b, c, bound)
        for m in range(bound // b+1):
            assert finite(a//b, c//b, m) == values[b*m], (a, b, c, m)
            ntests += 1
    print(ntests, 'agreements including zero and nonsquarefree inputs')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv) > 1:
        verify(Path(sys.argv[1]), Path(__file__).with_name('Comparison.lean').read_text())
        print('Checked input digests, four signatures, five definitions and published verification logs')
    arithmetic()
