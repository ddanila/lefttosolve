#!/usr/bin/env python3
"""Verify the correspondence between the residue theorem and its published records."""
from hashlib import sha256
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import csv
import json
import sys


def arithmetic():
    # The second term of each pair differs only in the z coefficient.
    tested = 0
    for m, a, bad in [(8, 2, {5, 7}), (4, 4, {3})]:
        for c in (8, 32):
            for x, y, z in product(range(m), repeat=3):
                assert (a*x*x + y*y + c*z*z) % m not in bad
                tested += 1
    for n, a, b, c in [(5, Q(3, 2), Q(20, 3), Q(41, 6)),
                       (6, 3, 4, 5), (7, Q(24, 5), Q(35, 12), Q(337, 60))]:
        assert min(a, b, c) > 0 and a*a + b*b == c*c and a*b == 2*n
    print(tested, 'residue checks and three exact triangles')


def check(folder, release=None):
    f = folder/'verification/a1'
    r = f/'records'

    def digest(p):
        return sha256(p.read_bytes()).hexdigest()

    def read(name):
        return json.loads((r/name).read_bytes())

    assert digest(f/'Target.lean') == '36045f057639bd3e99f7e53a029fa1d6af9b16ce670b05cfb419a211867828cf'
    assert digest(r/'result.json') == '71cddb09b7f28dbb3e83020072909b9ce606a7fb947e86d5d1b408297378a557'
    assert digest(r/'replay.json') == 'f1d851168e915b458ed3e7ac50ba68b8e5b00b760cb2ae48893680b97d96a148'
    assert digest(r/'proof-manifest.json') == 'c9140a687a5446fdb792257306f8aac176bf27d4d59b0f43a0e90f60e4e9febf'
    replay, audit = read('replay.json'), read('result.json')
    assert replay['upstream'] == audit['upstream'] == '25d68c071b4859f800ddbe07a3d51f37830104d2'
    assert replay['sourceCommit'] == '46a284a75374cdfada7b9e8b0bf827ac27f28db6'
    assert replay['target']['source'] == digest(f/'Target.lean')
    assert replay['target']['checker'] == digest(f/'CheckTarget.lean')
    assert audit['source']['ResidueA1.lean'] == digest(f.parent/'upstream/ResidueA1.lean')
    name = 'EffectiveBSD.congruent_of_mod8'
    lower = 'OAI.NumberTheory.BSD.rankLowerBound'
    claims = {name, name+'_of_lower', lower}
    assert set(audit['axioms']) == claims
    assert all(set(a) == {'propext', 'Classical.choice', 'Quot.sound'}
               for a in audit['axioms'].values())
    with (r/'proof-edges.tsv').open() as stream:
        rows = list(csv.reader(stream, delimiter='\t'))[1:]
    assert len(rows) == 19 and {b for a, b in rows if a == name} == claims-{name}
    assert replay['declarations'] == audit['declarations'] == 451394
    assert replay['expectedAdditions'] == 438803
    assert replay['runs']['lean4lean-fresh']['exit'] == 0
    assert replay['runs']['stock-two']['exit'] == 0
    assert (r/'check-target.txt').read_text().splitlines() == [
        'Compared 1932 declarations from Init.',
        'Kernel check succeeded for A1TypeCheck',
        'Kernel check succeeded for A1BodyCheck']
    assert 'checked 438803 declarations' in (r/'lean4lean.txt').read_text()
    assert 'Checked 460736 declarations with no errors' in (r/'nanoda.txt').read_text()
    assert 'accepted 438803 declarations (--verified)' in (r/'con-leche-olean.txt').read_text()
    main, extra = read('proof-manifest.json'), read('extra-manifest.json')
    assert (main['size'], main['sha256']) == (replay['archive']['size'], replay['archive']['sha256'])
    assert main['objects']['A1Proof.olean'] == replay['index']
    assert extra['imports'] == ['A1Proof'] and extra['recursors'] == 9342
    assert extra['recursors'] + replay['declarations'] == 460736
    print('Checked target, source mapping, dependency list, axiom lists and transcript counts')
    if release:
        data = json.loads(release.read_bytes())
        assert data['tag_name'] == 'v0.5.1'
        files = {a['name']: (a['size'], a['digest']) for a in data['assets']}
        for key, size, h in [('A1Proof-lean4.34.1-windows-x86_64.tar.zst', main['size'], main['sha256']),
                             (extra['archive'], extra['bytes'], extra['sha256'])]:
            assert files[key] == (size, 'sha256:'+h)
        print('Both archive digests match GitHub release metadata')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    arithmetic()
    if len(sys.argv) > 1:
        check(*map(Path, sys.argv[1:]))
