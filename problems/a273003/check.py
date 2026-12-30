#!/usr/bin/env python3
"""Check Zubkov's archive, the live statement and the numerical bounds in §§2,4.

This supplements the Lean rebuild. It does not replace the two digit sieves.
"""
from fractions import Fraction
from hashlib import sha1, sha256
from pathlib import Path
import io
import json
import sys
import zipfile


ARCHIVE = 'bb900a8788583efe0074f07be375a3f6020471574df110c03c1c406aa6f7e0d3'
PAPER = 'a4719c52a4e270f5879e7cd0f37bf5fcb7fdc151f5c49591438547ce1cc3b0d3'
LIVE = '0c2852a11b27426c0d060840bbc729c09ac30d4ee08954ebb648490b51319eab'
REVISION = '55a71fb90c68cf8a0e9abdbaa7ddbad353323b96'
DIGITS = """def IsDescendingDigits (n : ℕ) : Prop :=
  List.Pairwise (fun a b : ℕ => b ≤ a) (Nat.digits 10 n).reverse"""
GOAL = 'theorem main : IsGreatest {x : ℕ | ∃ n : ℕ, Nat.fib n = x ∧ IsDescendingDigits x} 987 :='
AXIOMS = '[propext, Classical.choice, Quot.sound]'
NAMES = ['Matveev.matveev_real', 'Fib987.blockGrowth', 'OMA.prefixVerified',
         'OMA.suffixVerified', 'OMA.S_oeis_a273003.main']


def blob(contents):
    return sha1(f'blob {len(contents)}\0'.encode() + contents).hexdigest()


def axioms(log, names):
    got = [x for x in log.splitlines() if 'depends on axioms' in x]
    assert got == [f"'{name}' depends on axioms: {AXIOMS}" for name in names]


def check(metadata, paper, archive, statement, tree, implication):
    meta = json.loads(metadata.read_bytes())
    assert meta['id'] == 25798733 and meta['doi'] == '10.5281/zenodo.25798733'
    assert meta['metadata']['publication_date'] == '2026-12-30'
    assert meta['metadata']['version'] == '0.1.0'
    assert [c['name'] for c in meta['metadata']['creators']] == ['Zubkov, Oleg Alekseevich']
    pdf = paper.read_bytes()
    zipdata = archive.read_bytes()
    assert sha256(pdf).hexdigest() == PAPER
    assert sha256(zipdata).hexdigest() == ARCHIVE
    with zipfile.ZipFile(io.BytesIO(zipdata)) as z:
        files = {f.removeprefix('fibonacci-987/'): z.read(f) for f in z.namelist()}
        assert len(files) == len(z.namelist()) == 36
    manifest = files['SHA256SUMS'].decode().splitlines()
    expected = {name: h for h, name in (line.split('  ', 1) for line in manifest)}
    assert len(manifest) == len(expected) == 35
    assert expected == {k: sha256(v).hexdigest() for k, v in files.items() if k != 'SHA256SUMS'}
    assert files['paper/Fibonacci987.pdf'] == pdf
    assert files['lean-toolchain'].decode().strip() == 'leanprover/lean4:v4.36.0'
    packages = {p['name']: p['rev'] for p in json.loads(files['lake-manifest.json'])['packages']}
    assert len(packages) == 10
    assert packages['Matveev'] == '4ecdc9f1dc6bac40a7f61ca41f620b176704e550'
    assert packages['mathlib'] == 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
    git = json.loads(tree.read_bytes())
    assert not git['truncated'] and git['sha'] == REVISION
    blobs = {i['path']: i['sha'] for i in git['tree'] if i['type'] == 'blob'}
    assert set(blobs) == set(files)
    differences = {k for k in files if blobs[k] != blob(files[k])}
    assert differences == {'README.md', 'CITATION.cff', 'SHA256SUMS'}
    assert sum(k.endswith('.lean') for k in files) == 20
    assert sha256(statement.read_bytes()).hexdigest() == LIVE
    assert DIGITS in files['Fibonacci987/Reduction.lean'].decode()
    assert GOAL in files['Fibonacci987.lean'].decode()
    for path in (statement, implication):
        text = path.read_text(encoding='utf-8')
        assert text.count(DIGITS) == text.count(GOAL) == 1
    axioms(files['verification.txt'].decode(), NAMES)


def arithmetic():
    # Bound 3^(9/2) by 3^5. Use the paper's 1 + ln 2 < 7/4 and ln 10 > 2.
    assert 4 * Fraction(7, 5) * 30**6 * 3**5 < 10**12
    coefficient = 10**12 * Fraction(7, 4) * Fraction(3, 2) * 5 * 12
    assert 2 * 10**14 - coefficient == 42500000000000 > 5  # ln 100 < 5

    def growth(exponent):
        return 10**14 * (1 + 3 * exponent)

    # Above 10^170 the successive ratios decrease and are bounded by 11/10.
    assert 5 * (growth(171)**10 + 1) <= 10**170
    assert 10 * growth(172) <= 11 * growth(171)
    assert 11**10 < 10**11
    rounds = [(170, 2, 182, 10**105), (105, 3, 117, 10**71),
              (71, 4, 83, 10**37), (37, 5, 49, 500)]
    for e, k, w, limit in rounds:
        assert 5 * (w + (w + 1) * growth(e)**(10 - 2*k) + 1) <= limit

    a, b = 0, 1
    good = []
    for n in range(500):
        word = str(a)
        if all(x >= y for x, y in zip(word, word[1:])):
            good.append((n, a))
        a, b = b, a + b
    assert good == [(0, 0), (1, 1), (2, 1), (3, 2), (4, 3), (5, 5), (6, 8),
                    (8, 21), (10, 55), (15, 610), (16, 987)]
    return good


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without -O so all checks are active')
    if len(sys.argv) != 6:
        sys.exit('usage: check.py metadata.json paper.pdf source.zip live.lean tree.json')
    check(*map(Path, sys.argv[1:]), Path(__file__).with_name('Implication.lean'))
    print('Archive, 35 hashes, 20 Lean files, statement and verification transcript match')
    print('Growth bounds and four transitions checked. Passing pairs below index 500', arithmetic())
