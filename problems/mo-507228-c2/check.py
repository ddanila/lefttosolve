"""Verify the December 29 Sun release, its target and its numerical thresholds.

Pass the root of a clean checkout at the commit in README. Does not run any
external code. The optional second path is the directory of regenerated
Sieve15Rxxx and Sieve16Rxxx Lean source files.
"""

import csv
import hashlib
import math
import re
import sys
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(root):
    listing = root / 'SHA256SUMS'
    assert digest(listing) == 'c94c05caa931b77b16c6f4571e3cb265cc8c6aa19a2f617462a51c7612dab5f0'
    seen = set()
    for line in listing.read_text().splitlines():
        want, name = line.split('  ', 1)
        path = (root / name).resolve()
        assert path.is_relative_to(root) and path not in seen and digest(path) == want, name
        seen.add(path)
    assert len(seen) == 5624
    print(f'{len(seen)} file hashes match the pinned release')


def dependencies(root, generated):
    inventory = root / 'track/SunResolution.tsv'
    assert digest(inventory) == '1cc0ef19fc5e356898e7ee965a168af6dae5f2e61061495a50944a4a48cdd865'
    packets = {}
    for k, n in [(15, 126), (16, 77)]:
        keys = (root / f'track/regen07/k{k}.sha256').read_text().splitlines()
        assert len(keys) == n
        for line in keys:
            sha, filename = line.split()
            assert filename not in packets and re.fullmatch(f'Sieve{k}R[0-9]{{3}}.lean', filename)
            packets[filename] = sha
    mods = {}
    annotations = []
    terms = re.compile(
        r'\b(?:unsafe|opaque|axiom|sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|'
        r'implemented_by|extern|run_tac|elab|macro|run_cmd)\b')
    with inventory.open() as f:
        rows = csv.reader(f, delimiter='\t')
        assert next(rows) == ['SHA256', 'Origin', 'Relative path']
        for sha, origin, rel in rows:
            path = root / rel
            assert path.stem not in mods and path.suffix == '.lean'
            if origin == 'generated':
                assert packets.pop(path.name) == sha
                if generated is None:
                    mods[path.stem] = {'Sieve15Head' if path.stem.startswith('Sieve15') else 'SieveHead'}
                    continue
                path = generated / path.name
            else:
                assert origin == 'included'
            assert digest(path) == sha, path
            code = path.read_text()
            mods[path.stem] = set(re.findall(
                r'^\s*(?:public\s+)?import\s+([\w.]+)', code, re.M))
            for match in terms.finditer(code):
                annotations.append((rel, 1 + code.count('\n', 0, match.start()), match.group()))
    assert len(mods) == 1743 and not packets
    # The two occurrences are inside introductory block comments.
    assert sorted(annotations) == [('lean/SunExact.lean', 10, 'axiom'),
                                   ('midreview/lean/SunFour.lean', 10, 'axiom')]
    todo, visited = ['SunResolution'], set()
    while todo:
        key = todo.pop()
        if key in visited:
            continue
        visited.add(key)
        for name in mods[key]:
            if name in mods:
                todo.append(name)
            else:
                assert name.split('.')[0] in ('Mathlib', 'Init', 'Batteries', 'Lean', 'Std', 'Qq', 'Aesop'), name
    assert visited == set(mods)
    for name in ('SunResolution', 'SunTargetCheck'):
        decls = (['SunResolution.formula', 'SunResolution.original'] if name == 'SunResolution'
                 else ['TargetCheck.S_mo_507228_c2.main'])
        lines = (root / f'lean/{name}.log').read_text().splitlines()
        assert lines == [f"'{d}' depends on axioms: [propext, Classical.choice, Quot.sound]" for d in decls]
    print(f'{len(mods)} modules reachable from SunResolution, 203 generated',
          '(registries only)' if generated is None else '(all source files checked)')


def target(root):
    text = (root / 'lean/SunTargetCheck.lean').read_text()
    prefix = 'import SunResolution\n\n'
    suffix = '\n#print axioms TargetCheck.S_mo_507228_c2.main\n'
    assert text.startswith(prefix) and text.endswith(suffix)
    proof = '  exact SunResolution.original'
    assert text.count(proof) == 1
    text = text[len(prefix):-len(suffix)].replace('TargetCheck.S_mo_507228_c2', 'OMA.S_mo_507228_c2')
    raw = text.replace(proof, '  sorry').encode()
    assert hashlib.sha256(raw).hexdigest() == '07000372b5694889bf1b15d8929203a7ea98e54776d21a2efd606cf420c501e4'
    blob = hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest()
    assert blob == '4c0f9fff38a6b992f553b63acbf27809edb5de07'
    lean = Path(__file__).with_name('Implication.lean').read_text()
    result = (root / 'lean/SunResolution.lean').read_text()
    typ = result.split('theorem original : ')[1].split(' :=\n  answers')[0]
    assert 'theorem main : ' + typ + ' := by' in text
    assert 'def publicClaim : Prop := ' + typ in lean
    assert text[text.index('def sumWithLcm'):text.index('/-- Both')].rstrip() in lean
    question = (root / 'lean/SunQuestion.lean').read_text()
    expected = raw.decode().replace('theorem main : ', 'def Question : Prop := ').replace(' := by\n  sorry', '')
    assert question == expected
    h1 = lean.split('def H1 : Prop :=', 1)[1].split('\n\n')[0]
    assert hashlib.sha256(h1.encode()).hexdigest() == (
        '43a42dbd3886634b189a4fffc8c84ecd9524fb8c1746abc4ee1c25c08397786e')
    print(f'Exact corrected question {blob} and theorem signature verified')


def periods(root):
    """Check the minimum witnesses and that every table stride starts below the H1 band."""
    small = root / 'snapshot/research/sun-lcm/small'
    params = [tuple(map(int, row.split())) for row in (small/'parameters.tsv').read_text().splitlines()[1:]]
    assert [r[0] for r in params] == list(range(10, 23))
    counts = [172, 521, 1402, 2825, 1240, 3781, 17784, 60526, 8525]
    for k, first, a, lam, p, c, max_slope, distinct, period in params:
        fact = math.factorial(k)
        assert k*a == fact and lam == math.lcm(*range(1, k)) and p*c == period
        factors = []
        rest = fact
        for base in range(2, k + 1):
            q = 1
            while rest % base == 0:
                q *= base
                rest //= base
            if q != 1:
                factors.append(q)
        assert rest == 1
        witness = factors + [1]*(k-len(factors))
        assert len(witness) == k and sum(witness) == first and math.lcm(*witness) == fact
        assert first < fact and first <= (1 << k)-2 and (k-1)*max_slope <= fact
        if k < 14:
            continue
        folder = small / ('replay14-15' if k <= 15 else f'replay{k}')
        paths = [folder / f'k{k}.tsv', *sorted(folder.glob(f'k{k}-*.tsv'))]
        raw = [tuple(map(int, line.split())) for path in paths for line in path.read_text().splitlines() if line]
        assert raw.pop(0) == (k, p, c) and len(raw) == counts[k-14]
        slopes = {row[-1] for row in raw}
        assert len(slopes) == distinct and max(slopes) == max_slope and math.lcm(*slopes) == c
        strides = {(p if k < 19 else row[0])*row[-1] for row in raw}
        assert all(t > 0 and period % t == 0 for t in strides)
        assert math.lcm(*strides) == period
    band = sum(math.factorial(11)//math.factorial(i) for i in range(11))
    assert band + 1 == 108505112
    print(f'{sum(counts)} rows at k = 14 to 22, first H1 sum at k = 11 is {band + 1}')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit('Run python3 check.py SOURCE [GENERATED] with assertions enabled')
    base = Path(sys.argv[1]).resolve(strict=True)
    manifest(base)
    target(base)
    dependencies(base, Path(sys.argv[2]) if len(sys.argv) == 3 else None)
    periods(base)
