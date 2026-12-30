#!/usr/bin/env python3
"""Check the two inputs and prepare a conditional Lean replay of A088060."""
from hashlib import sha256
from pathlib import Path
import html
import json
import math
import re
import sys


DIGESTS = {
    'fib/SHA256SUMS.txt': '5a250a25a684feaa63c61b49feb46e356b837242b20551b38b5fde3200ecefa9',
    'ar/Statements.lean': '521683bcdda2ca4d9ab0288ae0fe5951d3943c87f10bfa38b2e6a4bbef4173ca',
    'ar/Challenge.lean': 'd0f6b830c578812bf6b054ab8313b55a42d6898aa573bc279a5bacf28e5ed08b',
    'ar/comparator.json': 'b51028490c60e92238301b43f4ac57f46147183576b3e1a5f6b7371fa2b65417',
    'ar/src/Theorems/Abc.lean': '066ddec31474be3284ea6031a846d308a11a62fe86a56ea1b77c274fcdc3473f',
    'ar/src/Theorems/Subspace.lean': 'fc983289238686f19f1b76c414bf960805909e3aff03829c6d4f9c1799b07765',
    'live.lean': 'aaabcc4c19028bc62f4a735313758b980c38c6a7ceabe3e05c6315857ff88b22',
    'mit': 'abb892b6118bbefce3094251480926c54413916af432b7e196cdfd8101dc91f5',
}
FIB_FILES = ['README.md', 'proof-en.md', 'FibonacciSquareSums.lean', 'Verify.lean',
             'verification.txt', 'lakefile.toml', 'lean-toolchain']
PIN = '6b1a33c1a32933e35fb9584b09ac00f74f4eea16'
IMPORTS = 'import Mathlib\nimport Theorems.Abc\nimport Theorems.Subspace\n'
AXIOMS = ['propext', 'Quot.sound', 'Classical.choice']


def norm(s):
    return ' '.join(s.split())


def verify(p, implication):
    def read(name):
        return (p/name).read_text(encoding='utf-8')

    def check_file(name, h):
        assert sha256((p/name).read_bytes()).hexdigest() == h, name

    for name, digest in DIGESTS.items():
        check_file(name, digest)
    checks = {name: h for h, name in (line.split('  ', 1) for line in
                                     read('fib/SHA256SUMS.txt').splitlines())}
    for name in FIB_FILES:
        check_file('fib/' + name, checks[name])
    assert read('fib/lean-toolchain').strip() == 'leanprover/lean4:v4.36.0'
    assert PIN in read('fib/lakefile.toml')
    report = read('fib/verification.txt')
    assert PIN in report and 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' in report
    assert 'replaying FibonacciSquareSums with --fresh\nexit 0' in report
    printed = [line for line in report.splitlines() if 'depends on axioms' in line]
    names = re.findall(r'^#print axioms ([\w.]+)$', read('fib/Verify.lean'), re.M)
    assert len(set(names)) == len(printed) == 14
    assert names[:2] == ['Theorems.abc', 'Theorems.schmidt_subspace']
    assert printed == [f"'{s}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                       for s in names]

    mit = read('mit')
    assert PIN in mit
    words = norm(html.unescape(re.sub(r'<[^>]+>', ' ', mit)))
    assert 'Every check passes: the 287 theorems are proved' in words
    for tool in ('con-leche', 'con-ron'):
        tail = words.rsplit(tool + ' --compare abc-challenge.ndjson abc-solution.ndjson', 1)
        assert len(tail) == 2 and 'pass exit 0' in tail[1][:95]
    conf = json.loads(read('ar/comparator.json'))
    assert conf['permitted_axioms'] == AXIOMS
    assert len(set(conf['theorem_names'])) == 287
    fields, clauses = [], []
    for key, file in [('abc', 'Abc'), ('schmidt_subspace', 'Subspace')]:
        theorem = f'Statements.{key}.proof'
        assert theorem in conf['theorem_names']
        assert f'theorem {theorem} : Statements.{key} := sorry' in read('ar/Challenge.lean')
        # Compare the solution's theorem signature, the challenge proposition
        # and the full proposition displayed in the public verification record.
        prefix = f'def {key} : Prop :='
        prop = read('ar/Statements.lean').split(prefix, 1)[1].split('\n\n', 1)[0].strip()
        assert norm(prefix + ' ' + prop) in words
        sig = read(f'ar/src/Theorems/{file}.lean').split('theorem ' + key + ' ', 1)[1]
        sig = sig.split(' := by', 1)[0]
        assert norm('∀ ' + sig.replace(' :\n', ',\n', 1)) == norm(prop)
        assert sig.count(' :\n') == 1
        fields.append('  ' + key + ' ' + sig.replace('\n', '\n  '))
        clauses.append(prop)

    fib = read('fib/FibonacciSquareSums.lean')
    assert fib.startswith(IMPORTS)
    site = read('live.lean')
    predicate = 'def contributing' + site.split('def contributing', 1)[1].split('\n\n', 1)[0]
    assert predicate in fib and predicate in implication
    assert 'theorem main : contributing.Finite := by' in site and site.count('sorry') == 1
    assert 'theorem main : contributing.Finite := by' in fib

    # No assumed declarations are added. The two verified input types are
    # parameters and appear together in the final conditional theorem.
    header = ('import Mathlib\nopen UniqueFactorizationMonoid\nnamespace Theorems\n'
              'class Inputs : Prop where\n' + '\n'.join(fields) + '\n'
              'export Inputs (abc schmidt_subspace)\nend Theorems\nsection\n'
              'variable [inputs : Theorems.Inputs]\n')
    body = fib.removeprefix(IMPORTS)
    rest = '\nend\n' + implication.removeprefix('import Mathlib\n') + '\n'
    rest += '\n'.join('#print axioms ' + n for n in names[2:]) + '\n'
    rest += ('\nnamespace FibIndexCheck\n'
             'theorem from_inputs\n'
             '    (a : ' + clauses[0] + ')\n'
             '    (s : ' + clauses[1] + ') : contributing.Finite := by\n'
             '  letI : Theorems.Inputs := ⟨@a, @s⟩\n'
             '  exact via_pairs FibSum.all_pairs\n\n'
             'theorem from_index_bound [Theorems.Inputs] : contributing.Finite := by\n'
             '  obtain ⟨B, bound⟩ := FibSum.index_bound\n'
             '  exact via_bound ⟨B, fun m k y hm hk hy => bound m k y ⟨hm, hk, hy⟩⟩\n\n'
             'example [Theorems.Inputs] : contributing.Finite := OMA.S_oeis_a088060.main\n'
             '#check from_inputs\n#print axioms from_inputs\n#print axioms from_index_bound\n'
             'end FibIndexCheck\n')
    return header + body + rest


def examples():
    f = [0, 1]
    for _ in range(999):
        f.append(f[-1] + f[-2])
    hits = [(m, k) for k in range(1, 1001) for m in range(1, k)
            if f[m] < f[k] and math.isqrt(f[m]+f[k])**2 == f[m]+f[k]]
    assert hits == [(1, 4), (2, 4), (1, 6), (2, 6), (4, 7), (3, 9), (10, 11),
                    (4, 17), (12, 36)]
    return hits


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        sys.exit('usage: python3 check.py evidence-directory new-replay.lean (without -O)')
    source = Path(__file__).with_name('Implication.lean').read_text(encoding='utf-8')
    result = verify(Path(sys.argv[1]), source)
    print('Both inputs match the verification record. Qualifying pairs through index 1000', examples())
    with Path(sys.argv[2]).open('x', encoding='utf-8') as out:
        out.write(result)
