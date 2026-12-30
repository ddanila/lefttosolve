#!/usr/bin/env python3
"""Verify the A290349 evidence and emit the conditional Lean 4.33.1 replay."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import html
import json
import re
import sys


DIGESTS = {
    'mp/A290349Congruent/Main.lean': '469bff1baf3d61bee1b9e11481b87035465b1b2bac233828974b552cfd0d8024',
    'mp/Solution.lean': 'fa012464a2583d230d4b2b03fceaaac4a2870e9dd3def7328c6ca6cd48bbedb6',
    'mp/LICENSE': '054a87c31f551754b08234720fb4a17bf208e404ec41be4d08ef09ec6cff11cc',
    'tc/TunnellPort/Counts.lean': 'a34af200d1bf6672dc5030822955085bdf2ec28441911dc263b67e0a7aaccfcd',
    'tc/TunnellPort/Reduction.lean': 'a3cc25941e29de930970eb80ee8ea96e5ccb0c6aef99b89da376ed542f2c0374',
    'tc/TunnellPort/Unconditional.lean': '7b31dad0210c8f1641119b1ae07096bd3bf025998e47ea141ccff87969061c7e',
    'tc/verification/axioms.log': '032eb2a578bfc8e4a9c4671415d20361e6f3dcc04dc32b1d9f2d49dfc79e7107',
    'tc/verification/conleche.log': '68bd4f73fca9758eeafbd73749a6e5fee8cd2ec3e40f4cb28fb76e61cc791ef3',
    'tc/verification/nanoda.log': '53c0dc222a03cf2e567c7854a10f648582503c0f69ce44b3a19f2324d4d9b5e0',
    'tc/verification/shared-comparison.txt': '4ad215e897dd25908bd130702e0902ea09916cc2d4407427d8e6122ccda72daf',
    'tc/verification/merge.py': 'e2238abad41f8c10cb5eb405fec68adbb376c465a8153c45eccc5efb0442c329',
    'tc/verification/shared-differences.ndjson': 'cd1d2969bf248db404f561199a49d5a06de12594c29d5b33a66e525ed11e43e5',
    'live.lean': '141a4500d4a4e4ccd11a1186101176b3bab88756c35420db499982f916bd6821',
    'mit': 'f9ce4aae2dbb9b7570d1e5ed391908942c955cd105300e1be448dc69cd6fa698',
}
BSD = '25d68c071b4859f800ddbe07a3d51f37830104d2'
FINAL = """namespace LeastCongruentCheck
open CongruentNumber

theorem composed
    (ho : ∀ n : ℕ, Squarefree n → Odd n → 2 * (A n).ncard = (B n).ncard → congruentNumber n)
    (he : ∀ n : ℕ, Squarefree n → Even n → 2 * (C n).ncard = (D n).ncard → congruentNumber n) :
    ∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 3, 5} : Finset ℕ) :=
  from_minimum (a290349_exists_of_tunnell ho he) (a290349_of_tunnell ho he)

#check composed
#print axioms composed
end LeastCongruentCheck
"""


def norm(s):
    return ' '.join(s.split())


def verify(p, bridge):
    def read(name):
        return (p/name).read_text(encoding='utf-8')

    for name, digest in DIGESTS.items():
        assert sha256((p/name).read_bytes()).hexdigest() == digest, name
    m = read('mp/A290349Congruent/Main.lean')
    solution = read('mp/Solution.lean')
    count = read('tc/TunnellPort/Counts.lean')
    criterion = read('tc/TunnellPort/Unconditional.lean')
    reduction = read('tc/TunnellPort/Reduction.lean')
    axioms = read('tc/verification/axioms.log')
    kernel = read('tc/verification/nanoda.log')
    for name in ('congruentNumber', 'A', 'B', 'C', 'D'):
        key = f'def {name} (n : ℕ)'
        definition = key + count.split(key, 1)[1].split('\n\n', 1)[0].split('\ndef ', 1)[0]
        assert norm(definition) in norm(m)
        assert f'def CongruentNumber.{name} ' in kernel
    for name, parity, x, y in (('odd', 'Odd', 'A', 'B'), ('even', 'Even', 'C', 'D')):
        t = f'Tunnell_{name}_converse'
        tail = f'2 * ({x} n).ncard = ({y} n).ncard → congruentNumber n'
        prop = f'∀ n : ℕ, Squarefree n → {parity} n → ' + tail
        assert prop in m and prop in solution and prop in FINAL
        assert prop.replace('∀ n : ℕ,', '∀ (n : ℕ),') in axioms
        assert f'theorem CongruentNumber.{t} ' in kernel
        expected = (f'theorem {t} (n : ℕ) (hsqf : Squarefree n) (h{name} : {parity} n) : '
                    f'{tail} := Conditional.{t} weakBSDOverQ n hsqf h{name}')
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

    live = read('live.lean')
    for key in ('def IsCongruent', 'noncomputable def a'):
        decl = key + live.split(key, 1)[1].split('\n\n', 1)[0]
        assert decl in bridge
    goal = live.split('theorem main : ', 1)[1].split(' := by', 1)[0]
    assert goal in bridge and goal in FINAL

    def body(s):
        return 'namespace CongruentNumber\n' + s.split('namespace CongruentNumber\n', 1)[1]

    # Mathlib 4.33 uses the opposite order for the two witnesses.
    old = 'obtain ⟨t, s, rfl, hs⟩ := exists_sq_mul_squarefree n'
    new = 'obtain ⟨s, t, rfl, hs⟩ := Nat.sq_mul_squarefree n'
    assert m.count(old) == 1
    return '\n'.join(['import Mathlib', body(m.replace(old, new)), body(solution),
                      bridge.strip().removeprefix('import Mathlib\n'), FINAL])


def residues():
    assert {(2*x*x + y*y) % 8 for x in range(8) for y in range(8)} == {0, 1, 2, 3, 4, 6}
    assert {(8*x*x + 2*y*y) % 16 for x in range(16) for y in range(16)} == {0, 2, 8, 10}
    choices = Counter()
    for r in range(240):
        if r % 4:
            for m in (1, 2, 3, 5):
                kernel = r // m if r % m == 0 else r * m
                if kernel % 8 in (5, 6, 7):
                    choices[m] += 1
                    break
            else:
                raise ValueError(f'No multiplier for {r}')
    assert choices == {1: 90, 2: 45, 3: 15, 5: 30}
    return choices


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        sys.exit('usage: python3 check.py evidence-directory new-replay.lean (without -O)')
    source = Path(__file__).with_name('Implication.lean').read_text(encoding='utf-8')
    result = verify(Path(sys.argv[1]), source)
    print('Witness counts for the 180 residues', residues())
    with Path(sys.argv[2]).open('x', encoding='utf-8') as out:
        out.write(result)
