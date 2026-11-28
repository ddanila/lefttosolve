"""Isolated exact-target Lean check, axiom audit, and independent sequence checks."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(args, **kwargs):
    p = subprocess.run(args, text=True, capture_output=True, **kwargs)
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout


def main():
    for source in json.loads((HERE/'sources/provenance.json').read_text()):
        assert hashlib.sha256((HERE/'sources'/source['file']).read_bytes()).hexdigest() == source['sha256']
    lake = shutil.which('lake') or str(Path.home()/'.elan/bin/lake')
    paths = run([lake, 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT).strip()
    paths = os.pathsep.join(p for p in paths.split(os.pathsep)
                           if Path(p).resolve() != ROOT/'.lake/build/lib/lean')
    lean = run([lake, 'env', 'which', 'lean'], cwd=ROOT).strip()
    statement = (ROOT/'statements/oeis-a338942.lean').read_text()
    proof = (ROOT/'proofs/oeis-a338942.lean').read_text()
    assert re.findall(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', statement) == ['sorry']
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', proof)
    with tempfile.TemporaryDirectory(prefix='a338942-check-') as tmp:
        base = Path(tmp)
        module = base/'OMAStatements/S_oeis_a338942.lean'
        module.parent.mkdir()
        module.write_text(statement)
        env = dict(os.environ, LEAN_PATH=paths)
        log = run([lean, str(module), '-o', str(module.with_suffix('.olean'))], cwd=tmp, env=env)
        env['LEAN_PATH'] = tmp + os.pathsep + paths
        p = base/'Proof.lean'
        p.write_text(proof + '\nexample : type_of% @_root_.OMA.S_oeis_a338942.main := _root_.OMA.solution\n#print axioms OMA.solution\n')
        log += run([lean, str(p)], cwd=tmp, env=env)
        found = re.search(r"'OMA.solution' depends on axioms: \[([^\]]*)\]", log)
        assert found, log
        axioms = set(map(str.strip, found[1].split(',')))
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, axioms
        samples = base/'Samples.lean'
        samples.write_text('''import OMAStatements.S_oeis_a338942
open OMA.S_oeis_a338942
example : Contains 1 12 := ⟨0,0,1,2,by decide⟩
example : Contains 12 1200 := ⟨1,0,2,0,by decide⟩
example : Contains 12 3124 := ⟨1,3,1,4,by decide⟩
example : Contains 55 255 := ⟨1,2,0,0,by decide⟩
example : ¬ Contains 0 0 := by
  rintro ⟨d,p,s,r,h,_⟩
  have : 0 < (10:ℕ)^d := Nat.pow_pos (by decide)
  omega
''')
        log += run([lean, str(samples)], cwd=tmp, env=env)
    (HERE/'reviews/lean-check.txt').write_text(log.replace(tmp, '<isolated-check>'))
    simulation = json.loads(run([shutil.which('python3'), str(HERE/'explore.py')], cwd=ROOT))
    report = dict(simulation=simulation, axioms=sorted(axioms), exact_target_guard=True,
                  statement_sha256=hashlib.sha256(statement.encode()).hexdigest(),
                  proof_sha256=hashlib.sha256(proof.encode()).hexdigest())
    (HERE/'reviews/local-check.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
