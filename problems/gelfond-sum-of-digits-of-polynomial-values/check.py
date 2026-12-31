"""Verify the publication records and print a local Lean comparison for Theorem B."""

from hashlib import sha256
from math import gcd
from pathlib import Path
import argparse
import json
import re


def require(cond, label):
    if not cond:
        raise ValueError(label)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def records(pkg):
    """Check Ringer's recorded inputs and results. Do not execute third-party code."""
    root = pkg / 'lean'
    v = root / 'verification'
    key = sha256()
    for path in sorted(v.iterdir()):
        key.update(path.name.encode() + b'\0' + bytes.fromhex(digest(path)))
    require(key.hexdigest() == 'd1477dc3fa57cb7cbce649cd9e48af3ead2dbe413b5a7803b30fa2f2a7d1827c',
            'changed verification records')

    def read(name):
        return json.loads((v / (name + '.json')).read_bytes())

    info = read('build-summary')
    require(info['toolchain']['version'] == '4.34.1' and info['build_exit'] == 0, 'toolchain')
    require(info['mathlib_revision'] == 'd13f23b723b8a846827a245b89c10fc7d3f11612', 'mathlib')
    require(info['axiom_checks'] == 217 and info['paper_audit_entries'] == 216, 'audit size')
    for pdf, expected in info['paper_sha256'].items():
        require(read('paper-binding')['sha256'][pdf] == expected, pdf)
        require(digest(pkg / 'paper' / pdf) == expected, pdf)

    manifest = read('core-source-manifest')
    bindings = read('build-artifact-bindings')
    scan = read('trust-summary')
    require(scan['source_manifest_sha256'] == bindings['source_manifest_sha256']
            == digest(v / 'core-source-manifest.json'), 'manifest')
    require(not any(scan['closure_issues'].values()), 'closure')
    for flag in ['risky_occurrences', 'unknown_options', 'trust_sensitive_options']:
        require(scan[flag] == 0, flag)
    for record in manifest['project_metadata']:
        p = root / record['path']
        if record['status'] == 'present':
            require(digest(p) == record['sha256'], p)
        else:
            require(record['status'] == 'missing' and not p.exists(), p)
    sources = {f['path']: f['sha256'] for f in manifest['sources']}
    artifacts = {f['source']: f['source_sha256'] for f in bindings['artifacts']}
    require(len(sources) == len(manifest['sources']) == len(bindings['artifacts'])
            == scan['source_modules'] == info['source_modules'] == 4622, 'file count')
    require(sources == artifacts, 'recorded source hashes')
    for f in bindings['artifacts']:
        require(digest(root / f['source']) == f['source_sha256'], f['source'])
        for suffix in ['trace', 'olean']:
            require(re.fullmatch('[a-f0-9]{64}', f[suffix + '_sha256']), suffix)

    modules = {p.removesuffix('.lean').replace('/', '.') for p in sources}
    order = {p: i for i, p in enumerate(manifest['project_build_order'])}
    require(modules == set(order) and len(modules) == len(sources), 'module names')
    edges = manifest['local_import_edges']
    require(len(edges) == 9868, 'edges')
    for edge in edges:
        require(order[edge['from']] > order[edge['to']], edge)
    published = (v / 'axioms.txt').read_text().splitlines()
    require(len(published) == len(set(published)) == 217, 'axiom lines')
    for line in published:
        require(line.endswith(': [Classical.choice, Quot.sound, propext]'), line)
    require(any(line.startswith('GelfondSarnak.Paper.masterB:') for line in published), 'B')
    audit = (v / 'statement-types.txt').read_text()
    require('GelfondSarnak.Paper.masterB : (∀ (data : GelfondSarnak.Targets.MainData)' in audit,
            'type record')
    base = root / 'GelfondSarnak'
    require('abbrev masterB := (@GelfondSarnak.PaperInteger.jointWords)'
            in (base / 'Paper.lean').read_text(), 'masterB link')
    print(f'{len(sources)} sources, {len(edges)} import edges, {len(published)} axiom reports')
    return base


def examples():
    # The two lists have disjoint endpoints and the same length even for fractional cutoffs.
    def digits(q, n):
        if n == 0:
            return 0
        return n % q + digits(q, n // q)

    def alternative(q, n):
        power = 1
        while power * q <= n:
            power *= q
        total = 0
        while power:
            x, n = divmod(n, power)
            total += x
            power //= q
        return total

    checks = 0
    signs = set()
    for q in (2, 3, 5, 6, 10, 12):
        for f in (lambda n: n, lambda n: 9*n+7, lambda n: (n-13)**2,
                  lambda n: 9*n**3, lambda n: n**4 - n**2):
            ds = [digits(q, f(n)) for n in range(515)]
            rev = [alternative(q, f(n)) for n in range(515)]
            require(ds == rev, q)
            for m in range(1, 10):
                if gcd(m, q-1) != 1:
                    continue
                for a in range(-m-1, 2):
                    for num in [-5, 0, 1, 10, 11, 37, 499, 2565, 2566, 2570]:
                        # x = num/5. Count directly with the strict inequality.
                        left = sum(5*n < num and (s-a) % m == 0 for n, s in enumerate(ds))
                        N = max(0, -(-num // 5))
                        right = sum(s % m == a % m for s in rev[1:N+1])
                        require(left-right == int(ds[0] % m == a % m)
                                - int(ds[N] % m == a % m), (q, m, a, num))
                        if m == 1:
                            require(left == N, num)
                        signs.add(left-right)
                        checks += 1
    require(signs == {-1, 0, 1}, signs)
    # Dropping the gcd hypothesis fails for a positive cubic.
    require(all(digits(10, 3*n**3) % 3 == 0 for n in range(1001)), 'bad control')
    print(f'{checks} cutoff and residue comparisons, both endpoint signs attained')


# Extract the relevant statement verbatim, omitting the original proof and other modules.
# For the local check use the extracted namespace, the site's Mathlib and a proposition parameter.
def bridge(base, local):
    def part(path, lo, hi):
        src = (base / (path + '.lean')).read_text().splitlines()
        return '\n'.join(src[lo - 1:hi]) + '\n'
    decl = part('MainTheorems/PaperInteger', 98, 118)
    assert decl.startswith('theorem jointWords :') and decl.endswith(' :=\n')
    return (local.rstrip() + '\n\n' +
            '-- Stefan Ringer, 2026, Apache-2.0. Definitions and statement extracted from the pinned release.\n'
            'noncomputable section\nopen Classical\nnamespace GelfondSarnak\n' +
            part('Foundation/Digits', 24, 24) +
            'namespace Targets\n' + part('Targets/Common', 33, 45) +
            part('Targets/Common', 83, 84) + part('Targets/Common', 88, 103) +
            'end Targets\nend GelfondSarnak\n' + part('Targets/Main', 14, 66) +
            'namespace DigitComparison\nopen GelfondSarnak.Targets\n' +
            'def MasterB : Prop :=' + decl.removeprefix('theorem jointWords :').removesuffix(' :=\n')
            + '\n\n' + SPECIALIZE)


SPECIALIZE = r"""def bases (q : ℕ) (hq : 2 ≤ q) : DistinctBases :=
  ⟨1, le_rfl, fun _ => q, fun _ => hq, fun _ _ _ => Subsingleton.elim _ _⟩

theorem single (master : MasterB) : OnePosition := by
  intro q m hq hm hcop F h
  rcases h with ⟨P, hd, hl, rfl⟩ | ⟨α, β, hα, rfl⟩
  · let D : MainData :=
      ⟨.polynomial P hd hl, bases q hq, fun _ => m, fun _ => hm, fun _ => hcop, 1, le_rfl⟩
    obtain ⟨η, C, R, he, hc, hr, wh⟩ := master.1 D
    refine ⟨η, C, R, he, hc, hr, ?_⟩
    intro N hN a
    have est := (wh N hN (fun _ _ => a)).1
    have hdens : jointWordDensity D = (m : ℝ)⁻¹ := by
      change (∏ _i : Fin 1, ((m : ℝ)^1)⁻¹) = _
      rw [Fin.prod_univ_one, pow_one]
    have eq : jointWordCount D (fun _ _ => a) N false =
        hits q m (fun x => P.eval x) a N := by
      unfold jointWordCount hits
      apply congrArg Finset.card
      ext n
      simp [D, bases, floorDigitSum, nonnegativeArgument, AdmissibleInput.eval,
        GelfondSarnak.digitSum, OMA.S_gelfond_sum_of_digits_of_polynomial_values.digitSum]
    rwa [eq, hdens] at est
  · obtain ⟨η, C, R, he, hc, hr, wh⟩ :=
      master.2 (bases q hq) (fun _ => m) (fun _ => hm) (fun _ => hcop) α hα β
    refine ⟨η, C, R, he, hc, hr, ?_⟩
    intro N hN a
    have est := (wh N hN (fun _ => a)).1
    have prod_one : (∏ _i : Fin (bases q hq).count, (m : ℝ)⁻¹) = (m : ℝ)⁻¹ :=
      Fin.prod_univ_one (fun _ => (m : ℝ)⁻¹)
    rw [prod_one] at est
    simpa [hits, bases, nonnegativeArgument, floorDigitSum, GelfondSarnak.digitSum,
      OMA.S_gelfond_sum_of_digits_of_polynomial_values.digitSum] using est

theorem exact_result (master : MasterB) :
    type_of% @OMA.S_gelfond_sum_of_digits_of_polynomial_values.main :=
  transfer (single master)

end DigitComparison
end
#print axioms DigitComparison.single
#print axioms DigitComparison.exact_result
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path, help='Pinned gelfond-sarnak checkout')
    parser.add_argument('output', type=Path, help='New local Lean file')
    args = parser.parse_args()
    base = records(args.repository)
    examples()
    src = Path(__file__).with_name('Implication.lean').read_text()
    with args.output.open('x') as out:
        out.write(bridge(base, src))


if __name__ == '__main__':
    main()
