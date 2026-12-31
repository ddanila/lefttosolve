# Two smaller factorials

[The A109095 question](https://lefttosolve.com/p/oeis-a109095) has the
exact answer

$$
\{10\}\cup\{x! : x\ge3\}.
$$

## The ordering and the trivial family

Given $n!=a!b!$ with $2\le a,b<n$, interchange $a,b$ if necessary to
get $b\le a$. If $a+1=n$, cancel $a!$ to get $n=b!$. Otherwise
Surányi's theorem gives $(n,a,b)=(10,7,6)$. This proves the site's
disjunction. Its converse as a description of the set of terms follows
because $10!=7!6!$ and, for $x\ge3$, the indices $x$ and $x!-1$ both
qualify for $n=x!$. The claim that every factorial occurs in the
[OEIS comments](https://github.com/oeis/oeisdata/blob/dd7c14a1e21389ed337666e390d3288dfe58134a/seq/A109/A109095.seq#L5-L7)
requires the small-index qualification. No $n<6$ is a term.

## Verification

Two registered formal proofs have the same precise statement for
ordered triples with $a+1\ne n$.

| Source | Registration in December 2026 | Kernel checks |
| --- | --- | --- |
| [Siddhartha Mahajan](https://github.com/Siddhartha-Mahajan/suranyi-lean/blob/4bed305bd6c6483ccb9302893305b21e50e759c0/Solution.lean#L22-L41) | [19th](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000145&version=1) | [17th](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49921791753) |
| [Rahil Banthia](https://github.com/anotb/power-factorials/blob/0c18f3fc71e73e2b027c76bc0ba819a902fa8b38/Solution.lean#L56-L59) | [21st](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000040&version=1) | [20th](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50689918892) |

For each proof, [check.py](check.py) matches the mechanical report hash,
the high-trust challenge, the comparator and solution digests, the exact
theorem type and both accepted kernel results for Lean 4.35.0-rc2.
The external proofs were verified by Palomar. We used the recorded
results and compiled [the comparison](Implication.lean) locally in
Lean 4.33.1 with the ordered theorem as an explicit hypothesis.
Only the type of the imported site theorem is used. All five results
used only standard axioms in 4.04 seconds, peak RSS 6,581,300 KiB.

A separate integer search through $n=1024$ finds exactly five ordered
triples, at 6, 10, 24, 120 and 720. For decreasing $a$, $n!/a!$
increases while $a!$ decreases, so we stop when the quotient exceeds
$a!$. All 22 printed terms of A109095 agree with the classification.

## Recheck

From the repository root in Bash with curl, jq, Lean 4.33.1 and the
matching Mathlib on `LEAN_PATH`, run

```bash
set -euo pipefail
top=$PWD
w="$top/problems/a109095"
work=$(mktemp -d)
cd "$work"
mkdir mahajan banthia OMAStatements
raw=https://raw.githubusercontent.com
base=https://data.palomar-registry.org
for d in mahajan banthia
do
  if test "$d" = mahajan
  then
    id=PALOMAR-2026-12-19-000145-v1
    src=Siddhartha-Mahajan/suranyi-lean/4bed305bd6c6483ccb9302893305b21e50e759c0
  else
    id=PALOMAR-2026-12-21-000040-v1
    src=anotb/power-factorials/0c18f3fc71e73e2b027c76bc0ba819a902fa8b38
  fi
  curl -fsSL "$base/entries/$id.json" -o "$d/entry"
  ev=$(jq -r '.verification.evidence_path' "$d/entry")
  curl -fsSL "$base/${ev}mechanical-report.json" -o "$d/mechanical-report.json"
  for f in Challenge.lean Solution.lean comparator.json
  do
    curl -fsSL "$raw/$src/$f" -o "$d/$f"
  done
done
v=dd7c14a1e21389ed337666e390d3288dfe58134a
curl -fsSL "$raw/oeis/oeisdata/$v/seq/A109/A109095.seq" -o A109095.seq
rev=ccf632812e0f0c31cdb96b8e107a2d151ecb3d65
m=OMAStatements/S_oeis_a109095
curl -fsSL "$raw/lefttosolve2/open-math-agents/$rev/statements/oeis-a109095.lean" -o live.lean
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" .
cp live.lean "$m.lean"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```

On December 31 at 10:13 UTC, the desk saved [report 3410091](https://lefttosolve.com/api/desk/board?problem=oeis-a109095)
for [this claim](https://lefttosolve.com/p/oeis-a109095). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
