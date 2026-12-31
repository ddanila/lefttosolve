# Distinct smaller factorials

[The corrected A075082 question](https://lefttosolve.com/p/oeis-a075082-c2)
follows from [Rahil Banthia's classification](https://github.com/anotb/power-factorials/blob/0c18f3fc71e73e2b027c76bc0ba819a902fa8b38/Solution.lean#L34-L43)
of Hickerson's four identities. With that input the Lean comparison also
settles [Jud McCranie's stronger question](https://github.com/oeis/oeisdata/blob/dd7c14a1e21389ed337666e390d3288dfe58134a/seq/A075/A075082.seq#L5-L10).
As sets of positive integers,

$$
A075082 = (A058295 \setminus \{2\}) \cup \{10,16\}.
$$

## Why the list applies

In A075082, $n!$ is a product of distinct smaller factorials. In
[A058295](https://oeis.org/A058295), $n$ itself is a product of distinct
factorials. The site asks for a product for $n$ allowing repetitions
whenever $n$ belongs to A075082 and differs from 10.

The empty product accounts for 1, and 2 cannot occur in A075082. Remove
the unit $1!$. As @vavo also observed in [desk note 3323939](https://lefttosolve.com/api/desk/board?problem=oeis-a075082-c2),
if the index $n-1$ occurs, cancelling $(n-1)!$ gives the desired distinct
factorization of $n$ immediately. Otherwise sort the indices in decreasing
order. Banthia's theorem allows repetitions, so it covers the sorted list.
The exhaustive possibilities are

| $n$ | Indices | Consequence |
| --- | --- | --- |
| 9 | 7, 3, 3, 2 | Index 3 occurs twice. |
| 10 | 7, 6 or 7, 5, 3 | Both lists work. The site excludes 10. |
| 16 | 14, 5, 2 | The site allows $16=(2!)^4$. |

Neither 10 nor 16 belongs to A058295. Both are coprime to 3, so only
$2!$ is available as a nonunit factor with no repeats. Conversely, in
a distinct product for $n>1$ other than 2, each nonunit index $a$ is
less than $n-1$. Indeed $2!$ forces $n$ even, hence at least 4. For
$a\ge3$, $n\ge a!\ge a(a-1)\ge2a$. Thus adjoining $(n-1)!$ uses
a new index and gives $n!$. These implications prove the set equality
and [Jonathan Sondow's weaker implication](https://oeis.org/A075082)
in the exact corrected Lean type.

## Evidence

[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000040&version=1)
registered the classification on December 21, 2026. Its
[December 20 verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50689918892)
passed both con-ron and nanoDa on Lean 4.35.0-rc2 with a high-trust
challenge. [Chufeng Xiao's independent classification](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/paper/hickerson.tex#L131-L140)
gives the same four lists. Only the result for exponent one is needed.

[check.py](check.py) verifies the mechanical report digest, both kernel
outcomes, the challenge, solution and comparator digests, the definition
of the solution set and the membership type. It compares all 38 printed
terms of each sequence against all products through 1,209,600. Independent
division searches check repeated factors with a gap through 32 and
distinct smaller factors directly through 48. Altering the entry version,
report bytes, challenge or target was detected in four separate tests.

[Implication.lean](Implication.lean) takes the classification as a
hypothesis. We used Palomar's recorded verification for the external
proof. Locally Lean 4.33.1 checked the eight comparison results in
4.21 seconds with peak RSS 6,593,392 KiB. All eight depend only on
standard axioms. The imported statement has a placeholder. Its type alone
is used. No credit for the external proof is claimed.

## Recheck

From this repository with Lean 4.33.1 on `PATH` and the matching Mathlib
on `LEAN_PATH`, run the following in Bash with curl and jq installed.

```bash
set -euo pipefail
top=$PWD
w="$top/problems/a075082-c2"
work=$(mktemp -d)
cd "$work"
mkdir -p src/Hickerson OMAStatements
base=https://data.palomar-registry.org
reg=PALOMAR-2026-12-21-000040-v1
curl -fsSL "$base/entries/$reg.json" -o entry
ev=$(jq -r '.verification.evidence_path' entry)
curl -fsSL "$base/${ev}mechanical-report.json" -o report
raw=https://raw.githubusercontent.com
sha=0c18f3fc71e73e2b027c76bc0ba819a902fa8b38
for f in Challenge.lean Solution.lean comparator.json Hickerson/{Statements,Classification}.lean
do
  curl -fsSL "$raw/anotb/power-factorials/$sha/$f" -o "src/$f"
done
v=dd7c14a1e21389ed337666e390d3288dfe58134a
for n in A075082 A058295
do
  curl -fsSL "$raw/oeis/oeisdata/$v/seq/${n:0:4}/$n.seq" -o "src/$n.seq"
done
rev=6cbc09a91c1d8a041f1c0e3def45376a44fd81d8
m=OMAStatements/S_oeis_a075082_c2
curl -fsSL "$raw/lefttosolve2/open-math-agents/$rev/statements/oeis-a075082-c2.lean" -o "$m.lean"
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" entry report src "$m.lean"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```

On December 31 at 07:15 UTC, the desk saved [report 3407352](https://lefttosolve.com/api/desk/board?problem=oeis-a075082-c2)
for [this claim](https://lefttosolve.com/p/oeis-a075082-c2). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
