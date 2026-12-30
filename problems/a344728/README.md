# A344728 and the tilting poset of type D

[Robert Leshner's argument and formal proof](https://github.com/lefttosolve2/open-math-agents/pull/98445) concern every rank at least three and every orientation. The [statement](https://github.com/lefttosolve2/open-math-agents/blob/3c59aa04040503a31d533c182b4d2c142236cd55/statements/oeis-a344728.lean) counts ordered endpoints whose **closed** interval is a chain. A singleton counts once. The count is conjectured in [A344728](https://oeis.org/A344728).

**Verification only.** The proof belongs to Robert Leshner, who credits assistance from OpenAI Codex. [@tygyh's December 27 note 3266129](https://lefttosolve.com/api/desk/board?problem=oeis-a344728) describes an earlier replay. This folder contains our comparison, finite checks, archive verifier and packaging script. No archive, generated proof or compiled library is committed. We found no grant covering redistribution of the unmerged proof as a new Apache 2.0 contribution. The [site client](https://github.com/lefttosolve2/open-math-agents/blob/3c59aa04040503a31d533c182b4d2c142236cd55/tools/oma.sh#L3217-L3228) also excludes project forks from “solved elsewhere” reports.

**The local upstream checker accepted the single-file proof of the original claim and a separate adaptation to R2.H2.** The two checks took 25 minutes 40 seconds and 25 minutes 16 seconds respectively under an enforced 7 GiB limit. Both used only the three standard axioms. The [packaging instructions](#local-packaging-for-the-original-author) let the author regenerate the tested bytes directly from his own archive.

On December 29 at 17:16:48 UTC the desk returned HTTP 503 with error 1102
when assigning R2.H2. I found no lease or posted note on the follow-up
read. I did not repeat the assignment or submit the author's work.

## What changed since the original receipts

On November 29, 2026, Leshner linked a [source archive](https://github.com/rleshner/open-math-agents/commit/3b3c2f1060379b1bf8439fe37c55f533e1442cc6) from the statement PR. Only the statement landed in that PR. The download contains a modular proof of the whole statement and a separate historical submission tree. All 13 historical checker verdicts agree with the files in the tree. We checked their targets, source hashes and 38 dependency hashes against the archived bytes and accounted for every child of all four reductions. The tree has eight terminal proofs. The archived checker commit is `c604329c2c023ddb0c731e9d35dc5c9a75ab09ca`.

The archive's first reduction separates a generating function identity from coefficient extraction. It hashes to `b5ed542719b2c657cb7d42fca8e7e56496428a50d01520741a7d160e7bbf5223`. On [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/3c59aa04040503a31d533c182b4d2c142236cd55) the same path has a different statement. Two splits are available.

* [R1](https://github.com/lefttosolve2/open-math-agents/pull/360682), credited to @albertpotter2300 via @science-prince, asks for the polynomial identity separately for aligned and opposed forks. The arrows beyond the last vertex are set to false.
* [R2](https://github.com/lefttosolve2/open-math-agents/pull/397835) by @kkvirani asks for independence of orientation and then for the polynomial identity at the all-true orientation. A [separate proof of H1](https://github.com/lefttosolve2/open-math-agents/blob/9d10674e1307c3043ede6ac152e5b21c90fb5084/proofs/oeis-a344728.R2.H1.lean) already reached main.

Write $f=n-2>0$ and let $C_f(o)$ be the count in orientation $o$. By Leshner's theorem it equals the same rational expression in $f$ for every $o$. Substituting $n=f+2$ and clearing the denominators gives

$$
2(2f+1)(f+2)(f+3)C_f(o)
=\binom{2f+2}{f+1}f(9f^3+42f^2+62f+31).
$$

[Implication.lean](Implication.lean) proves this identity for arbitrary $o$. The two R1 cases and R2.H2 follow by specialization. R2.H1 follows by comparing the rational formulas. The last checks apply the current reductions back to those four theorems to recover the exact original proposition in two ways.

## Verification on December 29

[replay.py](replay.py) checks the source archive, both manifests, all 433 module hashes and the exact statement and reduction bytes. It runs only the staging mode of the pinned rebuild script. The compact statement has a different source hash. The expanded statement is byte-identical to main and already defines some objects formerly defined in the modules. The author's expansion leaves one documentation comment in `SparseEuler.lean` attached to a variable command. The first compilation stopped there. Changing its opening from `/--` to `/-` makes it an ordinary comment. No mathematical expression changes. The script checks the hashes and order of all 435 resulting files before adding the two public reductions and the comparison.

[examples.py](examples.py) independently computes the Euler form twice, first from the signed root matrix, then in simple-root coordinates by summing along edges. It enumerates maximal-size compatible root families, checks that their generated classes are distinct and counts comparable endpoint pairs whose entire interval is linearly ordered. It also decodes the certificate words using the matrix and verifies the local witness conditions.

**The modular proof built successfully.** We compiled all 435 staged files, both current reductions and the comparison using the pinned toolchain. All 438 files matched a separate clean staging. The universal theorem, `OMA.solution`, the polynomial comparison, the four specializations and both round trips each depend only on `propext`, `Classical.choice` and `Quot.sound`. The unproved placeholder in the public statement supplies its type only. No final theorem uses that placeholder as a proof. The slowest of the first 435 builds took 50 seconds. The highest single-process RSS was 7,103,652 KiB under the 7 GiB cap. The comparison took 4.45 seconds. These times measure individual files. A modular build alone cannot certify compliance with the submission time limit.

The finite replay checked all 5,328 pair and orientation choices. Of those, 3,744 had a nonpositive forward Euler form. The other cases comprised 552 compatible and 1,032 incompatible pairs. The replay checked all positive roots as test vectors, including those outside the archive's restricted family. It covered all 170 explicit words and 38 default-zero words. It also checked both exact formulas against all 1,657 rows of the [OEIS b-file](https://oeis.org/A344728/b344728.txt) for ranks 3 through 1,659. Those rows check the formula's arithmetic. The independent enumeration below computes the actual intervals. The first arrow bit is redundant but the enumeration includes both settings.

| Rank | Bit masks | Tilting objects per mask | Linear intervals per mask |
| ---: | ---: | ---: | ---: |
| 3 | 8 | 5 | 12 |
| 4 | 16 | 20 | 79 |
| 5 | 32 | 77 | 419 |
| 6 | 64 | 294 | 2,036 |
| 7 | 128 | 1,122 | 9,435 |

## Reproduce the checks

Use a project checkout at `3c59aa04040503a31d533c182b4d2c142236cd55` and a prepared formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The latter uses Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following in Bash from the root of this repository, with the matching Lean binaries on PATH. Set `OMA` and `OMA_FC` to the absolute paths of the two checkouts. Use a fresh directory for each replay. Review the pinned staging script before executing it.

```bash
set -euo pipefail
here="$PWD"
p="$here/problems/a344728"
work=$(mktemp -d)
curl -fLSs 'https://raw.githubusercontent.com/rleshner/open-math-agents/3b3c2f1060379b1bf8439fe37c55f533e1442cc6/complete-proof.tar.xz' \
  -o "$work/complete-proof.tar.xz"
args=("$work/complete-proof.tar.xz" "$OMA/statements/oeis-a344728.lean"
      "$OMA/reductions/oeis-a344728.R1.lean" "$OMA/reductions/oeis-a344728.R2.lean")
python3 -B "$p/replay.py" "${args[@]}" --stage "$work/build"
scripts/capped.sh timeout 1800 python3 -B "$p/test_replay.py" "${args[@]}"
curl -fLSs 'https://oeis.org/A344728/b344728.txt' -o "$work/b344728.txt"
echo "ff0d35fdfb34337c9b7c8d2d571bd3c259289633980a85656af7a3c0f5e8bcc7  $work/b344728.txt" | sha256sum -c
scripts/capped.sh timeout 1800 python3 -B "$p/examples.py" \
  "$work/build/CertificateTable.lean" --rank 7 --terms "$work/b344728.txt"

libpath=$(cd "$OMA_FC" && lake env python3 -c \
  'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
export LEAN_PATH="$work/build:$libpath"
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
cd "$work/build"
while IFS= read -r name; do
  rel=${name//.//}
  "$here/scripts/capped.sh" timeout 1800 lean -j1 -DElab.async=false -R "$PWD" \
    -o "$rel.olean" "$rel.lean"
done < order.txt
cd "$here"
unset LEAN_PATH
```

[The regression checks](test_replay.py) rejected 14 faults including changed inputs, a stale reduction, inconsistent verdicts, a missing dependency, overwritten stages, a permutation of the declared build order and damaged witness data.

## Local packaging for the original author

On December 30 at 20:17 UTC I [invited Robert Leshner to submit his proof](https://github.com/lefttosolve2/open-math-agents/pull/98445#issuecomment-8233434777) on his original PR. I checked that both targets were still open before sharing these instructions. He retains the choice of whether to submit either version.

[bundle.py](bundle.py) groups the modules into Lean sections in dependency order. It drops imports supplied by the top of the file, scopes the large recursion and heartbeat settings to the theorems that need them and renames four private lemmas in `MomentAlgebra` to avoid collisions. It does not submit anything.

```bash
mkdir "$work/proofs"
python3 -B "$p/bundle.py" "$work/build" "$work/proofs/oeis-a344728.lean" --root
python3 -B "$p/bundle.py" "$work/build" "$work/proofs/oeis-a344728.R2.H2.lean"
```

The first file targets the original problem directly. The second specializes to R2.H2. These are alternatives. Test only against a clean scratch checkout of the matching site tools, data and prerequisites. Neither file should be published without authorization from its author.

| Target | Bytes | SHA-256 |
| --- | ---: | --- |
| Original | 1,134,571 | `a2db9b9c8dcb1d7b143bc988faab6e43d8e51712767c308df4fc79218510fe8f` |
| R2.H2 | 1,135,295 | `3e8046d7730b3497fdbf57f57d56b77263f09997d12b212d5e37066da75301af` |

Both files passed upstream lint. To isolate the last part of the proof we also imported the already checked certificate modules and combined the remaining code and both conclusions in one file. This took 180.35 seconds. The only axioms at both conclusions were `propext`, `Classical.choice` and `Quot.sound`. This was a partial timing run.

On December 29 at 16:47:45 UTC the unmodified [upstream checker](https://github.com/lefttosolve2/open-math-agents/blob/008f2bf81c9da1e4e07df36359b8cbb9ad99baf7/tools/check.sh) returned `accepted` for `proofs/oeis-a344728.lean`. It checked `OMA.solution : type_of% @OMA.S_oeis_a344728.main`, reported only the three standard axioms and passed the guard. We verified all 15 tool, data, statement and reduction hashes against that upstream revision. The check took 1,539.55 seconds with four Lean threads, a 7 GiB cgroup memory cap and no swap. The cgroup peak was 4.9 GiB. Maximum process RSS, which also includes resident shared mappings, was 9,710,352 KiB. Timings and memory use may vary on other runners.

At 17:16 UTC the separate proof of `OMA.R_oeis_a344728_R2.H2` also returned `accepted`. The guard passed with the same three axioms. The check took 1,515.70 seconds, with a 4.9 GiB cgroup peak and 9,690,244 KiB maximum process RSS under the same settings. Both checks included all certificate calculations. We rechecked the 15 input hashes on [main](https://github.com/lefttosolve2/open-math-agents/tree/3ebc4396f6216bf9b448895f901e1daf9529c11b) and regenerated both files byte for byte.

The following command tests the original claim. For the other check, change `f` to `proofs/oeis-a344728.R2.H2.lean` and choose a different verdict filename. Use a disposable checkout for `OMA`. The no-clobber copy protects an existing proof.

```bash
(
  cd "$OMA"
  f=proofs/oeis-a344728.lean
  mkdir -p proofs
  (set -C; cat "$work/$f" > "$f")
  export OMA_FC OMA_LINT_MERGED=1 LEAN_NUM_THREADS=4 MIMALLOC_PURGE_DELAY=0
  "$here/scripts/capped.sh" timeout 1800 tools/check.sh "$f" "$work/verdict.json"
)
```
