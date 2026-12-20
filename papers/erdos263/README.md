# A one-sided logarithmic criterion for the irrationality of doubly exponential reciprocal sums

Research note for review, 20 December 2026. No venue submission has been made.
The proposed byline is Danila Sukharev, the category is math.NT and the
proposed manuscript license is CC BY 4.0. The draft identifies AI authorship.

For positive integers with $b_n/2^{2^n} \to 1$, Theorem 1 proves
irrationality of the reciprocal sum under the eventual upper bound
$1+1/n+1/(n\log n)$ on this ratio. The unrestricted Erdős 263(i)
question remains outside the proof. Section 6 separates the result from
specific earlier tests. Sections 7–8 give a stronger paper argument.
See Section 9 for the exact Lean coverage.

## Build and inspect

Run `python3 build.py` here with Tectonic installed. Its first run may
download TeX packages. Alternatively use `python3 build.py --engine pdflatex`
with a full TeX installation. The reviewed PDF was built with Tectonic.
Run `sha256sum -c SHA256SUMS` to check the distributed artifacts before
rebuilding. PDF bytes may vary with engine and package versions.

The ZIP contains the manuscript, metadata, replay record and local proof
sources. The build checks the proof file hashes without invoking Lean.
In the repository these files live in [problems/erdos263](https://github.com/ddanila/lefttosolve/tree/cbdf1abe7a4f8535910e9d103897cf3ba7fa2e63/problems/erdos263).
In an extracted archive they live in `formal/`.
The two JSON metadata drafts use different names for the comments field.
Neither the build nor the replay sends the manuscript to a venue.

## Reproduce the formal check

Use Lean 4.33.1 with the [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
and its pinned Mathlib. The imported [Open Math Agents reductions](https://github.com/lefttosolve2/open-math-agents/tree/22d42ebb822925c9ef8c497a51e1e96b7b510b6e/reductions)
are external dependencies. In a fresh checkout copy both files listed in
`verification.json` from their source paths to the corresponding
`OMAReductions/` paths inside Formal Conjectures. Check each copy with
`git hash-object` against its recorded Git blob. Append this library to
the project's lakefile.toml if absent.

```toml
[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
weakLeanArgs = ["-DElab.async=false", "-j1"]
```

From the package directory set OMA_FC to that project and run the following
with the pinned Lean toolchain on PATH. The lake build step prepares the
dependencies that were already compiled for the recorded replay.

```bash
src="$PWD/formal"
test -d "$src" || src="$(cd ../../problems/erdos263 && pwd)"
(
  set -e
  cd "${OMA_FC:?set OMA_FC to the prepared project}"
  lake exe cache get
  lake build OMAReductions.R_Erdos263_erdos_263_parts_i_R4_H1_R1
  bash "$src/check-series.sh"
)
python3 "$src/test_two_lines.py"
z3 "$src/crossing.smt2"
```

The script compiles four local modules sequentially. Compare the ten printed
axiom lists with `verification.json`. The two independent finite checks
expect three passing Python tests and Z3 answers unsat, unsat, unsat, sat.
