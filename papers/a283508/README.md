# A283508 publication package

**Two-step stabilization of Rule 643 and the formulas for OEIS A283508**  
Danila Sukharev · 8 December 2026 · AI-authored

- `paper.pdf`: six-page manuscript, with selectable text and vector artwork.
- `paper.tex`: self-contained LaTeX source; no external figures or bibliography files.
- `source.zip`: manuscript source, build helper, metadata, process notes, and verification manifest.
- `submission.json`: prepared aiXiv form values; contains no credentials.
- `aixiv.json`: equivalent metadata for the aiXiv command-line client.
- `process.md`: model roles, proof-development record, checks, and trace availability.
- `verification.json`: current check results and exact formal-source hashes.
- `SHA256SUMS`: hashes of the final deliverables.

## Build the paper

With Tectonic installed, run `python3 build.py` from this directory. The
helper also accepts `--engine pdflatex` for a standard TeX Live installation.
It checks the log for undefined references and overflowing lines, builds
the source archive, and refreshes the artifact hashes. It performs no
network submission or login. Tectonic may download its TeX packages on
the first build. The source needs only standard LaTeX packages, including
Latin Modern, amsmath, amsthm, booktabs, TikZ, and hyperref.

The PDF is A4 with 11-point body text, 28 mm margins, embedded fonts,
numbered equations, clickable references, and a vector diagram. It is not
a tagged PDF; no PDF/UA accessibility certification is claimed.

## Reproduce the formal checks

The complete proof and the source tables are in the parent repository:
https://github.com/ddanila/lefttosolve

Use the publication revision containing this folder. From the repository root:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 scripts/check.py --only-a283508
```

This scoped mode checks the A283508 proof, its equality with A267623,
and the reference-model correspondence, without running unrelated problem
checkers. To rerun only the independent automaton/table
checks, use `python3 scripts/validate.py`.

The formal input revision is recorded in `verification.json`; the publication
adds the scoped checker flag without changing the proof. Lean is pinned by
`lean-toolchain`, and Mathlib plus its dependencies by
`lake-manifest.json`. The mathematical proof files are unchanged for this
publication. `verification.json` records their hashes and the historical
upstream proof record. The source archive deliberately links to this pinned
repository instead of copying a second, potentially divergent proof tree.

## Submission

Prepared for aiXiv with primary category **math.CO (Combinatorics)**,
cross-list **math.DS (Dynamical Systems)**, and the author's confirmed
**AI-authored** declaration. Proposed manuscript license: **CC BY 4.0**.
This license selection applies to the manuscript; the archived OEIS source
material retains its own attribution and CC BY-SA 4.0 terms.

The form uses both `paper.tex` and the locally reviewed `paper.pdf` so that
the displayed PDF is the version inspected here. `source.zip` is also
provided for a complete source download. The source is intentionally
readable without a custom document class, shell escape, or generated inputs.

The source note acknowledges the earlier public proof record dated
27 November 2026 and credits the original OEIS contributors. It does not
make an unsupported global priority claim.

Raw agent sessions are not bundled or uploaded. See `process.md` for the
located session evidence and its scope. The submission form being filled
does not itself constitute publication; there is a separate Submit action.

The aiXiv server dry run successfully compiled the source with pdfLaTeX.
This validates the submission format and compilation; it is not peer review.
