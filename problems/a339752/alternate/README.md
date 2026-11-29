# A339752 alternate statement

[Statement PR #115433](https://github.com/lefttosolve2/open-math-agents/pull/115433)
at head `0548277c26d5b906b8dbd7f01b85cf81e9d5f56d` uses a positional
count and states exact equality with the full list. Its list matches
all 662 b-file entries in order. The independent Python counter in
the parent directory reproduces that same set.

`FastCount.lean` imports the PR's statement as `Rival`. It proves
monotonicity, a lower bound excluding all terms above 20 trillion,
and equivalence of a recursive sum with the statement's finite sum.
The tail bound adds the contributions from the first 13 decimal
places. Each place of weight w contributes at least n/10 minus 2w.

`FastSearch.lean` proves that an interval search returns exactly the
hits for a given digit whenever the fuel covers the interval width.
The compiler verified these two modules against the exact rival head.
The remaining check is to evaluate the finite scan and compare the
sorted, deduplicated output with the target list. The submission
watcher continues to monitor our existing statement.

The first assembled exact-list proof hit the 6 GiB memory limit.
[Competing proof PR #115575](https://github.com/lefttosolve2/open-math-agents/pull/115575)
uses a cutoff of one trillion and separately checks that every
listed term is a hit and every finite scan hit is listed.

The official checker accepted that competing proof against its
statement in 124.98 seconds under a 6 GiB cgroup cap with swap
disabled. The competing proof and both statement PRs remained open
when checked.
