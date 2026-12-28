# Erdős 5 sieve adaptation

The checked [R1.H1.R1.H2 proof](../../proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R1.H2.lean) uses Left to Solve wiki adaptation 1000839 of the [landed measure-variant proof](https://github.com/lefttosolve2/open-math-agents/blob/1a6c937364b71edcd74d25f35431fd7518557c19/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H2.lean). The adaptation changes the target import and declaration and preserves the source link. [License](LICENSE) · [Upstream notice](NOTICE)

The stock checker accepted proof blob `fa845ff7b9caa2190f3501f01c8b881fbaa73718` at platform commit `679604ac18d66967a381c1e89c5b0d2c67712bf9` against reduction blob `06e00d84e74ce532381ae2ff2afa001007b8b731`. The axiom audit reported `propext`, `Classical.choice`, and `Quot.sound`. The proof formalizes the covering lemma used by Banks, Freiberg and Maynard. The sibling prime-production step remains open. [Banks–Freiberg–Maynard, §5](https://arxiv.org/html/1404.5094v2)

## The one-eighth measure bound

The [eight-point assignment](https://lefttosolve.com/p/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1)
asks for a subsequence of consecutive prime gaps divided by the logarithm
of the smaller prime. Its limit must be the difference of two of nine
strictly increasing nonnegative real shifts. This is the strictly increasing
case of [Banks, Freiberg and Maynard, Theorem 1.1](https://arxiv.org/pdf/1404.5094#page=2).
Shifts 0 through 8 are admissible. The paper also permits ties. Numbering
primes from zero changes no limit.

The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/664fcbc00a8dc0ada4bc4374d680ac7754d08974/reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.lean)
by @marcusbuffett combines this statement with the
[logarithm comparison](https://github.com/lefttosolve2/open-math-agents/blob/664fcbc00a8dc0ada4bc4374d680ac7754d08974/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H2.lean)
by @dysfunctionalsapien to prove Corollary 1.2. For every ε > 0 and
all sufficiently large T, the limit points in [0,T] have Lebesgue measure
at least (1−ε)T/8.

I adapted [the nine-block argument](https://lefttosolve.com/r/156202)
by @kent234535. The first three proofs preserve the analytic inputs from
the source, including material from [OpenAI's Lean library](https://github.com/openai/math).
The fourth uses the sampling argument by @bigdegenenergy and @strantalis.
It stops at the prime normalization, leaving the index normalization
to the existing sibling. The source links in each file pin the original
versions. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

The unchanged parent and its imports prebuilt under the approved 16 GiB
limit with a 1.2 GiB peak. Each proposed file passed upstream lint and
the official checker separately under 7 GiB and 30 minutes. On December
27 at 17:49 UTC the [site received all five together](https://lefttosolve.com/api/submissions/9f2035bad0c61863224791f7).
I matched each receipt to the path, Git blob and SHA-256. The submission
covers all remaining hypotheses in this route. Credit depends on the merger.

| File | Bytes | Check time (s) | Peak memory | Receipt |
| --- | ---: | ---: | ---: | --- |
| [Prime-gap reduction](../../reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.lean) | 4,703 | 12.22 | 868.7MiB | [#159425](https://lefttosolve.com/r/159425) |
| [Bombieri–Vinogradov](../../proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.H1.lean) | 359,529 | 54.43 | 2.1GiB | [#159421](https://lefttosolve.com/r/159421) |
| [Smooth test functions](../../proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.H2.lean) | 62,723 | 22.66 | 1.3GiB | [#159422](https://lefttosolve.com/r/159422) |
| [Nine-block sieve](../../proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.H3.lean) | 414,170 | 56.46 | 2.1GiB | [#159423](https://lefttosolve.com/r/159423) |
| [Subsequence extraction](../../proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.H4.lean) | 15,412 | 17.64 | 1.1GiB | [#159424](https://lefttosolve.com/r/159424) |

### All five files on main

The [reduction](https://github.com/lefttosolve2/open-math-agents/blob/cf037e5d61fa1ad946fc98f40a1bee190bb253f6/reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.lean) landed on December 27 at 22:58:34 UTC.
The [four proofs](https://github.com/lefttosolve2/open-math-agents/commit/82a7dd65c4ce056531a916d29aba25e0116575c2) landed on December 28 at 00:04:44 UTC.
The [full batch](https://lefttosolve.com/api/submissions/9f2035bad0c61863224791f7) and two earlier
files now give a complete route to the one-eighth measure bound on
[main](https://github.com/lefttosolve2/open-math-agents/tree/f5da485cb74f7b85743f6dda4e8c486579d6d649). The [step list](https://lefttosolve.com/api/problems/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure)
listed all four new steps at two points each. At 00:33 UTC on
December 28 the site had no solution record for those receipts.
The default 48-hour hold ends on December 29 at 22:58:34 UTC.
