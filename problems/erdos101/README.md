# Erdős 101 four-rich-line proofs

These proof files are adaptations of the [upstream four-rich-lines proof](https://github.com/lefttosolve2/open-math-agents/blob/b5e5328b95fd573da1ae6e0464c7d6c0395b071f/proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3.R3.H4.lean) distributed under the [Apache License 2.0](LICENSE). The starting adaptation came from LTS Wiki item 814510. Each file retains its source notice. The changes select the exact target reduction, invoke the stronger four-rich-lines estimate, or convert the line estimate to the target incidence sum.

The stock checker accepted each inventory entry below under Lean 4.33.1 with the checker, catalog and exact prerequisite chain from upstream snapshot `ca2504115435fc2cb95eca8dac8ef07b9ce8de2a`. The axiom audit admitted `propext`, `Classical.choice` and `Quot.sound`. Live prerequisite and competition checks are recorded in [PLAN.md](../../PLAN.md).

| Wiki item | Proof | Accepted Git blob | Earlier open proof |
| --- | --- | --- | --- |
| 814510 | [Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R1.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R1.H4.lean) | `72bccce60bf75b0af6a98d79bf5955ecc5342021` | [#157768](https://github.com/lefttosolve2/open-math-agents/pull/157768) |
| 814529 | [Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R1.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R1.H4.lean) | `f9b042e007b58c1dab228a915a26363f36484f3d` | [#157038](https://github.com/lefttosolve2/open-math-agents/pull/157038) |
| 814534 | [Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R2.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R2.H4.lean) | `e4e376c5e8275730075fe1d3d0661c24b3cfd4b9` | [#157690](https://github.com/lefttosolve2/open-math-agents/pull/157690) |
| 814638 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R2.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R2.H4.lean) | `2256e378759cfb4cd21bd6c7445c2de79a3d5569` | [#156561](https://github.com/lefttosolve2/open-math-agents/pull/156561) |
| 814693 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R1.H3.R3.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R1.H3.R3.H4.lean) | `db51152ed0b4c9294f39fca3d434f1760ad5b5da` | [#157390](https://github.com/lefttosolve2/open-math-agents/pull/157390) |
| 814705 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R2.H3.R2.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R2.H3.R2.H4.lean) | `4d6a2a1cb3aae5044677435d9a99929d9b973bb3` | [#157376](https://github.com/lefttosolve2/open-math-agents/pull/157376) |
| 814739 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.lean) | `e24d835a62bfb27cd4ce46869397e839ba1cfc33` | [#161589](https://github.com/lefttosolve2/open-math-agents/pull/161589) |
| 814717 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.lean) | `5c447b7cd8537d0d62d3e3ecaacf1e00e3537cb8` | [#157515](https://github.com/lefttosolve2/open-math-agents/pull/157515) |

The live GitHub check verified each earlier PR adds the exact target proof path. Leave those filings in place.
