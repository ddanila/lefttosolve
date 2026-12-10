# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## Leads to screen

Each lead needs the six screens before it can move up. For a scheduled follow-up, write “Next check at YYYY-MM-DD HH:MM UTC.” Add “Next check via GitHub.” if an API read is required.

| Problem | Claim | Known so far |
| --- | --- | --- |

| A107926 R1.H1 | Congruence rule for prime pairs with smaller prime at least five. | Native Git at `3f37fb8559` verified statement `7b578d93d8`, parent `6e6c7068b8` and an absent proof. The hash-verified input and checker snapshot is in `.oma/0411-checker`, with checker blob `84414348e0` recorded in the manifest. The public queue was clear, and the desk granted the exact lease. All 8,054 eligible pairs with center at most 500 passed a numerical check. For residues modulo three, neither prime can vanish, so the two residues force the stated equivalence. All-state PR search remains due. Next check via GitHub. Next check at 2026-12-10 04:17:22 UTC. [OEIS](https://oeis.org/A107926). |
| A224908 R1.H1 | Every prime p from 7 to 25,000 has a smaller prime q with p + q + 1 prime. | Native snapshot `595983390d` verified and saved prerequisite `f84bd3c5c9`, with no proof. An independent exact sieve verified all 2,759 p. The least q never exceeds 137. The reduction mentions an existing checked proof, so query all PR states and the exact desk before formalizing. [OEIS](https://oeis.org/A224908). |
| A002121 R1.H1 | The recurrence value at index 303 is negative. | Native snapshot `595983390d` verified and saved statement `041521c715` and prerequisite `577f612383`, with no proof. Exact integer convolution reproduced −92,116,085,548,584,644,050. The pinned statement uses an executable table recurrence, so try direct kernel evaluation first. Competition remains to be checked. [OEIS](https://oeis.org/A002121). |

| A192789 R1.H1 | Erdős–Straus decomposition for primes outside the class 1 modulo 12. | Native snapshot `d1c4fd3f61` has prerequisite `bad922935b` and no proof, and the exact site queue was clear. Use `(1,2,2)` for p=2, split 3/p using a=(p+1)/3 when p≡2 mod 3 and add 1/p, or split the second term in 4/p=1/a+1/(pa) with a=(p+1)/4 when p≡3 mod 4. All 1,707 eligible primes below 20,000 passed exact rational checks. Next check via GitHub. Next check at 2026-12-10 04:18 UTC. [OEIS](https://oeis.org/A192789). |


## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.
