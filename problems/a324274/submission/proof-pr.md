Proves the infinite-walk conjecture in [OEIS A324274](https://oeis.org/A324274).

Every walk reaches a first turn after a finite descent. Lean checks the edge and corner cases and classifies the five possible visit histories at a top-edge turn. The top-edge walks all stop, including the case that detours into row 2. The one infinite trajectory advances along the top row in blocks of four moves, starting at square 2.

The official checker accepted the proof and its axiom audit.
