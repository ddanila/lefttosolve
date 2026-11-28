Prove A338942: greedy decimal-substring recurrence

Prove existence of the greedy sequence and the recurrence for every sequence
satisfying its definition. A kernel-checked initial segment joins a 16-term
block model scaled by powers of 100. A decimal occurrence bound reduces
minimality at every scale to finite base certificates; uniqueness connects
the model to the statement.

The exact local target passes the official checker with only propext,
Classical.choice and Quot.sound. Measured locally: 16.77 seconds, 3.60 GB peak
RSS; 18,228 bytes and 12,400 counted characters. Independent generation
matches all 270 archived OEIS terms and verifies the recurrence through term
1,000. These finite checks supplement the unbounded Lean proof.

Before using this draft, rerun against the exact merged statement and update
these measurements if the proof or dependency pin changes.
