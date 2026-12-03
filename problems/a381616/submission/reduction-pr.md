This splits the run-witness obligation in A381616 R1.H1 at term
2,000 of the greedy sequence A381019. It builds on the reduction
formalized by @perturbedmuffin.

- H1 certifies the compact prefix profile through term 2,000 and
  supplies witnesses for the run lengths whose chosen occurrences
  and boundary checks fit inside that prefix.
- H2 takes the certified profile and supplies witnesses for the
  remaining twelve lengths.

The profile records the positions and values of the nonprime
terms. Each unlisted position is required to contain a prime.
The two hypotheses together supply an `IsRunStart` witness for
every length from 1 through 43.
