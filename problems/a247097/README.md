# A247097 finite prime-shift obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140445)
asks in H1 for a positive shift making both consecutive primes prime again
for each index from 2 to 3,000. An independent Eratosthenes sieve verified
all 2,999 shifts in the [OEIS b-file](https://oeis.org/A247097/b247097.txt).
The maximum listed shift is 498, and the largest shifted endpoint in the
checked range is 27,701.

A prior submission reports an official checker pass against the same
reduction. GitHub lists it as closed and unmerged, and the H1 proof file
was absent from upstream main at the screen. The project skips targets with
an existing Lean proof. The unrestricted H2 remains open.
[Prior submission](https://github.com/lefttosolve2/open-math-agents/pull/159510)
