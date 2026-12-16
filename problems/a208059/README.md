# A208059 — peaks in the signed digit trail

[OEIS A208059](https://oeis.org/A208059) asks whether every start
eventually reaches zero. The [reduction](../../reductions/oeis-a208059.R1.lean)
uses blocks beginning at any step t. If L digits are waiting then,
the block includes the values at steps t through t+L.

[H1](../../proofs/oeis-a208059.R1.H1.lean) proves that in a zero-free
orbit both L and the peak absolute value in this block tend to infinity.
This rules out even infinitely many late blocks with uniformly bounded
peaks. It does not assert that individual terms tend to infinity.

* The queue splits into two parts, each of one weak sign. The last
  part has the sign of the current term. A change of sign requires
  consuming a digit with the old sign, so no opposite prefix remains
  when a new part starts.
* If all values in the block have magnitude at most M, each part
  sums in absolute value to at most 2M by subtraction at its endpoints.
  The sum of absolute digits in the whole queue is therefore at most 4M.
* A queue of length at least k retains the next k complete words
  through the next k steps. Each word contributes at least one unit
  of absolute digit sum. The queue length never decreases.
* At k = 37 this forces a peak above 9, increasing the queue length
  again. Lean checks the initial threshold or a zero in at most 100
  steps for starts below 343. Larger starts lose at most nine per step,
  so the first 37 updates each append at least two digits.
* Repeat to reach k = 4M+1. After k further steps every block exceeds M.

H2 remains open. It asks for arbitrarily late blocks with a common
peak bound when the process stops at zero. The difficulty is to force
an exact hit as the process crosses between positive and negative values.
The prior closed PR #125088 proposed a split at 10000. No such finite
stopping-time claim is used here.
