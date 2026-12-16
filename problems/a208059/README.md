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

## Timing the zero test in a hypothetical infinite orbit

The following argument is on paper. In any zero-free orbit let P be
the peak magnitude of a run of one sign and Q the next peak. As the
run index increases,

$$
Q\sim 2P\log_{10}P.
$$

Moreover the digit that crosses zero comes from approximately the
$P/(4.5\log_{10}P)$-th term of this run, well before its peak.
Here a crossing means passing from one strict sign to the other.
For a finite orbit the same prefix test below can detect an exact zero.

### Bookkeeping

Every run is finite. The queue at entry has at most a finite suffix
of the previous sign followed by the entry word. Once that suffix
is consumed, every complete word contributes at least one unit of
decrease until the sign changes or zero occurs. There is always a next
digit because each step appends a nonempty word.

Write D for the run length in terms, W for the number of digits they
write and S for the sum of those digits in absolute value. Let A be the
number of steps consuming the previous sign's suffix, including zeros.
The remaining B = D − A steps consume this run's own digits, including
the step that ends the run. The peak comes just after A steps. If the
next entry has magnitude e, the B digits have sum P + e. The unconsumed
suffix then adds S − P − e to e. Consequently

$$
P+Q=S,\qquad A_{\rm next}=W-B.
$$

For any run after the first the entry has magnitude at most eight.
The queue then holds the old suffix and one new digit. Its whole
initial block therefore has magnitudes at most P + 8. The verified
H1 block theorem implies that P tends to infinity.

### Digit estimates

Put $h=\log_{10}P$. For every fixed $0<\epsilon<1$, all but
$O(P^{1-\eta})$ integers from 1 through P have both digit length
within $\epsilon h$ of h and digit sum within $\epsilon h$ of 4.5h,
for some $\eta>0$. For length, count the integers below $10^{(1-\epsilon)h}$.
For sum, pad with leading zeros to $m=\lfloor h\rfloor+1$ places and
count among all $10^m$ strings. For a uniform digit X and sufficiently
small fixed positive t, both averages of $\exp(\pm t(X-4.5))$ are
below $\exp(t\epsilon/2)$ since their derivatives at zero vanish.
Multiplying over the m places bounds each tail of size $\epsilon h$
by a fraction at most $\exp(t\epsilon(m/2-h))$, exponentially small in h.

On the climb from at most eight to P, each step changes the magnitude
by at most nine. Thus at least $(P-8)/9$ distinct magnitudes occur.
Already these contribute at least a constant times Ph to S for large P.
The exact identity gives Q > P eventually. In particular for every
sufficiently late run the preceding peak is smaller than the current one.

Now each magnitude occurs only O(h) times in this run. On either
monotone part repetitions are consecutive, and a plateau requires
consecutive zero digits. No nonzero word begins with zero, and every
word consumed here comes from this or the preceding run, of length
at most h + 1 digits per word. Thus the exceptional magnitudes account
for $O(h P^{1-\eta})=o(P/h)$ terms, even allowing repeats.

It follows uniformly for any prefix of at least $cP/h$ terms, for
each fixed c > 0, that the average length is asymptotic to h and the
average digit sum to 4.5h. Indeed, the exceptional fraction tends to zero,
each contribution is O(h), and ε can be taken arbitrarily small.

### Which digit decides the crossing?

Read the absolute digits written by this run from its beginning.
The first prefix with sum at least P ends at digit B. Equality means
a zero, and strict excess gives the magnitude of the next entry.
For fixed $0<\delta<1$, the prefixes of
$\lfloor(1\pm\delta)P/(4.5h)\rfloor$ complete words have masses
asymptotic to $(1\pm\delta)P$. Both prefixes are available by the
peak since the climb has at least $(P-8)/9$ steps. Their lengths
in digits similarly bracket B, so $B\sim P/4.5$.

For the whole run, $W\sim Dh$ and $S\sim4.5Dh$. Since $B\le D$ and
$P=O(D)$, the identities imply $A_{\rm next}\sim Q/4.5$.
Shifting the index gives $D=A+B\sim 2P/4.5$ and hence the stated
peak law. These estimates locate the deciding word only to relative
precision. They do not prove that the deciding digit ever lands
exactly on the required sum.

Run `scripts/capped.sh python3 problems/a208059/runs.py` for direct
replays from 1 through 100 up to zero or 20,000 steps. The script checks
the peak identity at completed successive runs and tests the prefix
criterion whenever the words through the peak suffice. It prints
crossing time, D, P, B, overshoot and prefix availability for start 40.
