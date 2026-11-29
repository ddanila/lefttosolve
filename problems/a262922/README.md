# A262922 — ruling out period two

The [OEIS conjecture](https://oeis.org/A262922) concerns eventual
quasi-periodicity for the gcd recurrence with offset R ≥ 4.
[Statement PR #83953](https://github.com/lefttosolve2/open-math-agents/pull/83953)
makes this precise as eventual vanishing of a second difference with
some positive stride. On 2026-11-29 this was the only matching PR and
the platform showed zero live agents. The five settlement files and
Formal Conjectures had no exact result for this sequence or the nearby
gcd recurrences screened. Palomar had no entry for A262922 or A133058,
and a trureturing issue search for A262922 was empty. The literature
search identified the original conjecture and related recurrences.

## Period two is impossible when R ≥ 4

Suppose the even and odd subsequences are eventually affine in their
indices within each parity class. The increment across each step is
then affine in k on that parity, so its sign is eventually constant.
Additions always increase, and divisions always decrease since the
terms are positive. Two additions per pair give quadratic growth.
Two divisions per pair eventually leave the positive integers.
Thus the branches alternate.

If the value immediately after division is a constant c, the value
immediately before a division at n is c + n − 1 + R. Its gcd with n
divides c + R − 1, a nonzero constant. Division cannot then give a
bounded value. Therefore the division output has positive slope.

The quotient of the input and output affine functions at a division
step tends to a finite limit. The quotient is the integer gcd itself,
so it is eventually some constant d ≥ 2. It divides all sufficiently
large indices of the division parity, so d divides 2. Consequently
d = 2 and all division steps must have even index.

Write a(2k+1) = αk + β. Dividing by 2 at 2k+2 and adding 2k+3+R
at 2k+3 gives

```text
α(k+1)+β = (αk+β)/2 + 2k+3+R.
```

Comparing coefficients gives α = 4 and β = 2R−2. Hence the gcd
at the even step is 2 gcd(R−3,k+1). For that gcd to stay at 2,
R−3 must be 1, so R = 4. But division then gives 2k+3 exactly.
At the next step the index is also 2k+3, forcing division, a
contradiction. Eventual period one would imply period two as well.

A numerical screen of R = 4 through 500 and initial values 1 through
84 found no identically zero second difference with stride at most 64 on the
last 256 terms through original index 1600. This is exploratory.
The proof above covers strides 1 and 2 for every positive initial
value. Higher strides remain open.

## Extension to every prime stride

For a putative positive stride T, express each phase as A k + B at
index Tk + j. The additions and divisions are eventually fixed by
phase, since the sign of each affine increment is eventually constant.
At a division, if the quotient has positive slope, the integer gcd
converges and is eventually a constant d ≥ 2. If both input and
quotient are constant, the gcd is constant as well. A constant d
divides both T and j. The remaining possibility is a division with
positive input slope and constant output. Call this a reset. The
input must be proportional to Tk+j. Otherwise its gcd with the
index divides a nonzero fixed determinant and cannot grow.

### Cycles using only additions and resets

If a reset outputs c and j additions follow before the next reset
at index n, the value before that reset is
`j n + c + jR − j(j+1)/2`. Here j ≥ 1, since a reset has positive
input slope. Proportionality forces
`c = f(j) = j((j+1)/2 − R)`, and the next reset outputs j.
Positivity gives j ≥ 2R. The function f is strictly increasing on
that range. Around the finite cycle, each addition count is f of
the next count. A strictly increasing map has no nonconstant finite
cycles, so all the counts are equal and solve f(j) = j. Hence
j = 2R+1. The first step after each reset then has input j, and its
index advances by j+1 between resets. These indices meet zero
modulo j, when the claimed addition would instead divide.
This rules out cycles without a constant-gcd division at every stride.

### Prime stride p with a constant-gcd division

There is exactly one constant-gcd division phase, at index pk, and
its divisor must be p. If there are no resets, all the other p−1
phases add. Writing the output at pk as A k + B and comparing across
one cycle gives

```text
A = p
B = R − p/2 − 1 − 1/(p−1).
```

For odd p > 3, B is not integral. For p = 2 or 3, B = R−3, and
the division condition is gcd(R−3,k) = 1 for every sufficiently
large k. It forces R = 4. The next step then has input and index
both equal to pk+1, so it cannot add.

Now suppose there is at least one reset. Let j additions separate
the previous reset from the division at pk, and let l additions
separate that division from the next reset. These counts satisfy
j+l ≤ p−2. If j = 0, the previous reset outputs the constant input
to the division. This value would have to be p, since
gcd(c,pk) = p for all sufficiently large k forces c = p.
If the previous reset was reached from another reset by additions
alone, it outputs their count, which is less than p. If the cycle
has only one reset, it similarly outputs l, because the division
in this case has constant output. Both contradict c = p.

If j > 0, the value just after the division at pk has slope j in k
and an integer intercept. The positive-slope input to the next reset
at pk+l+1 therefore has slope j+lp and an integer intercept B'.
Proportionality gives `p B' = (j+lp)(l+1)`. Reducing modulo p
requires p to divide j(l+1), impossible since both factors lie
strictly between 0 and p. Thus no prime stride is possible.

The remaining case is composite stride with at least one
constant-gcd division. An exact finite search over phases found
no cycle for strides 2 through 10 and offsets R = 4 through 500.
The search permits both types of division and detects phasewise
coprimality by testing simultaneous roots modulo each prime
dividing the affine determinant. It allows arbitrary affine
intercepts, including eventual cycles reached after a preperiod.

## Extension to every odd stride

Suppose T is odd. Every phase occurs at both index parities infinitely
often. A nonreset division has a constant odd gcd because its divisor
divides T. Therefore every even-index nonreset step must have odd input:
an even input at an even index would give an even gcd. An odd division
preserves the input parity.

If R is odd, an even-index addition flips its odd input to even. If
the following odd step is a nonreset, it preserves parity, whether it
adds the even number n+R or divides by an odd gcd. The step two indices
after the original addition is even and cannot then be a nonreset.
Since every addition phase occurs at even indices, each addition
phase is followed by a reset within two steps.

If R is even, consider an addition phase at an odd index. If the
preceding even step is a nonreset, that step preserves its required
odd input, so the addition has odd input. If the preceding step is a
reset, its output is a phasewise constant. This constant must be odd
because the same addition phase also occurs at even indices.
In either case the odd-index addition flips its odd input to even,
so the next even step must be a reset. Thus for even R every addition
phase immediately precedes a reset.

Consequently an odd-stride cycle without resets could only divide,
which cannot sustain positive values. In a cycle with resets,
consider the steps between two consecutive resets and let n denote
the index of the second one. The first reset gives a positive
constant. Each intervening addition occurs at n−h with 1 ≤ h ≤ 2,
so writes a term n+(R−h) with strictly positive constant part.
Each constant-gcd division scales both the slope and constant part
by a positive factor. The resulting affine input to the second
reset, expressed as a function of n, has strictly positive constant
part. This contradicts the necessary proportionality for a reset.

Thus all odd strides are impossible. The prime-stride argument also
covers the even prime 2. The remaining case consists of even
composite strides with a constant-gcd division.

## Stride four and a bound on reset spacing

In any cycle with resets, consider a pair of consecutive resets.
Writing every intermediate value as an affine function of the
second reset index n starts with a positive constant. Each addition
at n−h adds n+(R−h). Each constant-gcd division scales both
coefficients by the same positive factor. If the two resets were
at most R+1 indices apart then every addition would have h ≤ R,
leaving the constant coefficient positive. A reset requires
proportionality to n. Thus consecutive resets must be at least
R+2 indices apart. In particular, stride four has no resets.

For a reset-free stride-four cycle let a(4k) = A k + B. At phases
1 and 3 only addition is possible. At phase 2 the possibilities
are addition and division by 2. At phase 0 they are addition
and division by 2 or 4. All additions would produce quadratic
growth. The remaining patterns give the following coefficients
by composing the four updates and equating the result to
A(k+1)+B.

| Phase 2 | Phase 0 | A | B |
| --- | --- | ---: | ---: |
| Add | Divide by 2 | 12 | 3R−18 |
| Add | Divide by 4 | 4 | R−10/3 |
| Divide by 2 | Add | 20 | 5R−25 |
| Divide by 2 | Divide by 2 | 4 | R−3 |
| Divide by 2 | Divide by 4 | 12/7 | — |

The second and fifth rows require a nonintegral coefficient.
The first row makes a(4k) divisible by 3. For arbitrarily large
multiples of 3 among k, the phase-0 input 2a(4k) and the index 4k
are both divisible by 6, contradicting gcd 2. In the third row,
phase 1 has input 20k+5R−25, divisible by 5. The index 4k+1 is
also divisible by 5 when k ≡ 1 mod 5, contradicting addition.
In the fourth row, the phase-0 condition requires
gcd(4k+R−3,2k) = 1 eventually. Any prime factor of R−3 would
violate this at its multiples k. Thus R = 4, giving a(4k) = 4k+1,
which makes the phase-1 addition impossible.

This rules out stride four for every R ≥ 4.

## Stride six

The reset-spacing bound permits a reset only at R = 4, with exactly
one reset phase. Let n be its index. The preceding reset at n−6
outputs a positive constant c. The only addition that can reduce
the constant coefficient relative to n is the first step, at n−5,
which adds n−1. Thus the first step must add and c must equal 1.
All steps from n−3 to n−1 must divide because their additions
have strictly positive constant coefficients.

The input to the second step at n−4 is n. A division there would
have constant gcd larger than 1 dividing 4 and the stride 6,
so it would be 2. But as n advances by 6, even n takes both
residues 0 and 2 modulo 4, and gcd(n,n−4) cannot stay 2.
The second step therefore adds, requiring odd n and outputting 2n.
The three remaining constant-gcd divisions require all three
indices n−3, n−2, n−1 to be noncoprime to 6. For odd n this
forces n ≡ 5 mod 6. The division at n−3 must then be by 2,
leaving n. But gcd(n,n−2) = 1, so the next step cannot divide.

For the reset-free case, represent phases 1 through 6 by the
tuple of divisors, using 1 for addition. Each divisor divides the
gcd of its phase and 6. Compose the six affine updates starting
from a(6k) = A k + B, and equate the result to A(k+1)+B.
Rejecting the all-addition pattern and the nonintegral slopes
leaves the following finite list.

| Tuple | A | B |
| --- | ---: | ---: |
| 111112 | 30 | 5R−45 |
| 111113 | 15 | (5R−30)/2 |
| 111116 | 6 | R−21/5 |
| 111211 | 42 | 7R−56 |
| 111212 | 10 | (5R−24)/3 |
| 111213 | 6 | R−4 |
| 113111 | 33 | (11R−51)/2 |
| 113113 | 6 | R−3 |
| 121111 | 54 | 9R−71 |
| 121112 | 14 | (7R−31)/3 |
| 121211 | 22 | (11R−37)/3 |
| 121212 | 6 | R−3 |

If the final step divides by d, then gcd(Ak+B,6k/d) must
eventually be 1, forcing B = ±1. This eliminates 111112,
111113, 111116 and 111212. It forces R = 5 for 111213 and
R = 4 for 113113 and 121212. In all three cases phase 1 has
input equal to its index, so cannot add. For 121112 the condition
forces R = 4 and B = −1. At phase 2, the input is 20k+4 and
the index is 6k+2. Both are divisible by 4 when k is odd, so
their gcd cannot stay 2.

Of the four patterns ending in addition, 111211, 113111 and
121111 fail modulo 7 at phases 1, 5 and 5 respectively. In
each specified phase the input is identically zero modulo 7
where it is integral, and the index also hits zero modulo 7.
For 121211, the integrality of B gives R ≡ 2 mod 3. At the
phase-2 division the gcd after removing the required factor 2
is gcd(14k+(7R−17)/3,3k+1), which must stay 1. The determinant
is 31−7R, nonzero modulo 3. If it has any prime factor, the
two affine arguments have a common root modulo that prime,
contradicting gcd 1. Therefore 31−7R must be ±1, impossible
for integer R. This excludes stride six.

## Stride eight

The script `short_strides.py` generates the affine candidates with exact
rational arithmetic. In the reset-free case it composes the branch
pattern over one stride, solves for the starting slope and intercept,
and imposes the phase-0 coprimality condition B = ±1 whenever that
phase divides. As above, a tuple entry of 1 denotes addition.

For the five patterns whose last phase adds, the table gives an
addition phase and the determinant of its affine input with its
index 8k+j. The determinant convention is slope times j minus
eight times the intercept.

| Tuple | Phase j | Determinant |
| --- | ---: | ---: |
| 11111211 | 7 | 56(13−R) |
| 11121111 | 5 | 56(13−R) |
| 12111111 | 3 | 56(13−R) |
| 12111211 | 1 | 40(6−R) |
| 12141111 | 1 | 40(4−R) |

If the determinant is nonzero, its fixed odd prime factor
(7 or 5) gives a common root modulo that prime, since the
index slope 8 is invertible there. If the determinant is zero,
the input has positive slope and is proportional to the index,
so its gcd grows. Neither case permits addition.

The remaining reset-free candidates are 11111214 with R = 4 or
6 and 12121212 with R = 4. In the R = 6 case and in 12121212,
the phase-1 input equals its index, contradicting addition.
For 11111214 with R = 4 the phase-1 output is 16k+4, so the
phase-2 input and index are both even, also contradicting addition.

By the reset-spacing bound, a stride-eight cycle with resets has
exactly one reset phase and 4 ≤ R ≤ 6. Let n be its index. After the
previous reset, the value starts at a positive constant c. For each
possible pattern in the seven intervening steps, compose the affine
updates in n. The resulting input to the next reset is
`S n + W c + S R − H`, where S is the total surviving weight of
additions, W is the weight of the initial constant and H is the
weighted sum of the distances of the additions from n. Reset
requires S > 0 and W c + S R − H = 0. When this holds, the reset
outputs the numerator of S in lowest terms, so that numerator
must equal c. These are the exact conditions checked in
`reset_candidates`. All seven surviving patterns have R = 4,
c = 3 and first step addition. At that step the index advances
by 8 each cycle, so it is divisible by 3 infinitely often.
Those occurrences cannot add with input 3.

This excludes stride eight for every R ≥ 4.

## Stride ten

Run `python3 short_strides.py` to reproduce the exact candidate
enumeration and exclusions. The same affine closure equations used
for stride eight apply at stride ten. The reset-spacing bound allows
at most one reset and restricts a cycle with a reset to 4 ≤ R ≤ 8.

There are ten reset-free candidates after imposing integral slopes
and the phase-0 condition. Three have a nonintegral intercept for
every integer R. Four fail because at a designated addition phase
the determinant is divisible by 11 for every R. The phase index has
slope 10, so a nonzero determinant yields an infinite congruence
class of collisions modulo 11. A zero determinant gives a
positive-slope input proportional to the index, which also fails
the addition condition. The last three candidates have fixed R
and fail an individual gcd check.

The one-reset equations leave 30 candidates. Each fails a gcd
check in an intervening phase. For a phase with integral affine
coefficients, a gcd mismatch at one cycle k persists as a mismatch
on an infinite congruence class. If the required gcd d does not
divide one argument, take k modulo d. Otherwise the observed gcd
g is a proper multiple of d, and taking k modulo g preserves the
excess factor. Thus the script's finite witness search certifies
each exclusion for eventual behavior. It would flag an unresolved
candidate if the witness search found no failure.

This excludes stride ten for every R ≥ 4. Even strides of twelve
or more remain open.
