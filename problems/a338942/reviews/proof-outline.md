# Proof outline

The model contains 205 initial terms followed by blocks of 16 terms, each
100 times the previous block. Kernel certificates establish the finite initial
transitions, minimality and distinctness. The infinite part is symbolic.

For a current block term a and proposed successor b, 3b ≤ 10a. Any smaller
candidate c therefore has 3c < 10a. An occurrence of a in such a number must
end at its last digit, so 3c = p*10^digits(a)+a with p < 10. Because
100^k is 1 modulo 3, the candidates at every scale reduce to a finite base
check. Every smaller valid candidate is already used in the same block.

The only blocked smaller candidates are 55 before the transition 65→155,
65 before 195→650, 650 before 950→1650 and 550 before 1650→5500.
All other transitions have no smaller valid candidate. Scales are disjoint:
the largest seed 1650 is less than 100 times the smallest seed 55.
The initial terms are separated from the first two scales by a kernel check;
all later scales exceed the initial maximum 8798.

These facts prove the model obeys the actual greedy rule. Strong induction
using minimality in both directions makes every greedy sequence equal to the
model. The recurrence follows for zero-based n ≥ 221.

The initial minimality certificate bounds its leading decimal part by the
actual next term, instead of enumerating all 100 possibilities. This reduces
the finite search substantially. Narrow imports keep the full checked proof
at 3.60 GB peak RSS. Merging four certificates was assessed in an uncompiled
scratch variant: 12,215 versus 12,400 counted characters. The small saving
was not adopted; it does not prevent a future shorter proof.
