# A219960 and quadratic recurrences

For [White’s ceiling iteration](https://oeis.org/A219960), let x be the current value, c = ⌈√x⌉ and d = c² − x. The next value is cd. Write c′ and d′ for its root and deficit, so cd + d′ = (c′)².

## Boundedness theorem

[Trace.lean](Trace.lean) proves `CeilingTrace.orbit_obstruction`. Fix any positive period p and positive integer T. Sample the roots and deficits every p steps from each starting phase. Suppose that for each sampled sequence the successive differences u satisfy

    u(j+2) = T u(j+1) + u(j).

Then the roots repeat with period p and the entire orbit is bounded. The bound is the sum of the first p squared roots. This also rules out escape when the recurrence starts only after a finite prefix, by applying the theorem to the tail and taking a maximum with the prefix. The characteristic polynomial has constant term −1, so this covers growth models built from a quadratic unit of norm −1 and its conjugate, with a constant offset per phase.

### Why the recurrence forces periodicity

For one phase write x, y, z, w for the sampled c, d, c′, d′. Put

    Aᵢ = Δxᵢ Δyᵢ − (Δzᵢ)²
    Bᵢ = Δxᵢ Δyᵢ₊₁ + Δxᵢ₊₁ Δyᵢ − 2 Δzᵢ Δzᵢ₊₁.

Applying the recurrence for differences to xy + w = z² gives
2Aᵢ + (T+1)Bᵢ + T(T+1)Aᵢ₊₁ = 0. The next two equations, expressed in the same three unknowns, give a linear system of determinant −2T³(T²+3). Lean checks the elimination directly. In particular A₁, A₂ and B₁ vanish, forcing (Δx₁ Δz₂ − Δx₂ Δz₁)² = 0.

Write a and b for the phase-zero differences at indices 1 and 2. If b is nonzero, no first difference at index 1 can vanish along the cycle, since A₁ would propagate that zero forward to b. Thus proportionality around the cycle gives b² = a(a+Tb). After sign changes and possibly swapping the variables we would have a positive solution. But then 0 < b−Ta < a < b and (b−Ta,a) is a smaller solution. So b vanishes. Shifting the start and running the recurrence backwards gives equality of the roots p steps apart.

## Finite search

[trace.cpp](trace.cpp) tests both signs of the norm. It checks seeds 1 through 10,000,000, periods 1 through 16 and up to 96 roots per seed, stopping at zero. For the first phase it requires three strictly increasing positive increments and infers the trace by exact division. It then tests the same recurrence at every intervening time. No root exceeded the safety cutoff. Of 2,968 initial matches, 1,559 survived a full block of p comparisons and none survived two full blocks. These counts include both signs and count seed, period and sign combinations.

Run from the repository root with `scripts/capped.sh bash -c 'c++ -O3 -std=c++17 problems/a219960/trace.cpp -o .oma/trace219 && .oma/trace219'`. The search is independent of the Lean proof. Lean 4.33.1 checked the file with warnings as errors and reported only propext, Classical.choice and Quot.sound.

## Remaining issue

Arbitrary orbits need not be assumed to have these phase recurrences. The norm +1 case also escapes the linear argument since products of conjugate modes are constant and disappear upon differencing. The general conjecture remains open.
