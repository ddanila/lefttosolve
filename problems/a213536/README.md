# A213536 gcd walks and the odd part of the period

For the period-walk leaf, the starting value is odd and the increment
at step (i) is (gcd(i+c_i,T,v_i)), with (c_i=6) for odd (i)
and (c_i=2) otherwise. Write (T=2^s u), with (u) odd and (sge1).

The value (v_i) has parity opposite to (i). Initially this holds
because (v_0) is odd. If it holds at (i), then (i+c_i) and (v_i)
have opposite parity, so the increment is odd and the parity relation
persists. The increment is therefore exactly (gcd(i+c_i,u,v_i))
and the transition rule repeats every (2u) steps.

The displacement over one such block depends only on the odd starting
residue modulo (2u). Adding a multiple of (2u) to the starting
value adds the same multiple at each subsequent step, since it
preserves the residue modulo (u). Every block starts at odd parity.
If all base-block displacements are at most (26(2u)/15), summing
over the (2^{s-1}) blocks bounds the full displacement by (26T/15),
strictly below (2T).

The exact integer replay in [check_odd_parts.py](check_odd_parts.py)
checks all 6,000 starting residues for odd multiples of 15 below 600.
The maximum ratio is (52/30=26/15) at period 30 and start 27.
This excludes every period divisible by 30 whose odd part is below 600,
including walks with composite increments. The unrestricted odd parts
remain open.
