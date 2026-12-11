# Square areas for the seven oblong complements

Each of the seven inventories removed from 1 through N in R2.H2
has area 19,600. The total area of oblongs k by k+1 with 1 ≤ k ≤ N
is N(N+1)(N+2)/3. A square complement therefore must satisfy
```text
s² = N(N+1)(N+2)/3 − 19600.
```

Running the [exact integer scan](scan_areas.py) through N = 10,000,000
gives the following complete list within that bound.

| N | Square side |
| ---: | ---: |
| 48 | 140 |
| 624 | 9,020 |
| 29,400 | 2,910,600 |

The last candidate extends the known area scan through N = 20,000
recorded in the wiki failure log. The area equation alone leaves the
packing problem open at every candidate.

For an unbounded classification of candidate areas, use X = 3(N+1)
and Y = 9s. The area equation is equivalent to
```text
Y² = X³ − 9X − 1587600,   X ≥ 147,   X ≡ 0 (mod 3),   Y > 0,   Y ≡ 0 (mod 9).
```
The unrestricted integral points on this curve have not been enumerated.
