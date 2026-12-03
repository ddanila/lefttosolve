# A337020 screening

The [OEIS claim](https://oeis.org/A337020) gives the maximum number of unit-area circles in square containers of integer area 40 through 70. The constructive half of the merged reduction already has a [Lean proof upstream](https://github.com/lefttosolve2/open-math-agents/commit/64e8fa8c35). The remaining half is a set of upper bounds.

For a listed radius (r\) in a unit square, the corresponding square area required for unit-area circles is (1/(\pi r^2)\). Comparing the [Packomania radii](https://packomania.com/csq/) with all 31 targets found that the claimed counts fit and that the listed next-count packings exceed the target areas. The closest case is 45 circles at area 57. The listed radius requires approximately 57.002124. This comparison checks the published configurations, whose radii are numerical.

With the centers scaled to unit minimum separation, the available side length at area (n\) is (L=\sqrt{\pi n}/2-1\). [Oler's inequality](https://doi.org/10.4153/CMB-1961-018-7) gives an upper bound of (\lfloor 2L^2/\sqrt{3}+2L+1\rfloor\), which exceeds the conjectured maximum by three to five circles at every target. At area 57 it gives 49. No certificate for the sharper upper bounds was identified.
