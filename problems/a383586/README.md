# A finite certificate for large four-vessel totals

The [A383586 conjecture](https://oeis.org/A383586) specifies the last total with each listed four-vessel pouring diameter. This note treats the depth-ten tail.

Use the three fixed vessels `(1871, 3563, 3623)` and put the rest of the total into the fourth vessel. In a three-vessel auxiliary game, a move is either a legal pour between two of the three vessels or an unconditional doubling of one of them. The [exact verifier](check_tail.py) checks that the fixed triple remains positive after every auxiliary word of length at most ten, using sorted triples and memoized remaining depths. Sorted triples suffice because the move rules and the target are invariant under relabeling.

Write \(m\) for the initial maximum of the fixed triple and \(t\) for its initial sum. After \(k\) moves its maximum is at most \(2^k m\), and its sum is at most \(t+(2^k-1)m\). If the four-vessel total exceeds \(t+(2^{10}-1)m=3{,}715{,}386\), the fourth vessel therefore strictly exceeds every other vessel before each of the first ten moves. It can only act as donor, in which case the corresponding auxiliary move is an unconditional doubling. Its own entry remains positive because it was strictly greater than the amount subtracted. The auxiliary certificate keeps the other three positive. Hence every larger total has a state requiring more than ten moves.

## Lowering the cutoff with two families

The interval computation tracks the legal move paths for both fixed triples, the one above and (2427, 2703, 3316). The entries on a path are affine integer functions of the total. For each prospective move, intersect the current integer interval with the single inequality that the donor has at least as much as the receiver. An identically zero entry marks the whole interval as solvable on that path. Otherwise an affine entry marks at most one integer total. Taking the union over all paths of length at most ten gives exactly the totals at which the selected family is solvable in ten moves.

Run the included C++ verifier with the arguments first and second. It prints the marked totals in increasing order for each family. In the interval from 17,497 to 3,715,386 inclusive, the two lists have 102,620 and 98,920 entries, with 69,207 entries in common. The largest common entry is 469,297. Each total in that interval outside the intersection has a state requiring more than ten moves. The auxiliary certificate for the first family covers all larger totals. Thus every total above 469,297 admits a state requiring more than ten moves.

The 69,207 remaining totals need other witnesses or a different argument. The computations have yet to be formalized.

## Complete checks for depths zero through six

For depth zero, a sum at most three forces a zero coordinate, while every larger sum permits a state with four positive coordinates. For each depth one through six, the auxiliary certificates give cutoffs 43, 69, 315, 676, 2,204, and 7,597, respectively. Below each cutoff the [C++ verifier](check_lower_depths.cpp) independently checks the witnesses from the published table. At the proposed maximum it also enumerates every sorted quadruple, so it checks the upper and lower bounds on the diameter there. For depth six this covers 753,680 quadruples at sum 472.

Compile the verifier with assertions enabled and pass the published table as its only argument. The resulting exact maxima for depths zero through six are 3, 9, 19, 39, 86, 204, and 472. [Published witness table](https://oeis.org/A383586/a383586_1.txt)

## Depth seven and the depth-eight boundary

The auxiliary certificate (155, 184, 190) gives a depth-seven cutoff of 24,659. The same lower-depth verifier checks all 11,555,577 sorted states at 1,180 and a witness for each intervening total through 24,659. Above the end of the published table it tries the two triples (155, 184, 190) and (147, 228, 268) with the remaining total in the fourth vessel. This completes the exact check of 1,180 as the last total with diameter seven.

The [reverse-layer verifier](check_boundary_layers.cpp) checks the diameter at a single total. It starts with the states containing a zero and generates predecessors of each newly reached layer. If the receiver contains an even number 2a after a move, the predecessor replaces that entry with a and adds a to the donor, guaranteeing the original move was legal. Sorted representations quotient out relabeling. A packed visited array records each state at its first reached layer.

The verifier independently confirms the depth-seven boundary. At total 2,876, layer seven reaches 165,577,386 of 166,060,800 states, and layer eight reaches all of them. Thus 2,876 has diameter exactly eight. The witness verification below excludes diameter eight at all larger totals.

## Completion of the depth-eight check

The auxiliary triple (607, 615, 641) gives cutoff 165,318. The lower-depth verifier accepts an optional second argument `8`, which checks the published witnesses directly for all totals from 2,877 to 22,687. In the gap from 22,688 to 165,318 the interval verifier takes the arguments `8-first`, `8-second`, and `8-third`. The intersection of its three exception lists is the singleton 29,984. At that total, the lower-depth verifier checks the additional witness (23, 886, 948, 28,127). Thus every total above 2,876 has a state requiring more than eight moves, completing the depth-eight maximum.

## Depth-nine witness coverage

The auxiliary triple (1135, 1182, 1234) gives cutoff 634,125. The lower-depth verifier's optional argument `9` checks a published witness for each total from 6,881 through 22,687. For the gap from 22,688 through the cutoff, the interval verifier's modes `9-first`, `9-second`, and `9-third` leave 10,673 common exceptions. A positive integer scaling preserves the outcome of every move word, including its legality and whether it reaches zero. Scaling the checked published witnesses covers 7,969 of those exceptions. The [coverage script](check_depth9_cover.py) verifies that the included witness list covers exactly the remaining 2,704 totals. The lower-depth verifier in mode `9-residual` checked each of those witnesses. This rules out diameter nine for every total above 6,880. The [packed boundary verifier](check_packed_boundary.cpp) in mode `9` reached 2,265,106,718 of 2,266,466,552 sorted states after eight moves and all states after nine. Thus 6,880 has diameter exactly nine and is the last total with that diameter. The boundary verifier stores the current and next layers as bitsets to keep peak memory below one GiB.

## Narrowing the depth-ten gap

The lower-depth verifier in mode `10` checks the published witnesses from 17,497 through 22,687. The [coverage script](check_depth10_cover.py) removes those totals and all positive integer multiples of those certified witnesses from the common exceptions of the two depth-ten families. The third interval mode `10-extra` uses fixed entries (1031, 6059, 6144), leaving 43,735 totals and lowering the largest uncovered total to 265,316.

The same packed boundary verifier in mode `10` checks the claimed total 17,496. It ranks 37,224,262,153 sorted states and uses three bitsets for the reached set and consecutive layers. The completed run used a 16 GiB cap. It reached 35,055,851,148 states by depth eight and 37,217,733,468 by depth nine. At depth ten it reached all 37,224,262,153 states, establishing the diameter exactly at this total. The larger uncovered totals are a separate part of the conjecture.

Shifting one entry of a published witness produced new checked witnesses near 22,687. These shifted witnesses suggested four more affine families with three fixed entries. The interval modes `10-near-a` through `10-near-d` verify these families exactly on the remaining ranges. Pass their outputs in that order after the first three lists to the coverage script. The successive residual counts are 16,202, 12,631, 12,065, and 10,485. The largest uncovered total is now 108,136.

Scaling witnesses already supplied by those families removes another 126 totals. Six further interval modes, `10-follow-a` through `10-follow-f`, use triples taken from checked shifts of published witnesses. Add their outputs after the four near lists. The remaining set has 7,365 totals and its largest member is 66,376.

Three more shifted witness families, `10-front-a` through `10-front-c`, reduce the residual counts to 7,294, 6,777, and 6,773. Pass their outputs after the six follow lists. A further pass of integer scaling removes two totals, leaving 6,771 uncovered from 22,688 through 65,528.

Of six fixed triples tested from published even-total witnesses, three reduced the gap. Pass the outputs from modes `10-even-a` through `10-even-c` after the three front lists. The successive residual counts are 6,751, 6,721, and 6,664. The largest uncovered total is now 64,640.

The smallest residual total is 22,688. A targeted search used each published witness at totals 22,500 through 22,687. For each of its six pairs of coordinates, it added `d` to the first coordinate and `22,688 − S − d` to the second, where `S` is the published total and `d` ranges from `−12` through `22,688 − S + 12`. It discarded nonpositive coordinates. The exact forward search found an empty vessel within ten moves for all 134,769 candidates tested, including repetitions. Resolving this total requires a witness outside those shifts or an upper bound covering all states at that total.

An independent affine check fixed two entries and ranged over every positive split of the remainder at total 22,688. The pairs `(1031, 6059)`, `(328, 2035)`, and `(3881, 4229)` gave 7,799, 10,162, and 7,289 unordered splits respectively. In all 25,250 pair-and-split cases, at least one path reaches an empty vessel in at most ten moves.

At total 17,496, the published state `(4079, 4242, 4259, 4916)` requires exactly ten moves. Compile the lower-depth verifier with assertions enabled and run it with the sole argument `10-boundary-witness` to reproduce this individual check. The independent forward search rejected every path of length at most nine. One shortest path, sorting the four entries after each move, is

```text
4079 4242 4259 4916
163 4259 4916 8158
326 4096 4916 8158
652 3770 4916 8158
1304 3770 4264 8158
2466 2608 4264 8158
2608 4264 4932 5692
3084 4264 4932 5216
2132 4264 4932 6168
2800 4264 4264 6168
0 2800 6168 8528
```

This independently verifies the lower bound of ten at the claimed boundary. The completed packed run supplies the matching upper bound over all sorted states.

## Exhaustive test at 22,688

Mode `22688` of the packed verifier checks 81,154,619,295 sorted states. The two bit arrays use about 18.90 GiB, plus the offset table. Each state is marked unseen, previously expanded, in the current layer, or discovered for the next layer. Discoveries are never expanded until the next iteration. If states remain unreached after ten layers, the program prints one as a witness. If all states are reached for the first time at depth ten, this total refutes the proposed maximum of 17,496.

The targeted search subsequently found `(31, 297, 7455, 14905)` at total 22,688. The forward verifier confirmed that it requires more than ten moves. It also checked witnesses at 22,690 and 22,692, leaving 22,694 as the first uncovered total at this checkpoint.

The completed run reached 81,094,882,404 states by depth nine and
81,154,618,641 by depth ten, leaving 654 states unreached. It printed
`(1, 1069, 8628, 12990)` as one of them. The independent forward search
also found that this state requires more than ten moves.

Mode `7` reproduced the earlier boundary result at 1,180 with the same two-bit representation.

At total 50,020, the state `(29, 13626, 15793, 20572)` requires exactly eleven moves. An independent forward search tried all six vessel pairs at each step, sorting after each move and memoizing by state and remaining depth. It found no path of length at most ten and returned this path at depth eleven.

```text
29 13626 15793 20572
58 13597 15793 20572
116 13539 15793 20572
232 13539 15793 20456
464 13307 15793 20456
928 12843 15793 20456
928 7613 15793 25686
928 8180 15226 25686
928 8180 10460 30452
928 8180 19992 20920
1856 8180 19992 19992
0 1856 8180 39984
```

This gives a lower bound of 50,020 for the largest total admitting a state that requires more than ten moves.

The same independent search verified a larger total, 55,696. The state
`(5, 586, 17687, 37418)` also requires exactly eleven moves. A shortest path is

```text
5 586 17687 37418
10 581 17687 37418
20 571 17687 37418
40 551 17687 37418
80 511 17687 37418
80 1022 17176 37418
80 2044 17176 36396
80 4088 17176 34352
80 8176 13088 34352
80 13088 16352 26176
80 3264 26176 26176
0 80 3264 52352
```

The bounded search found witnesses for 74 of the 160 residual totals at or
above 50,020. Run `check_lower_depths` with `depth10_witnesses.txt 10-residual`
and assertions enabled to verify that each listed state requires more than ten
moves. The verified totals include 64,640 and leave 6,590 totals uncovered by
the combined certificates. The other 86 searches give no upper bound.

After verifying the witness file, rerun the coverage script with the same
19 interval lists and add `--verified-witnesses depth10_witnesses.txt`.
The largest remaining uncovered total is 58,448.

The interval modes `10-high-0` through `10-high-11` use triples from the
verified residual witnesses. Generate one exception list per mode and pass the
12 lists in numerical order with `--high-families`, alongside
`--verified-witnesses` and the original 19 exception lists. This removes
another 363 totals, leaving 6,227 uncovered, all at most 58,448.

To regenerate the depth-ten exception lists and verify the current
checkpoint, run this Bash block from this directory. The two verifiers
check the individual witness states and then compute the residual totals.

```bash
(
  set -e
  build=$(mktemp -d)
  g++ -O3 -std=c++17 check_intervals.cpp -o "$build/check_intervals"
  g++ -O3 -std=c++17 check_lower_depths.cpp -o "$build/check_lower_depths"
  "$build/check_lower_depths" depth10_witnesses.txt 10-residual

  modes=(first second 10-extra 10-near-{a,b,c,d} 10-follow-{a,b,c,d,e,f}
         10-front-{a,b,c} 10-even-{a,b,c})
  exceptions=()
  high_families=()
  for mode in "${modes[@]}"; do
    "$build/check_intervals" "$mode" > "$build/$mode.txt"
    exceptions+=("$build/$mode.txt")
  done
  for i in {0..11}; do
    "$build/check_intervals" "10-high-$i" > "$build/10-high-$i.txt"
    high_families+=("$build/10-high-$i.txt")
  done
  python3 check_depth10_cover.py "${exceptions[@]}" \
    --verified-witnesses depth10_witnesses.txt \
    --high-families "${high_families[@]}"
)
```

A bounded search of the 160 smallest totals still uncovered found one
additional witness at 22,867. The state `(23, 3677, 5601, 13566)` requires
exactly eleven moves, as checked by a separate forward search at depths ten
and eleven. The witness file now has 75 rows. With that file, the coverage
script leaves 6,589 totals before the 12 high family lists and 6,226 after them.

The four triples from the witness at 22,867 give one additional residual
witness, `(23, 3677, 5601, 16278)` at total 25,579. The forward verifier
confirms that it requires more than ten moves. The file now has 76 rows
and the combined coverage leaves 6,225 totals.

Changing one entry of the witness at 25,579 gave 2,379 positive candidate
states among uncovered totals within 512. The only new witness was
`(23, 3961, 5601, 16278)` at 25,863. The 77 checked rows and all interval
lists now leave 6,224 uncovered totals.

Single-entry shifts within 512 of all 77 witnesses gave 6,686 distinct
positive candidate states at uncovered totals. The verifier found one
additional witness, `(53, 648, 21295, 30148)` at 52,144, leaving 6,223
uncovered totals.

Two-entry shifts of the 78 witnesses gave 95,416 distinct positive
candidate states within 256 of their source totals. The verifier found
21 witnesses across seven new totals. The file retains one per total.
The combined coverage now leaves 6,216 totals.

Wider two-entry shifts around the seven new states checked 4,463
distinct positive candidates. They yielded 18 witnesses across four
additional totals, 51,568, 51,692, 54,776, and 55,328. The combined
coverage now leaves 6,212 totals.

Two-entry shifts of the four latest witnesses, within 1,024 of their source
totals, gave 2,541 distinct positive candidates. Eight witnesses covered one
new total, 51,344. The file retains `(31, 4033, 4967, 42313)` for that total.
This leaves 6,211 uncovered totals.

Fixing three entries at a time from the witness at 51,344 yielded 20
additional witnesses. Each has a positive fourth entry and passes the
forward verifier. The combined check now leaves 6,191 uncovered totals.

Single-entry shifts within 512 of those 20 source totals gave 16,684
distinct positive candidates and three new verified witnesses. The 113
recorded witnesses and the interval lists leave 6,188 uncovered totals.

Fixing three entries from each of the latest three witnesses and testing
every positive completion at the uncovered totals gave 19,318 distinct
candidate states. Forward verification covered 42 additional totals.
The 155 recorded witnesses and interval lists leave 6,146 uncovered totals, all at most 57,544.

Testing previously unused fixed triples from the 42 new witnesses gave
203,544 distinct positive candidates and covered another 27 totals.
The 182 recorded witnesses and interval lists leave 6,119 uncovered totals.

The next round tested 210,139 distinct positive completions of previously
unused triples from the 27 latest witnesses. It certified 215 additional
totals. The 397 recorded witnesses and interval lists leave 5,904
uncovered totals, all at most 49,560.

An interim check of unused triples from the 215 latest witnesses certified
45 additional totals. The 442 recorded witnesses and interval lists leave
5,859 uncovered totals, all at most 49,560.

The same search certified another 37 totals. The 479 recorded witnesses
and interval lists leave 5,822 uncovered totals, all at most 49,560.

The next checkpoint added 23 verified totals. The combined checker leaves
5,799 uncovered totals, all at most 49,560.

The completed search tested 1,786,003 distinct candidate states and certified
132 totals, including the earlier checkpoints. Its final 27 witnesses bring
the recorded total to 529 and leave 5,772 uncovered totals, all at most 48,184.

The first checkpoint from the 132-source search added 41 verified totals.
The combined checker leaves 5,731 uncovered totals, all at most 48,184.

The next checkpoint added 65 verified totals and leaves 5,666
uncovered totals, all at most 48,184.

The next checkpoint added 118 verified totals and leaves 5,548
uncovered totals, all at most 48,184.

This checkpoint added 46 verified totals and leaves 5,502
uncovered totals, all at most 48,184.

This checkpoint added 27 verified totals and leaves 5,475
uncovered totals, all at most 48,184.

This checkpoint added 57 verified totals and leaves 5,418
uncovered totals, all at most 48,184.

This checkpoint added 40 verified totals and leaves 5,378
uncovered totals, all at most 48,184.

This checkpoint added 50 verified totals and leaves 5,328
uncovered totals, all at most 48,184.

This checkpoint added 38 verified totals and leaves 5,290
uncovered totals, all at most 48,184.

This checkpoint added 33 verified totals and leaves 5,257
uncovered totals, all at most 48,184.

This checkpoint added 28 verified totals and leaves 5,229
uncovered totals, all at most 48,184.

This checkpoint added 37 verified totals and leaves 5,192
uncovered totals, all at most 48,184.

This checkpoint added 36 verified totals and leaves 5,156
uncovered totals, all at most 48,184.

This checkpoint added 45 verified totals and leaves 5,111
uncovered totals, all at most 48,184.

This checkpoint added 127 verified totals and leaves 4,984
uncovered totals, all at most 34,968.

This checkpoint added 9 verified totals and leaves 4,975
uncovered totals, all at most 34,968.

This checkpoint added 9 verified totals and leaves 4,966
uncovered totals, all at most 34,968.

This checkpoint added 11 verified totals and leaves 4,955
uncovered totals, all at most 34,968.

This checkpoint added 9 verified totals and leaves 4,946
uncovered totals, all at most 34,968.

This checkpoint added 18 verified totals and leaves 4,928
uncovered totals, all at most 34,968.

This checkpoint added 6 verified totals and leaves 4,922
uncovered totals, all at most 34,968.

This checkpoint added 5 verified totals and leaves 4,917
uncovered totals, all at most 34,968.

This checkpoint added 11 verified totals and leaves 4,906
uncovered totals, all at most 34,968.

This checkpoint added 9 verified totals and leaves 4,897
uncovered totals, all at most 34,968.

This checkpoint added 10 verified totals and leaves 4,887
uncovered totals, all at most 34,968.

This checkpoint added 10 verified totals and leaves 4,877
uncovered totals, all at most 34,968.

This checkpoint added 6 verified totals and leaves 4,871
uncovered totals, all at most 34,968.

This checkpoint added 17 verified totals and leaves 4,854
uncovered totals, all at most 34,968.

This checkpoint added 16 verified totals and leaves 4,838
uncovered totals, all at most 34,968.

This checkpoint added 5 verified totals and leaves 4,833
uncovered totals, all at most 34,968.

This checkpoint added 11 verified totals and leaves 4,822
uncovered totals, all at most 34,968.

This checkpoint added 19 verified totals and leaves 4,803
uncovered totals, all at most 34,968.

This checkpoint added 16 verified totals and leaves 4,787
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 4,765
uncovered totals, all at most 34,968.

This checkpoint added 20 verified totals and leaves 4,745
uncovered totals, all at most 34,968.

This checkpoint added 19 verified totals and leaves 4,726
uncovered totals, all at most 34,968.

This checkpoint added 12 verified totals and leaves 4,714
uncovered totals, all at most 34,968.

This checkpoint added 26 verified totals and leaves 4,688
uncovered totals, all at most 34,968.

This checkpoint added 26 verified totals and leaves 4,662
uncovered totals, all at most 34,968.

This checkpoint added 23 verified totals and leaves 4,639
uncovered totals, all at most 34,968.

This checkpoint added 5 verified totals and leaves 4,634
uncovered totals, all at most 34,968.

This checkpoint added 20 verified totals and leaves 4,614
uncovered totals, all at most 34,968.

This checkpoint added 17 verified totals and leaves 4,597
uncovered totals, all at most 34,968.

This checkpoint added 28 verified totals and leaves 4,569
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 4,547
uncovered totals, all at most 34,968.

This checkpoint added 19 verified totals and leaves 4,528
uncovered totals, all at most 34,968.

This checkpoint added 21 verified totals and leaves 4,507
uncovered totals, all at most 34,968.

This checkpoint added 34 verified totals and leaves 4,473
uncovered totals, all at most 34,968.

This checkpoint added 26 verified totals and leaves 4,447
uncovered totals, all at most 34,968.

This checkpoint added 95 verified totals and leaves 4,352
uncovered totals, all at most 34,968.

This checkpoint added 24 verified totals and leaves 4,328
uncovered totals, all at most 34,968.

This checkpoint added 18 verified totals and leaves 4,310
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 4,288
uncovered totals, all at most 34,968.

This checkpoint added 16 verified totals and leaves 4,272
uncovered totals, all at most 34,968.

This checkpoint added 15 verified totals and leaves 4,257
uncovered totals, all at most 34,968.

This checkpoint added 23 verified totals and leaves 4,234
uncovered totals, all at most 34,968.

This checkpoint added 15 verified totals and leaves 4,219
uncovered totals, all at most 34,968.

This checkpoint added 21 verified totals and leaves 4,198
uncovered totals, all at most 34,968.

This checkpoint added 19 verified totals and leaves 4,179
uncovered totals, all at most 34,968.

This checkpoint added 21 verified totals and leaves 4,158
uncovered totals, all at most 34,968.

This checkpoint added 14 verified totals and leaves 4,144
uncovered totals, all at most 34,968.

This checkpoint added 17 verified totals and leaves 4,127
uncovered totals, all at most 34,968.

This checkpoint added 18 verified totals and leaves 4,109
uncovered totals, all at most 34,968.

This checkpoint added 23 verified totals and leaves 4,086
uncovered totals, all at most 34,968.

This checkpoint added 20 verified totals and leaves 4,066
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 4,044
uncovered totals, all at most 34,968.

This checkpoint added 18 verified totals and leaves 4,026
uncovered totals, all at most 34,968.

This checkpoint added 16 verified totals and leaves 4,010
uncovered totals, all at most 34,968.

This checkpoint added 32 verified totals and leaves 3,978
uncovered totals, all at most 34,968.

This checkpoint added 23 verified totals and leaves 3,955
uncovered totals, all at most 34,968.

This checkpoint added 18 verified totals and leaves 3,937
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 3,915
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 3,893
uncovered totals, all at most 34,968.

This checkpoint added 24 verified totals and leaves 3,869
uncovered totals, all at most 34,968.

This checkpoint added 19 verified totals and leaves 3,850
uncovered totals, all at most 34,968.

This checkpoint added 28 verified totals and leaves 3,822
uncovered totals, all at most 34,968.

This checkpoint added 22 verified totals and leaves 3,800
uncovered totals, all at most 34,968.

This checkpoint added 30 verified totals and leaves 3,770
uncovered totals, all at most 34,968.

This checkpoint added 28 verified totals and leaves 3,742
uncovered totals, all at most 34,968.

This checkpoint added 35 verified totals and leaves 3,707
uncovered totals, all at most 34,968.

This checkpoint added 29 verified totals and leaves 3,678
uncovered totals, all at most 34,968.

This checkpoint added 43 verified totals and leaves 3,635
uncovered totals, all at most 34,968.

This checkpoint added 34 verified totals and leaves 3,601
uncovered totals, all at most 34,968.

This checkpoint added 32 verified totals and leaves 3,569
uncovered totals, all at most 34,968.

This checkpoint added 32 verified totals and leaves 3,537
uncovered totals, all at most 34,968.

This checkpoint added 25 verified totals and leaves 3,512
uncovered totals, all at most 34,968.

This checkpoint added 38 verified totals and leaves 3,474
uncovered totals, all at most 34,968.

This checkpoint added 41 verified totals and leaves 3,433
uncovered totals, all at most 34,968.

This checkpoint added 36 verified totals and leaves 3,397
uncovered totals, all at most 34,968.

This checkpoint added 39 verified totals and leaves 3,358
uncovered totals, all at most 34,968.

This checkpoint added 30 verified totals and leaves 3,328
uncovered totals, all at most 34,968.

This checkpoint added 38 verified totals and leaves 3,290
uncovered totals, all at most 34,968.

This checkpoint added 37 verified totals and leaves 3,253
uncovered totals, all at most 34,968.

This checkpoint added 43 verified totals and leaves 3,210
uncovered totals, all at most 34,968.

This checkpoint added 35 verified totals and leaves 3,175
uncovered totals, all at most 34,968.

This checkpoint added 34 verified totals and leaves 3,141
uncovered totals, all at most 34,968.

This checkpoint added 35 verified totals and leaves 3,106
uncovered totals, all at most 34,968.

This checkpoint added 38 verified totals and leaves 3,068
uncovered totals, all at most 34,968.

This checkpoint added 34 verified totals and leaves 3,034
uncovered totals, all at most 34,968.

This checkpoint added 38 verified totals and leaves 2,996
uncovered totals, all at most 34,968.

This checkpoint added 229 verified totals and leaves 2,767
uncovered totals, all at most 34,968.

This checkpoint added 146 verified totals and leaves 2,621
uncovered totals, all at most 34,968.

This checkpoint added 6 verified totals and leaves 2,615
uncovered totals, all at most 34,876.

This checkpoint added 3 verified totals and leaves 2,612
uncovered totals, all at most 34,876.

This checkpoint added 4 verified totals and leaves 2,608
uncovered totals, all at most 34,876.

This checkpoint added 3 verified totals and leaves 2,605
uncovered totals, all at most 34,876.

This checkpoint added 6 verified totals and leaves 2,599
uncovered totals, all at most 33,476.

This checkpoint added 23 verified totals and leaves 2,576
uncovered totals, all at most 33,468.

This checkpoint added 7 verified totals and leaves 2,569
uncovered totals, all at most 33,468.

This checkpoint added 17 verified totals and leaves 2,552
uncovered totals, all at most 33,468.

This checkpoint added 6 verified totals and leaves 2,546
uncovered totals, all at most 33,468.

This checkpoint added 31 verified totals and leaves 2,515
uncovered totals, all at most 33,468.

This checkpoint added 46 verified totals and leaves 2,469
uncovered totals, all at most 33,468.

This checkpoint added 9 verified totals and leaves 2,460
uncovered totals, all at most 32,152.

This checkpoint added 1 verified totals and leaves 2,459
uncovered totals, all at most 32,112.

This checkpoint added 14 verified totals and leaves 2,445
uncovered totals, all at most 32,112.

This checkpoint added 6 verified totals and leaves 2,439
uncovered totals, all at most 31,364.

This checkpoint added 6 verified totals and leaves 2,433
uncovered totals, all at most 31,364.

This checkpoint added 14 verified totals and leaves 2,419
uncovered totals, all at most 30,840.

This checkpoint added 4 verified totals and leaves 2,415
uncovered totals, all at most 30,840.

This checkpoint added 10 verified totals and leaves 2,405
uncovered totals, all at most 30,840.

This checkpoint added 4 verified totals and leaves 2,401
uncovered totals, all at most 30,840.

This checkpoint added 8 verified totals and leaves 2,393
uncovered totals, all at most 30,840.

This checkpoint added 10 verified totals and leaves 2,383
uncovered totals, all at most 30,840.

This checkpoint added 7 verified totals and leaves 2,376
uncovered totals, all at most 30,840.

This checkpoint added 6 verified totals and leaves 2,370
uncovered totals, all at most 30,840.

This checkpoint added 11 verified totals and leaves 2,359
uncovered totals, all at most 29,900.

This checkpoint added 6 verified totals and leaves 2,353
uncovered totals, all at most 29,900.

This checkpoint added 17 verified totals and leaves 2,336
uncovered totals, all at most 29,900.

This checkpoint added 10 verified totals and leaves 2,326
uncovered totals, all at most 29,900.

This checkpoint added 9 verified totals and leaves 2,317
uncovered totals, all at most 29,900.

This checkpoint added 7 verified totals and leaves 2,310
uncovered totals, all at most 29,900.

This checkpoint added 6 verified totals and leaves 2,304
uncovered totals, all at most 29,900.

This checkpoint added 8 verified totals and leaves 2,296
uncovered totals, all at most 29,114.

This checkpoint added 4 verified totals and leaves 2,292
uncovered totals, all at most 29,114.

This checkpoint added 7 verified totals and leaves 2,285
uncovered totals, all at most 29,114.

This checkpoint added 8 verified totals and leaves 2,277
uncovered totals, all at most 29,114.

This checkpoint added 9 verified totals and leaves 2,268
uncovered totals, all at most 29,114.

This checkpoint added 8 verified totals and leaves 2,260
uncovered totals, all at most 29,114.

This checkpoint added 7 verified totals and leaves 2,253
uncovered totals, all at most 29,114.

This checkpoint added 6 verified totals and leaves 2,247
uncovered totals, all at most 29,114.

This checkpoint added 6 verified totals and leaves 2,241
uncovered totals, all at most 29,114.

This checkpoint added 4 verified totals and leaves 2,237
uncovered totals, all at most 29,114.

This checkpoint added 6 verified totals and leaves 2,231
uncovered totals, all at most 29,114.

This checkpoint added 8 verified totals and leaves 2,223
uncovered totals, all at most 29,114.

This checkpoint added 7 verified totals and leaves 2,216
uncovered totals, all at most 29,114.

This checkpoint added 8 verified totals and leaves 2,208
uncovered totals, all at most 29,114.

This checkpoint added 9 verified totals and leaves 2,199
uncovered totals, all at most 29,114.

This checkpoint added 8 verified totals and leaves 2,191
uncovered totals, all at most 28,228.

This checkpoint added 3 verified totals and leaves 2,188
uncovered totals, all at most 28,228.

This checkpoint added 3 verified totals and leaves 2,185
uncovered totals, all at most 28,228.

This checkpoint added 6 verified totals and leaves 2,179
uncovered totals, all at most 28,228.

This checkpoint added 6 verified totals and leaves 2,173
uncovered totals, all at most 28,228.

This checkpoint added 5 verified totals and leaves 2,168
uncovered totals, all at most 28,228.

This checkpoint added 7 verified totals and leaves 2,161
uncovered totals, all at most 28,228.

This checkpoint added 5 verified totals and leaves 2,156
uncovered totals, all at most 28,228.

This checkpoint added 6 verified totals and leaves 2,150
uncovered totals, all at most 28,228.

This checkpoint added 5 verified totals and leaves 2,145
uncovered totals, all at most 28,228.

This checkpoint added 6 verified totals and leaves 2,139
uncovered totals, all at most 28,228.

This checkpoint added 5 verified totals and leaves 2,134
uncovered totals, all at most 28,228.

This checkpoint added 4 verified totals and leaves 2,130
uncovered totals, all at most 28,228.

This checkpoint added 5 verified totals and leaves 2,125
uncovered totals, all at most 28,228.

This checkpoint added 9 verified totals and leaves 2,116
uncovered totals, all at most 28,228.

This checkpoint added 6 verified totals and leaves 2,110
uncovered totals, all at most 28,228.

This checkpoint added 5 verified totals and leaves 2,105
uncovered totals, all at most 28,228.

This checkpoint added 7 verified totals and leaves 2,098
uncovered totals, all at most 28,228.

This checkpoint added 11 verified totals and leaves 2,087
uncovered totals, all at most 28,228.

This checkpoint added 10 verified totals and leaves 2,077
uncovered totals, all at most 28,228.

This checkpoint added 6 verified totals and leaves 2,071
uncovered totals, all at most 27,510.

This checkpoint added 1 verified totals and leaves 2,070
uncovered totals, all at most 27,510.

This checkpoint added 3 verified totals and leaves 2,067
uncovered totals, all at most 27,510.

This checkpoint added 1 verified totals and leaves 2,066
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 2,062
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 2,058
uncovered totals, all at most 27,510.

This checkpoint added 3 verified totals and leaves 2,055
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 2,051
uncovered totals, all at most 27,510.

This checkpoint added 6 verified totals and leaves 2,045
uncovered totals, all at most 27,510.

This checkpoint added 3 verified totals and leaves 2,042
uncovered totals, all at most 27,510.

This checkpoint added 3 verified totals and leaves 2,039
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 2,035
uncovered totals, all at most 27,510.

This checkpoint added 6 verified totals and leaves 2,029
uncovered totals, all at most 27,510.

This checkpoint added 2 verified totals and leaves 2,027
uncovered totals, all at most 27,510.

This checkpoint added 5 verified totals and leaves 2,022
uncovered totals, all at most 27,510.

This checkpoint added 10 verified totals and leaves 2,012
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 2,008
uncovered totals, all at most 27,510.

This checkpoint added 8 verified totals and leaves 2,000
uncovered totals, all at most 27,510.

This checkpoint added 3 verified totals and leaves 1,997
uncovered totals, all at most 27,510.

This checkpoint added 6 verified totals and leaves 1,991
uncovered totals, all at most 27,510.

This checkpoint added 6 verified totals and leaves 1,985
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 1,981
uncovered totals, all at most 27,510.

This checkpoint added 2 verified totals and leaves 1,979
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 1,975
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 1,971
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 1,967
uncovered totals, all at most 27,510.

This checkpoint added 5 verified totals and leaves 1,962
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 1,958
uncovered totals, all at most 27,510.

This checkpoint added 4 verified totals and leaves 1,954
uncovered totals, all at most 27,510.

This checkpoint added 8 verified totals and leaves 1,946
uncovered totals, all at most 27,510.

This checkpoint added 6 verified totals and leaves 1,940
uncovered totals, all at most 27,510.

This checkpoint added 6 verified totals and leaves 1,934
uncovered totals, all at most 27,510.

This checkpoint added 9 verified totals and leaves 1,925
uncovered totals, all at most 27,510.

This checkpoint added 7 verified totals and leaves 1,918
uncovered totals, all at most 27,510.

This checkpoint added 3 verified totals and leaves 1,915
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,914
uncovered totals, all at most 27,186.

This checkpoint added 3 verified totals and leaves 1,911
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,910
uncovered totals, all at most 27,186.

This checkpoint added 5 verified totals and leaves 1,905
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,904
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,902
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,900
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,899
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,898
uncovered totals, all at most 27,186.

This checkpoint added 4 verified totals and leaves 1,894
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,892
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,890
uncovered totals, all at most 27,186.

This checkpoint added 5 verified totals and leaves 1,885
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,884
uncovered totals, all at most 27,186.

This checkpoint added 4 verified totals and leaves 1,880
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,878
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,877
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,876
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,875
uncovered totals, all at most 27,186.

This checkpoint added 3 verified totals and leaves 1,872
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,871
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,869
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,867
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,866
uncovered totals, all at most 27,186.

This checkpoint added 4 verified totals and leaves 1,862
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,861
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,859
uncovered totals, all at most 27,186.

This checkpoint added 2 verified totals and leaves 1,857
uncovered totals, all at most 27,186.

This checkpoint added 1 verified totals and leaves 1,856
uncovered totals, all at most 27,186.

This checkpoint added 3 verified totals and leaves 1,853
uncovered totals, all at most 26,984.

This checkpoint added 2 verified totals and leaves 1,851
uncovered totals, all at most 26,984.

This checkpoint added 4 verified totals and leaves 1,847
uncovered totals, all at most 26,984.

This checkpoint added 7 verified totals and leaves 1,840
uncovered totals, all at most 26,984.

This checkpoint added 3 verified totals and leaves 1,837
uncovered totals, all at most 26,984.

This checkpoint added 2 verified totals and leaves 1,835
uncovered totals, all at most 26,860.

This checkpoint added 4 verified totals and leaves 1,831
uncovered totals, all at most 26,860.

This checkpoint added 3 verified totals and leaves 1,828
uncovered totals, all at most 26,860.

This checkpoint added 8 verified totals and leaves 1,820
uncovered totals, all at most 26,860.

This checkpoint added 3 verified totals and leaves 1,817
uncovered totals, all at most 26,860.

This checkpoint added 4 verified totals and leaves 1,813
uncovered totals, all at most 26,792.

This checkpoint added 1 verified totals and leaves 1,812
uncovered totals, all at most 26,792.

This checkpoint added 3 verified totals and leaves 1,809
uncovered totals, all at most 26,792.

This checkpoint added 3 verified totals and leaves 1,806
uncovered totals, all at most 26,792.

This checkpoint added 5 verified totals and leaves 1,801
uncovered totals, all at most 26,792.

This checkpoint added 2 verified totals and leaves 1,799
uncovered totals, all at most 26,792.

This checkpoint added 8 verified totals and leaves 1,791
uncovered totals, all at most 26,792.

This checkpoint added 15 verified totals and leaves 1,776
uncovered totals, all at most 26,792.

This checkpoint added 10 verified totals and leaves 1,766
uncovered totals, all at most 26,792.

This checkpoint added 8 verified totals and leaves 1,758
uncovered totals, all at most 26,792.

This checkpoint added 7 verified totals and leaves 1,751
uncovered totals, all at most 26,698.

This checkpoint added 2 verified totals and leaves 1,749
uncovered totals, all at most 26,698.

This checkpoint added 2 verified totals and leaves 1,747
uncovered totals, all at most 26,698.

This checkpoint added 5 verified totals and leaves 1,742
uncovered totals, all at most 26,698.

This checkpoint added 6 verified totals and leaves 1,736
uncovered totals, all at most 26,664.

This checkpoint added 1 verified totals and leaves 1,735
uncovered totals, all at most 26,664.

This checkpoint added 1 verified totals and leaves 1,734
uncovered totals, all at most 26,664.

This checkpoint added 2 verified totals and leaves 1,732
uncovered totals, all at most 26,664.

This checkpoint added 4 verified totals and leaves 1,728
uncovered totals, all at most 26,664.

This checkpoint added 3 verified totals and leaves 1,725
uncovered totals, all at most 26,664.

This checkpoint added 2 verified totals and leaves 1,723
uncovered totals, all at most 26,664.

This checkpoint added 3 verified totals and leaves 1,720
uncovered totals, all at most 26,664.

This checkpoint added 3 verified totals and leaves 1,717
uncovered totals, all at most 26,664.

This checkpoint added 2 verified totals and leaves 1,715
uncovered totals, all at most 26,664.

This checkpoint added 3 verified totals and leaves 1,712
uncovered totals, all at most 26,664.

This checkpoint added 2 verified totals and leaves 1,710
uncovered totals, all at most 26,164.

This checkpoint added 3 verified totals and leaves 1,707
uncovered totals, all at most 26,164.

This checkpoint added 6 verified totals and leaves 1,701
uncovered totals, all at most 26,164.

This checkpoint added 5 verified totals and leaves 1,696
uncovered totals, all at most 26,164.

This checkpoint added 6 verified totals and leaves 1,690
uncovered totals, all at most 26,164.

This checkpoint added 5 verified totals and leaves 1,685
uncovered totals, all at most 26,164.

This checkpoint added 1 verified totals and leaves 1,684
uncovered totals, all at most 26,164.

This checkpoint added 5 verified totals and leaves 1,679
uncovered totals, all at most 26,164.

This checkpoint added 6 verified totals and leaves 1,673
uncovered totals, all at most 26,164.

This checkpoint added 5 verified totals and leaves 1,668
uncovered totals, all at most 26,164.

This checkpoint added 3 verified totals and leaves 1,665
uncovered totals, all at most 26,164.

This checkpoint added 5 verified totals and leaves 1,660
uncovered totals, all at most 26,164.

This checkpoint added 1 verified totals and leaves 1,659
uncovered totals, all at most 26,164.

This checkpoint added 2 verified totals and leaves 1,657
uncovered totals, all at most 26,164.

This checkpoint added 4 verified totals and leaves 1,653
uncovered totals, all at most 26,164.

This checkpoint added 6 verified totals and leaves 1,647
uncovered totals, all at most 26,164.

This checkpoint added 9 verified totals and leaves 1,638
uncovered totals, all at most 26,164.

This checkpoint added 7 verified totals and leaves 1,631
uncovered totals, all at most 26,164.

This checkpoint added 6 verified totals and leaves 1,625
uncovered totals, all at most 26,164.

This checkpoint added 3 verified totals and leaves 1,622
uncovered totals, all at most 26,164.

This checkpoint added 4 verified totals and leaves 1,618
uncovered totals, all at most 26,164.

This checkpoint added 7 verified totals and leaves 1,611
uncovered totals, all at most 26,164.

This checkpoint added 2 verified totals and leaves 1,609
uncovered totals, all at most 26,000.

This checkpoint added 11 verified totals and leaves 1,598
uncovered totals, all at most 26,000.

This checkpoint added 19 verified totals and leaves 1,579
uncovered totals, all at most 26,000.

This checkpoint added 21 verified totals and leaves 1,558
uncovered totals, all at most 26,000.

This checkpoint added 4 verified totals and leaves 1,554
uncovered totals, all at most 26,000.

This checkpoint added 1 verified totals and leaves 1,553
uncovered totals, all at most 26,000.

This checkpoint added 7 verified totals and leaves 1,546
uncovered totals, all at most 26,000.

This checkpoint added 5 verified totals and leaves 1,541
uncovered totals, all at most 26,000.

This checkpoint added 5 verified totals and leaves 1,536
uncovered totals, all at most 26,000.

This checkpoint added 7 verified totals and leaves 1,529
uncovered totals, all at most 26,000.

This checkpoint added 10 verified totals and leaves 1,519
uncovered totals, all at most 26,000.

This checkpoint added 3 verified totals and leaves 1,516
uncovered totals, all at most 26,000.

This checkpoint added 4 verified totals and leaves 1,512
uncovered totals, all at most 25,780.

This checkpoint added 2 verified totals and leaves 1,510
uncovered totals, all at most 25,780.

This checkpoint added 5 verified totals and leaves 1,505
uncovered totals, all at most 25,780.

This checkpoint added 4 verified totals and leaves 1,501
uncovered totals, all at most 25,780.

This checkpoint added 11 verified totals and leaves 1,490
uncovered totals, all at most 25,780.

This checkpoint added 42 verified totals and leaves 1,448
uncovered totals, all at most 25,780.

This checkpoint added 9 verified totals and leaves 1,439
uncovered totals, all at most 25,780.

This checkpoint added 12 verified totals and leaves 1,427
uncovered totals, all at most 25,780.

This checkpoint added 6 verified totals and leaves 1,421
uncovered totals, all at most 25,780.

This checkpoint added 9 verified totals and leaves 1,412
uncovered totals, all at most 25,374.

This checkpoint added 1 verified totals and leaves 1,411
uncovered totals, all at most 25,374.

This checkpoint added 4 verified totals and leaves 1,407
uncovered totals, all at most 25,374.

This checkpoint added 5 verified totals and leaves 1,402
uncovered totals, all at most 25,374.

This checkpoint added 51 verified totals and leaves 1,351
uncovered totals, all at most 25,374.

This checkpoint added 5 verified totals and leaves 1,346
uncovered totals, all at most 25,374.

This checkpoint added 3 verified totals and leaves 1,343
uncovered totals, all at most 25,374.

This checkpoint added 6 verified totals and leaves 1,337
uncovered totals, all at most 25,374.

This checkpoint added 7 verified totals and leaves 1,330
uncovered totals, all at most 25,374.

This checkpoint added 18 verified totals and leaves 1,312
uncovered totals, all at most 25,160.

This checkpoint added 1 verified totals and leaves 1,311
uncovered totals, all at most 25,160.

This checkpoint added 4 verified totals and leaves 1,307
uncovered totals, all at most 25,160.

This checkpoint added 54 verified totals and leaves 1,253
uncovered totals, all at most 25,160.

This checkpoint added 5 verified totals and leaves 1,248
uncovered totals, all at most 25,160.

This checkpoint added 5 verified totals and leaves 1,243
uncovered totals, all at most 25,160.

This checkpoint added 3 verified totals and leaves 1,240
uncovered totals, all at most 25,160.

This checkpoint added 28 verified totals and leaves 1,212
uncovered totals, all at most 24,936.

This checkpoint added 1 verified totals and leaves 1,211
uncovered totals, all at most 24,936.

This checkpoint added 5 verified totals and leaves 1,206
uncovered totals, all at most 24,936.

This checkpoint added 4 verified totals and leaves 1,202
uncovered totals, all at most 24,936.

This checkpoint added 5 verified totals and leaves 1,197
uncovered totals, all at most 24,936.

This checkpoint added 31 verified totals and leaves 1,166
uncovered totals, all at most 24,936.

This checkpoint added 3 verified totals and leaves 1,163
uncovered totals, all at most 24,936.

This checkpoint added 2 verified totals and leaves 1,161
uncovered totals, all at most 24,936.

This checkpoint added 3 verified totals and leaves 1,158
uncovered totals, all at most 24,936.

This checkpoint added 31 verified totals and leaves 1,127
uncovered totals, all at most 24,936.

This checkpoint added 2 verified totals and leaves 1,125
uncovered totals, all at most 24,936.

This checkpoint added 5 verified totals and leaves 1,120
uncovered totals, all at most 24,936.

The exhaustive run at 22,694 reached 81,219,005,047 of 81,219,007,847
states through depth ten, leaving 2,800 unreached. It reported
`(1, 1029, 3987, 17677)`. The forward verifier independently confirmed
that the state cannot reach a zero coordinate within ten moves.

This checkpoint added 7 verified totals and leaves 1,113
uncovered totals, all at most 24,824.

This checkpoint added 1 verified totals and leaves 1,112
uncovered totals, all at most 24,824.

This checkpoint added 5 verified totals and leaves 1,107
uncovered totals, all at most 24,824.

This checkpoint added 4 verified totals and leaves 1,103
uncovered totals, all at most 24,824.

This checkpoint added 4 verified totals and leaves 1,099
uncovered totals, all at most 24,824.

This checkpoint added 36 verified totals and leaves 1,063
uncovered totals, all at most 24,824.

This checkpoint added 5 verified totals and leaves 1,058
uncovered totals, all at most 24,824.

This checkpoint added 5 verified totals and leaves 1,053
uncovered totals, all at most 24,824.

This checkpoint added 3 verified totals and leaves 1,050
uncovered totals, all at most 24,824.

This checkpoint added 5 verified totals and leaves 1,045
uncovered totals, all at most 24,824.

This checkpoint added 32 verified totals and leaves 1,013
uncovered totals, all at most 24,488.

This checkpoint added 1 verified totals and leaves 1,012
uncovered totals, all at most 24,488.

This checkpoint added 3 verified totals and leaves 1,009
uncovered totals, all at most 24,488.

This checkpoint added 4 verified totals and leaves 1,005
uncovered totals, all at most 24,488.

This checkpoint added 30 verified totals and leaves 975
uncovered totals, all at most 24,488.

This checkpoint added 3 verified totals and leaves 972
uncovered totals, all at most 24,488.

This checkpoint added 2 verified totals and leaves 970
uncovered totals, all at most 24,488.

This checkpoint added 2 verified totals and leaves 968
uncovered totals, all at most 24,488.

This checkpoint added 41 verified totals and leaves 927
uncovered totals, all at most 24,488.

This checkpoint added 2 verified totals and leaves 925
uncovered totals, all at most 24,488.

This checkpoint added 6 verified totals and leaves 919
uncovered totals, all at most 24,488.

This checkpoint added 3 verified totals and leaves 916
uncovered totals, all at most 24,464.

This checkpoint added 29 verified totals and leaves 887
uncovered totals, all at most 24,464.

This checkpoint added 4 verified totals and leaves 883
uncovered totals, all at most 24,464.

This checkpoint added 4 verified totals and leaves 879
uncovered totals, all at most 24,464.

This checkpoint added 4 verified totals and leaves 875
uncovered totals, all at most 24,464.

This checkpoint added 2 verified totals and leaves 873
uncovered totals, all at most 24,464.

This checkpoint added 33 verified totals and leaves 840
uncovered totals, all at most 24,464.

This checkpoint added 2 verified totals and leaves 838
uncovered totals, all at most 24,464.

This checkpoint added 5 verified totals and leaves 833
uncovered totals, all at most 24,464.

This checkpoint added 4 verified totals and leaves 829
uncovered totals, all at most 24,464.

This checkpoint added 4 verified totals and leaves 825
uncovered totals, all at most 24,464.

This checkpoint added 7 verified totals and leaves 818
uncovered totals, all at most 24,176.

This checkpoint added 2 verified totals and leaves 816
uncovered totals, all at most 24,176.

This checkpoint added 4 verified totals and leaves 812
uncovered totals, all at most 24,176.

This checkpoint added 4 verified totals and leaves 808
uncovered totals, all at most 24,176.

This checkpoint added 3 verified totals and leaves 805
uncovered totals, all at most 24,176.

This checkpoint added 38 verified totals and leaves 767
uncovered totals, all at most 24,176.

This checkpoint added 7 verified totals and leaves 760
uncovered totals, all at most 24,176.

This checkpoint added 5 verified totals and leaves 755
uncovered totals, all at most 24,176.

This checkpoint added 8 verified totals and leaves 747
uncovered totals, all at most 24,176.

This checkpoint added 26 verified totals and leaves 721
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 718
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 715
uncovered totals, all at most 24,080.

This checkpoint added 9 verified totals and leaves 706
uncovered totals, all at most 24,080.

This checkpoint added 10 verified totals and leaves 696
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 691
uncovered totals, all at most 24,080.

This checkpoint added 9 verified totals and leaves 682
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 679
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 672
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 666
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 660
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 656
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 653
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 647
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 639
uncovered totals, all at most 24,080.

This checkpoint added 10 verified totals and leaves 629
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 626
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 624
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 620
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 612
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 606
uncovered totals, all at most 24,080.

This checkpoint added 10 verified totals and leaves 596
uncovered totals, all at most 24,080.

This checkpoint added 10 verified totals and leaves 586
uncovered totals, all at most 24,080.

This checkpoint added 13 verified totals and leaves 573
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 566
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 560
uncovered totals, all at most 24,080.

This checkpoint added 10 verified totals and leaves 550
uncovered totals, all at most 24,080.

This checkpoint added 18 verified totals and leaves 532
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 528
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 527
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 526
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 519
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 515
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 508
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 504
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 501
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 494
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 491
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 483
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 479
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 476
uncovered totals, all at most 24,080.

This checkpoint added 9 verified totals and leaves 467
uncovered totals, all at most 24,080.

This checkpoint added 10 verified totals and leaves 457
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 449
uncovered totals, all at most 24,080.

This checkpoint added 11 verified totals and leaves 438
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 434
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 428
uncovered totals, all at most 24,080.

This checkpoint added 16 verified totals and leaves 412
uncovered totals, all at most 24,080.

This checkpoint added 9 verified totals and leaves 403
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 399
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 398
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 396
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 395
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 392
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 385
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 380
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 372
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 365
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 359
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 354
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 346
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 339
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 335
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 329
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 325
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 320
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 315
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 307
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 302
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 300
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 298
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 295
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 291
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 284
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 278
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 277
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 274
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 272
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 267
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 264
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 261
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 255
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 248
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 242
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 235
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 231
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 226
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 224
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 221
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 218
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 214
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 209
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 204
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 202
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 200
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 196
uncovered totals, all at most 24,080.

This checkpoint added 12 verified totals and leaves 184
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 179
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 171
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 167
uncovered totals, all at most 24,080.

This checkpoint added 8 verified totals and leaves 159
uncovered totals, all at most 24,080.

This checkpoint added 7 verified totals and leaves 152
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 149
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 144
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 139
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 134
uncovered totals, all at most 24,080.

This checkpoint added 12 verified totals and leaves 122
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 121
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 116
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 113
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 108
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 105
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 99
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 95
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 90
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 89
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 88
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 86
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 83
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 80
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 76
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 70
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 66
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 62
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 59
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 55
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 52
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 48
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 45
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 41
uncovered totals, all at most 24,080.

This checkpoint added 6 verified totals and leaves 35
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 30
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 25
uncovered totals, all at most 24,080.

This checkpoint added 5 verified totals and leaves 20
uncovered totals, all at most 24,080.

This checkpoint added 4 verified totals and leaves 16
uncovered totals, all at most 24,080.

This checkpoint added 3 verified totals and leaves 13
uncovered totals, all at most 24,080.

This checkpoint added 2 verified totals and leaves 11
uncovered totals, all at most 24,080.

This checkpoint added 1 verified totals and leaves 10
uncovered totals, all at most 23,704.

This checkpoint added 1 verified totals and leaves 9
uncovered totals, all at most 23,704.

This checkpoint added 1 verified totals and leaves 8
uncovered totals, all at most 23,704.

This checkpoint added 1 verified totals and leaves 7
uncovered totals, all at most 23,704.

This checkpoint added 1 verified totals and leaves 6
uncovered totals, all at most 23,704.

This checkpoint added 1 verified totals and leaves 5
uncovered totals, all at most 23,000.

This checkpoint added 1 verified totals and leaves 4
uncovered totals, all at most 23,000.

This checkpoint added 2 verified totals and leaves 2
uncovered totals, all at most 22,756.

This checkpoint added 1 verified totals and leaves 1
uncovered totals, all at most 22,704.

## Complete depth-ten coverage

At total 22,704, the state `(31, 189, 7895, 14589)` stays positive after every legal sequence of at most ten moves. The forward verifier checks this witness along with the other 6,300 residual witnesses. The combined coverage check leaves no uncovered totals, so every total above 17,496 has diameter greater than ten. The packed boundary check establishes diameter ten at 17,496, making it the last total with diameter ten. This is a computational certificate. Lean formalization remains.

[Reachability.lean](Reachability.lean) adds a Boolean checker for labeled moves. Its specification proves equivalence to the platform’s `canEmptyWithin` by induction on depth. To check the fragment, append it after the namespace closure of the merged statement with its placeholder `main` theorem removed. Lean 4.33.1 checked the combined file. The fragment supplies the reachability bridge for individual witnesses. The boundary enumeration and interval coverage still need formal certificates within the platform limits.

Lean 4.33.1 checked `lastDiameterFive` end to end using the proof at commit
`e53c5e1`. Its axiom audit reported `propext`, `Classical.choice`, and
`Quot.sound`. That combined run took 4,503 seconds at about 10.3 GB peak RSS.
The focused proof with the scaling optimization also passed end to end.
Lean took 1,609 seconds and reached about 11.2 GiB peak RSS. The axiom
audit reported the same three axioms. The focused run meets the
30-minute time limit, and its peak memory exceeds the checker budget. The same focused proof
using the tuple checker passed in 860 seconds at about 9.8 GiB peak RSS.
Separate verification measured 684 seconds and 3.6 GiB for the upper
bound, and 674 seconds and 10.3 GiB for the original obstruction checker.
The tuple-based obstruction check alone took 178 seconds at 7.7 GiB peak RSS.
Splitting the auxiliary tail into six branches lowered the peak to 7.3 GiB
and took 173 seconds.
Joining the checked batches directly also took 173 seconds at 7.3 GiB;
the split-tail version had the lower measured peak.

[DepthSixBoundary.lean](DepthSixBoundary.lean) contains verified packed
interval certificates for total 472 when the smallest vessel contains
1–118 units. Append this fragment after [Reachability.lean](Reachability.lean)
in the combined Lean file described above. Lean 4.33.1 verified the individual
certificates and combined the ranges as
`OMA.S_oeis_a383586.depth472Range1_2_covered`,
`OMA.S_oeis_a383586.depth472Range3_4_covered`,
`OMA.S_oeis_a383586.depth472Range5_6_covered`,
`OMA.S_oeis_a383586.depth472Range7_7_covered`,
`OMA.S_oeis_a383586.depth472Range8_8_covered`,
`OMA.S_oeis_a383586.depth472Range9_9_covered`,
`OMA.S_oeis_a383586.depth472Range10_10_covered`,
`OMA.S_oeis_a383586.depth472Range11_11_covered`,
`OMA.S_oeis_a383586.depth472Range12_12_covered`,
`OMA.S_oeis_a383586.depth472Range13_13_covered`,
`OMA.S_oeis_a383586.depth472Range14_14_covered`,
`OMA.S_oeis_a383586.depth472Range15_28_covered`,
`OMA.S_oeis_a383586.depth472Range29_30_covered`,
`OMA.S_oeis_a383586.depth472Range31_32_covered`,
`OMA.S_oeis_a383586.depth472Range33_34_covered`,
`OMA.S_oeis_a383586.depth472Range35_36_covered`,
`OMA.S_oeis_a383586.depth472Range37_38_covered`,
`OMA.S_oeis_a383586.depth472Range39_40_covered`,
`OMA.S_oeis_a383586.depth472Range41_42_covered`,
`OMA.S_oeis_a383586.depth472Range43_44_covered`,
`OMA.S_oeis_a383586.depth472Range45_46_covered`, and
`OMA.S_oeis_a383586.depth472Range47_118_covered`.

[DepthSixObstructions.lean](DepthSixObstructions.lean) gives direct Lean
obstructions to six pours at totals 551, 564, 573, 576, 594, and 608,
and extends them to positive multiples by scaling. Append it after
[Reachability.lean](Reachability.lean) in the combined Lean file. The theorem
`OMA.S_oeis_a383586.depthSixVerifiedMultiples_obstruct` covers 34 totals in
the finite interval from 473 through 3,465.

The same obstruction fragment certifies 998 additional totals using the
family `(27, 46, 53, S - 126)`. Lean 4.33.1 checked the symbolic mask by
first-pour branch. The theorem is
`OMA.S_oeis_a383586.depthSixFirstFamily`.

[DepthSixPacked.lean](DepthSixPacked.lean) verifies the same 998 totals by
checking 3,398 shared symbolic states. Append it after
[DepthSixObstructions.lean](DepthSixObstructions.lean). The theorem
`depthSixFirstFamilyPacked` uses only Lean's standard foundational axioms.
With targeted imports, the standalone check took about 193 seconds at
9.8 GB peak RSS. The same certificate checked in 14 modules used at most
2.7 GB RSS per module.

[DepthSevenScaling.lean](DepthSevenScaling.lean) checks that each total from
1,181 through 24,659 is a positive multiple of a selected base total. Append
this fragment after [Reachability.lean](Reachability.lean). Lean checked the
scaling theorem and all 23,479 totals. The resulting
`depthSevenFinite_of_base` theorem takes the seven-pour obstructions at the
6,466 selected base totals as a hypothesis.

[DepthSevenTail.lean](DepthSevenTail.lean) proves that each total above
24,659 has a state requiring more than seven pours. Append this fragment
after [Reachability.lean](Reachability.lean). Lean checked the auxiliary
certificate in 983 seconds at about 7.9 GiB peak RSS.

The [finite six-pour proof](depth-six-finite/SymbolicAllCheckpoint.lean)
rules out diameter at most six for each total from 473 through 3,465.
Lean 4.33.1 verified the 105 witness families and their assembly. To
recheck the modules, run the following in a Lean 4.33.1 Mathlib environment
from the repository root.

```sh
proof_dir="$PWD/problems/a383586/depth-six-finite"
export LEAN_PATH="$proof_dir:$LEAN_PATH"
while IFS= read -r module; do
  lean -j1 --root="$proof_dir" -o "$proof_dir/$module.olean" "$proof_dir/$module.lean" || exit
done < "$proof_dir/modules.txt"
```

[TupleReachability.lean](TupleReachability.lean) replaces repeated function
updates with explicit four-coordinate recursion and proves equality with
`canEmptyCheckFast` for every depth and state. Append it after
[Reachability.lean](Reachability.lean). The Lean check for the seven-pour
obstruction at 1,181 took about 13 seconds at 3.2 GiB peak RSS with this
checker. The earlier checker took about 87 seconds at 9.7 GiB for the
same witness.

[DepthSevenWitnesses.lean](DepthSevenWitnesses.lean) checks eight individual
obstructions at totals 1,181–1,188. Append it after
[TupleReachability.lean](TupleReachability.lean). Lean checked the eight
witnesses in 85 seconds at about 3.5 GiB peak RSS. Six additional batches cover
1,189–1,284, taking about three minutes and 4 GiB each.
Another batch covers 16 selected totals from 1,285 through 1,301.
The next batch covers 16 selected totals from 1302 through 1317.
Another batch covers 16 selected totals from 1,318 through 1,334.
A further batch covers 16 selected totals from 1335 through 1351.
Another 16 selected totals are covered from 1352 through 1367.
The next checked batch covers 16 selected totals from 1368 through 1383.
Another 16 selected totals are covered from 1384 through 1399.
The next checked batch covers 16 selected totals from 1400 through 1416.
Another 16 selected totals are covered from 1,417 through 1,434.
The next checked batch covers 16 selected totals from 1,435 through 1,450.
Another 16 selected totals are covered from 1,451 through 1,470.
Three further batches cover 48 selected totals from 1,471 through 1,530.
16 new witnesses for selected totals 1,532 through 1,556.
16 new witnesses for selected totals 1,557 through 1,579.
16 new witnesses for selected totals 1,580 through 1,598.
16 new witnesses for selected totals 1,599 through 1,618.
16 new witnesses for selected totals 1,620 through 1,642.
16 new witnesses for selected totals 1,643 through 1,662.
16 new witnesses for selected totals 1,663 through 1,680.
16 new witnesses for selected totals 1,681 through 1,698.
16 new witnesses for selected totals 1,699 through 1,718.
16 new witnesses for selected totals 1,719 through 1,740.
16 new witnesses for selected totals 1,741 through 1,764.
16 new witnesses for selected totals 1,765 through 1,787.
16 new witnesses for selected totals 1,788 through 1,808.
16 new witnesses for selected totals 1,810 through 1,832.
16 new witnesses for selected totals 1,833 through 1,856.
16 new witnesses for selected totals 1,858 through 1,878.
16 new witnesses for selected totals 1,880 through 1,900.
16 new witnesses for selected totals 1,902 through 1,924.
16 new witnesses for selected totals 1,926 through 1,950.
16 new witnesses for selected totals 1,951 through 1,972.
16 new witnesses for selected totals 1,974 through 1,996.
16 new witnesses for selected totals 1,997 through 2,019.
16 new witnesses for selected totals 2,020 through 2,042.
16 new witnesses for selected totals 2,043 through 2,064.
16 new witnesses for selected totals 2,067 through 2,089.
16 new witnesses for selected totals 2,090 through 2,113.
16 new witnesses for selected totals 2,114 through 2,137.
16 new witnesses for selected totals 2,138 through 2,166.
16 new witnesses for selected totals 2,167 through 2,189.
16 new witnesses for selected totals 2,190 through 2,212.
16 new witnesses for selected totals 2,213 through 2,240.
16 new witnesses for selected totals 2,241 through 2,262.
32 new witnesses for selected totals 2,263 through 2,311.
16 new witnesses for selected totals 2,312 through 2,333.
16 new witnesses for selected totals 2,334 through 2,358.
16 new witnesses for selected totals 2,359 through 2,405.
16 new witnesses for selected totals 2,407 through 2,533.
16 new witnesses for selected totals 2,545 through 3,175.
2 new witnesses for selected totals 3,683 through 4,259.

[DepthSevenObstructionAssembly.lean](DepthSevenObstructionAssembly.lean)
combines the seven-pour scaling theorem with four sets of witness totals
and the tail above 24,659. Append it after
[DepthSevenScaling.lean](DepthSevenScaling.lean). Lean checked that the
four sets cover the selected base totals. The assembly theorem takes
the corresponding witness proofs as hypotheses.

Lean verified [the complete lower bound](DepthSevenLowerComplete.lean).
Every total above 1,180 needs more than seven pours for at least one initial
state. The proof combines the three fixed-triple families,
[the residual mask proof](DepthSevenResidualAssembly.lean) over the 954
individual witnesses, and the tail above 24,659. Lean reported only
`propext`, `Classical.choice`, and `Quot.sound`. The two assembly
fragments record the checked proof bodies from the split Lean build.
The complete Lean proof at total 1,180 is assembled below.

[DepthSevenBoundary.lean](DepthSevenBoundary.lean) extends the packed row
checker to seven moves. Lean verified that every state at total 1,180 with
smallest vessel 1 and second-smallest vessel from 1 through 128 can be
emptied within seven pours. Append
the fragment after [Reachability.lean](Reachability.lean).

[DepthSevenReplay.lean](DepthSevenReplay.lean) checks a packed pour path
for each state in a row. Lean verified the sample at total 1,180 with
smallest vessel 1 and second-smallest vessel 129–132 in 12.3 seconds
at 7.5 GiB peak RSS. The remaining replay blocks extend this range through
393. Lean verified `depthSevenBoundaryFirstOne`, which covers every state
at total 1,180 whose smallest vessel contains 1. Append this fragment after
[DepthSevenBoundary.lean](DepthSevenBoundary.lean).

The [first seven-pour witness family](depth-seven-family-one/DepthSevenFamily0Complete.lean)
uses the fixed triple `(155, 184, 190)` and the remainder in the fourth
vessel. Lean checked all 800 packed certificate nodes and the assembly
theorem for its 4,787 selected totals. To recheck this proof, use the
same loop as for the finite six-pour proof with `proof_dir` set to
`$PWD/problems/a383586/depth-seven-family-one`.

The [complete six-pour theorem](depth-six-complete/DepthSixCompleteCheckpoint.lean)
proves that 472 has diameter six and every larger total has a different
diameter. Lean checked it against the boundary certificates, finite
obstructions, and unbounded tail. Its axiom audit reported `propext`,
`Classical.choice`, and `Quot.sound`. Recheck it using the same dependency
loop with `proof_dir` set to `$PWD/problems/a383586/depth-six-complete`.

[DepthSevenReplayTwo.lean](DepthSevenReplayTwo.lean) covers the states at
total 1,180 with smallest vessel 2 and second-smallest vessel from 2
through 392. Lean verified `depthSevenBoundaryFirstTwo` for all 391 rows. Its blocks use the checker in
[DepthSevenReplay.lean](DepthSevenReplay.lean).

[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean) proves that replay
with four explicit amounts agrees with the original packed replay for every
depth and input. The identical four-row sample took 10.0 seconds at about
7.0 GiB peak RSS. Append it after [DepthSevenReplay.lean](DepthSevenReplay.lean).
The same checker now verifies blocks of rows at any minimum for total 1,180.

[DepthSevenReplayThree.lean](DepthSevenReplayThree.lean) covers the states at
total 1,180 with smallest vessel 3 and second-smallest vessel from 3
through 392. Lean verified `depthSevenBoundaryMinimum3` for all 390 rows.
Its blocks use [DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

The [second seven-pour witness family](depth-seven-family-one/DepthSevenFamily1Complete.lean)
uses the fixed triple `(147, 228, 268)` and the remainder in the fourth
vessel. Lean checked all 884 packed nodes and the assembly for 237
selected totals. The third family uses the fixed triple `(16, 62, 291)`
and covers 488 selected totals. Lean checked all 23 batches and the
assembly theorem `depthSevenFamily2`. The same module list rechecks all
three families.

[DepthSevenReplayFour.lean](DepthSevenReplayFour.lean) covers the states at
total 1,180 with smallest vessel 4. Lean checked all 389 rows and the
assembly theorem `depthSevenBoundaryMinimum4`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayFive.lean](DepthSevenReplayFive.lean) covers the states at
total 1,180 with smallest vessel 5. Lean checked all 387 rows and the
assembly theorem `depthSevenBoundaryMinimum5`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplaySix.lean](DepthSevenReplaySix.lean) covers the states at
total 1,180 with smallest vessel 6. Lean checked all 386 rows and the
assembly theorem `depthSevenBoundaryMinimum6`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplaySeven.lean](DepthSevenReplaySeven.lean) covers the states at
total 1,180 with smallest vessel 7. Lean checked all 385 rows and the
assembly theorem `depthSevenBoundaryMinimum7`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayEight.lean](DepthSevenReplayEight.lean) covers the states at
total 1,180 with smallest vessel 8. Lean checked all 383 rows and the
assembly theorem `depthSevenBoundaryMinimum8`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayNine.lean](DepthSevenReplayNine.lean) covers the states at
total 1,180 with smallest vessel 9. Lean checked all 382 rows and the
assembly theorem `depthSevenBoundaryMinimum9`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayTen.lean](DepthSevenReplayTen.lean) covers the states at
total 1,180 with smallest vessel 10. Lean checked all 381 rows and the
assembly theorem `depthSevenBoundaryMinimum10`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayEleven.lean](DepthSevenReplayEleven.lean) covers the states at
total 1,180 with smallest vessel 11. Lean checked all 379 rows and the
assembly theorem `depthSevenBoundaryMinimum11`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayTwelve.lean](DepthSevenReplayTwelve.lean) covers the states at
total 1,180 with smallest vessel 12. Lean checked all 378 rows and the
assembly theorem `depthSevenBoundaryMinimum12`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayThirteen.lean](DepthSevenReplayThirteen.lean) covers the states at
total 1,180 with smallest vessel 13. Lean checked all 377 rows and the
assembly theorem `depthSevenBoundaryMinimum13`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayFourteen.lean](DepthSevenReplayFourteen.lean) covers the states at
total 1,180 with smallest vessel 14. Lean checked all 375 rows and the
assembly theorem `depthSevenBoundaryMinimum14`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayFifteen.lean](DepthSevenReplayFifteen.lean) covers the states at
total 1,180 with smallest vessel 15. Lean checked all 374 rows and the
assembly theorem `depthSevenBoundaryMinimum15`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplaySixteen.lean](DepthSevenReplaySixteen.lean) covers the states at
total 1,180 with smallest vessel 16. Lean checked all 373 rows and the
assembly theorem `depthSevenBoundaryMinimum16`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplaySeventeen.lean](DepthSevenReplaySeventeen.lean) covers the states at
total 1,180 with smallest vessel 17. Lean checked all 371 rows and the
assembly theorem `depthSevenBoundaryMinimum17`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayEighteen.lean](DepthSevenReplayEighteen.lean) covers the states at
total 1,180 with smallest vessel 18. Lean checked all 370 rows and the
assembly theorem `depthSevenBoundaryMinimum18`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayNineteen.lean](DepthSevenReplayNineteen.lean) covers the states at
total 1,180 with smallest vessel 19. Lean checked all 369 rows and the
assembly theorem `depthSevenBoundaryMinimum19`. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenReplayTwenty.lean](DepthSevenReplayTwenty.lean) covers the states at
total 1,180 with smallest vessel 20 and second-smallest vessel from 20
through 386, the full range. Lean verified `depthSevenBoundaryMinimum20`
for all 101,384 sorted states in this case. Its blocks use
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean).

[DepthSevenUpperAssembly.lean](DepthSevenUpperAssembly.lean) combines the
verified coverage for minima 1 through 20. Lean checked that coverage for
minima 21 through 295 suffices to finish the upper bound at total 1,180.

[DepthSevenExactAssembly.lean](DepthSevenExactAssembly.lean) combines the
verified upper-bound cases and the two lower bounds. Lean verified
`lastDiameter_seven`, which proves that 1,180 has diameter exactly seven
and that no larger total has diameter seven. The theorem depends only on
`propext`, `Classical.choice`, and `Quot.sound`.

[DepthSevenReplayHigh.lean](DepthSevenReplayHigh.lean) covers all 8,294,353
sorted states at total 1,180 with smallest vessel from 31 through 295.
Lean verified their seven-pour paths and combined them in
`depthSevenBoundaryHigh`. Append the replay cases in
[DepthSevenReplayBelow100.lean](DepthSevenReplayBelow100.lean)
before the high-minimum fragment, which contains minima 100–295 and the assembly.

[DepthSevenReplayTwentyOne.lean](DepthSevenReplayTwentyOne.lean) covers
all 100,650 sorted states at total 1,180 with smallest vessel 21.
Lean verified the complete range of second-smallest vessels, 21 through 386.

[DepthSevenReplayTwentyTwo.lean](DepthSevenReplayTwentyTwo.lean) covers
all 99,919 sorted states at total 1,180 with smallest vessel 22.
Lean verified the complete range of second-smallest vessels, 22 through 386.

[DepthSevenReplayMinimum23.lean](DepthSevenReplayMinimum23.lean) covers all 99,190 sorted states
at total 1,180 with smallest vessel 23. Lean verified the complete range
of second-smallest vessels, 23 through 385.

[DepthSevenReplayMinimum24.lean](DepthSevenReplayMinimum24.lean) covers all 98,464 sorted states
at total 1,180 with smallest vessel 24. Lean verified the complete range
of second-smallest vessels, 24 through 385.

[DepthSevenReplayMinimum25.lean](DepthSevenReplayMinimum25.lean) covers all 97,741 sorted states
at total 1,180 with smallest vessel 25. Lean verified the complete range
of second-smallest vessels, 25 through 385.

[DepthSevenReplayMinimum26.lean](DepthSevenReplayMinimum26.lean) covers all 97,020 sorted states
at total 1,180 with smallest vessel 26. Lean verified the complete range
of second-smallest vessels, 26 through 384.

[DepthSevenReplayMinimum27.lean](DepthSevenReplayMinimum27.lean) covers all 96,302 sorted states
at total 1,180 with smallest vessel 27. Lean verified the complete range
of second-smallest vessels, 27 through 384.

[DepthSevenReplayMinimum28.lean](DepthSevenReplayMinimum28.lean) covers all 95,587 sorted states
at total 1,180 with smallest vessel 28. Lean verified the complete range
of second-smallest vessels, 28 through 384.

[DepthSevenReplayMinimum29.lean](DepthSevenReplayMinimum29.lean) covers all 94,874 sorted states
at total 1,180 with smallest vessel 29. Lean verified the complete range
of second-smallest vessels, 29 through 383.

[DepthSevenReplayMinimum30.lean](DepthSevenReplayMinimum30.lean) covers all
94,164 sorted states at total 1,180 with smallest vessel 30. It completes
the upper bound across all possible smallest vessels.

[DepthEightLower.lean](DepthEightLower.lean) checks that the state
`(1, 128, 290, 2457)` at total 2,876 requires at least eight pours.
Append this fragment after [DepthSevenWitnesses.lean](DepthSevenWitnesses.lean).
Lean reported only `propext`, `Classical.choice`, and `Quot.sound`.

[DepthEightExactAssembly.lean](DepthEightExactAssembly.lean) uses the checked
obstruction at 2,876 and the verified tail above 165,318.
The upper bound at 2,876 and the finite obstructions through 165,318
are the remaining hypotheses.

[DepthEightUpperAssembly.lean](DepthEightUpperAssembly.lean) reduces the
upper bound at 2,876 to sorted configurations whose smallest vessel
contains 1 through 719 units. Lean checked the reduction, including
the already-empty configurations with smallest vessel zero.

[DepthEightTupleReplay.lean](DepthEightTupleReplay.lean) checks eight-pour
paths for blocks of rows at total 2,876, using 32 bits per path. Append
it after [DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean). Lean
verified the checker and the complete case with smallest vessel 719.

[DepthEightReplayHigh.lean](DepthEightReplayHigh.lean) extends the checked
eight-pour paths at 2,876 to all configurations whose smallest vessel
contains 710 through 719 units. The assembled upper bound now requires
coverage for minima 1 through 709.

[DepthEightCompactHigh.lean](DepthEightCompactHigh.lean) independently
checks minima 710 through 719 from one packed dictionary of 61 paths.
Append it after [BoundaryCoreSlim.lean](depth-six-finite/BoundaryCoreSlim.lean).
Its soundness theorem lifts the Boolean check on each sorted row to
coverage for a range of minima.

[DepthEightCompact700.lean](DepthEightCompact700.lean) covers minima 700
through 709 with a shared dictionary of 268 paths. Append it after
`DepthEightCompactHigh.lean`. The checker uses each path's final
empty-vessel equation to select candidates for a row before verifying
their legal intervals and checking coverage.

[DepthEightMixedCompact700.lean](DepthEightMixedCompact700.lean) checks the
same band by directly replaying paths that cover one configuration and
using affine checks for intervals. It uses the definitions in
`DepthEightCompact700.lean`, the packed replay soundness proof at the
start of [DepthSevenReplay.lean](DepthSevenReplay.lean), and
[DepthSevenTupleReplay.lean](DepthSevenTupleReplay.lean). Lean checked the
combined fragment.

[DepthEightReplay700.lean](DepthEightReplay700.lean) adds minima 700 through
709. Append it after the high-range fragment. The remaining coverage is
minima 1 through 699.

Append the replay fragments in descending order for minima
[690](DepthEightReplay690.lean), [680](DepthEightReplay680.lean),
[670](DepthEightReplay670.lean), [660](DepthEightReplay660.lean),
[650](DepthEightReplay650.lean), [640](DepthEightReplay640.lean),
[630](DepthEightReplay630.lean), [620](DepthEightReplay620.lean),
[610](DepthEightReplay610.lean), [600](DepthEightReplay600.lean),
[590](DepthEightReplay590.lean), [580](DepthEightReplay580.lean), and
[570](DepthEightReplay570.lean). These cover minima 570–699, leaving
minima 1 through 569.

[DepthEightGapWitness.lean](DepthEightGapWitness.lean) rules out diameter at
most eight at total 29,984. Lean checked the witness `(23, 886, 948, 28127)`,
which covers the common exception left by the three computational interval
checks. Append the fragment after the tuple checker and its soundness proof.

[DepthEightFiniteStart.lean](DepthEightFiniteStart.lean) checks the published
obstructions at totals 2,877–2,927. Its soundness lemma applies to any
four-vessel witness rejected by the eight-pour tuple checker.

[DepthEightScaling.lean](DepthEightScaling.lean) reduces the finite
eight-pour claim to totals with no proper divisor above 2,876. Lean checked
the induction that transfers an obstruction at such a divisor to the
larger total. The lemma uses the scaling theorem in [Reachability.lean](Reachability.lean).

Among totals 22,688–165,318 with no proper divisor above 2,876, the first two
computational interval checks leave only 22,843.
[DepthEightScalingException.lean](DepthEightScalingException.lean) covers
this total with the Lean-checked state `(344, 380, 911, 21208)`.
The two interval families still need Lean proofs.

[DepthEightGapCoverage.lean](DepthEightGapCoverage.lean) checks whether each
total belongs to either witness family, equals 22,843, or scales from a
smaller total above 2,876. Lean verified the first block, 22,688–22,943,
and the lemma that turns a successful classification into an obstruction
once the two family soundness proofs are supplied. The target masks are in
[the first family data module](depth-seven-family-one/DepthEightFamily0Data.lean)
and [the second family data module](depth-seven-family-one/DepthEightFamily1Data.lean).

[DepthEightGapCoverageComplete.lean](DepthEightGapCoverageComplete.lean)
extends the Lean classification to every total from 22,688 through 165,318.
For totals with no proper divisor above 2,876, the assembled theorem requires
only the soundness of the two witness families.

[DepthEightFiniteAssembly.lean](DepthEightFiniteAssembly.lean) connects the
family masks to their checked interval bounds and combines the finite gap
classification with scaling. Its remaining hypotheses are the two family
soundness proofs and obstructions for totals below 22,688 with no proper
divisor above 2,876.

[DepthEightTailBranches.lean](DepthEightTailBranches.lean) contains the
six Lean-verified initial-pour branches and their assembly. The theorem
`depthEightTail` proves that every total above 165,318 has a configuration
requiring more than eight pours.

The eight-pour entries in the [symbolic certificate build list](depth-seven-family-one/modules.txt)
include both checked root nodes and all 3,209 checked nodes of the
first witness family. The [family assembly](depth-seven-family-one/DepthEightFamily0Complete.lean)
combines those checks into `depthEightFamily0`, which rules out diameter at
most eight for every selected total in 22,691–165,317. Its axiom audit
reports only `propext`, `Classical.choice`, and `Quot.sound`.
All 3,016 nodes of the second upper-range family passed Lean. The
[second family assembly](depth-seven-family-one/DepthEightFamily1Complete.lean)
proves the obstruction for each selected total in 22,717–156,041.

The same build list includes three lower-range certificate roots. Their
target masks partition 4,351 totals below 22,688 among the fixed triples
`(607, 615, 641)`, `(248, 497, 801)`, and `(344, 380, 911)`.
Lean verified each root check and all 4,259 nodes of the first lower-range
family. The [complete theorem](depth-seven-family-one/DepthEightLowFamily0Complete.lean)
rules out diameter at most eight for every selected total from 4,967
through 22,681.

[DepthEightLowCoverage.lean](DepthEightLowCoverage.lean) checks the finite
classification for all 19,811 totals from 2,877 through 22,687. Each total
belongs to one of the three lower-range families, is one of 3,998 residual
totals, or scales from a smaller obstruction above 2,876. The soundness
proofs for the families and the residual witnesses remain in progress.

[DepthEightResidualMask.lean](DepthEightResidualMask.lean) lists the 3,998
residual totals and verifies that the list generates the residual mask.
The soundness theorem reduces the residual obstruction proof to one
checked witness for each listed total.

[DepthFourToSixUpstreamTailWitnesses.lean](DepthFourToSixUpstreamTailWitnesses.lean)
checks the fixed witnesses for depths four through six in the proposed
upstream reduction. Append it after [TupleReachability.lean](TupleReachability.lean),
with the fast checker and its soundness proof in scope.

[DepthSevenUpstreamTailWitness.lean](DepthSevenUpstreamTailWitness.lean)
checks the fixed depth-seven witness in the same reduction. Append it after
[TupleReachability.lean](TupleReachability.lean) with the same setup.

For the upper bound at 2,876, the computationally selected dictionary
contains 200,868 distinct pairs of packed moves and a zero-vessel index.
Sorting by that pair, packing the index into two low bits, and encoding
successive differences as unsigned base-128 integers takes 282,068 bytes
or 376,092 base64 characters. This measures the dictionary alone. A Lean
checker still needs to recover the legal intervals from the paths and
verify coverage within the platform's time and memory limits.

The platform linter forbids string literals, which prevents embedding the
base64 representation directly. A Huffman code over the 512 most frequent
deltas plus an escape symbol, followed by Elias gamma coding for escaped
deltas, needs an estimated 368,713 hexadecimal digits for the stream.
The estimate excludes the code table and decoder. This encoding can use
Lean numeric literals without introducing strings.

[DepthEightPathDictionary.lean](DepthEightPathDictionary.lean) embeds
the full encoded dictionary as numeric literals. A compiled Lean check
reproduced the rolling checksum for all 200,868 keys. The first kernel
test exceeded 12 GiB of resident memory when it indexed the full array
for each bit. The streaming decoder consumes each packed word in order
and keeps the current word in its state. Lean checked the checksum of
the first 1,024 keys in 2.50 seconds with a peak RSS of 698,536 KiB.
Coverage of the boundary remains to be verified.

The streaming kernel check also verified the first 4,096 keys in 5.34
seconds at 1,171,816 KiB peak RSS. The first 8,192 keys exhausted the
same 6 GiB virtual-memory limit.

The stored delta stream uses keys biased down by one. The
`decodedDictionary` entry point starts the accumulator at one so each
returned key has the form `4 * moves + zero`, where `zero` is the
original zero-based vessel index. The earlier decoder checksum used
the stored keys directly.

[DepthEightBlockMasks.lean](DepthEightBlockMasks.lean) proves that the
bitwise union of interval masks computed for separate dictionary blocks
gives the mask for the whole row. If that union covers the row, the
existing replay soundness theorem supplies an eight-pour bound for each
configuration in it. Append the fragment after the definitions and
soundness lemmas in DepthEightMixedCompact700.lean.

The dictionary also exposes 50 independently seekable blocks with at
most 4,096 keys each. A compiled Lean comparison checked that
concatenating all decoded blocks gives exactly the same ordered list
as decoding the full stream from the start.

The compiled dictionary coverage checker also passed for minima 1
and 300 in 196.56 seconds at 2,128,936 KiB peak RSS. These runs do not
supply kernel proofs of those two bands.

[DepthEightUpstreamTailWitness.lean](DepthEightUpstreamTailWitness.lean)
checks the exact depth-eight witness `(32, 132, 485, 165496)` from the
proposed upstream reduction. Append the fragment after Reachability.lean.
Lean verified six initial-pour branches and their assembly. The final
theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

Two competing R1 reductions are open. In
[#168638](https://github.com/lefttosolve2/open-math-agents/pull/168638),
H3 asks for the seven explicit tail witnesses for depths four through
ten. The local Lean proofs now cover all seven depths. The other submission,
[#164281](https://github.com/lefttosolve2/open-math-agents/pull/164281),
also targets R1. The accepted reduction will determine which exact
hypotheses can receive proof PRs.

[DepthTailTriple.lean](DepthTailTriple.lean) checks only the three
smaller vessels of a tail witness. Lean proved that a successful
check implies the existing reservoir safety predicate. Append this
fragment after Reachability.lean. A separate exact computation
confirmed the proposed depth-nine and depth-ten witnesses before the
Lean proofs below were completed.

The monolithic depth-nine kernel check exceeded 21 GiB resident
memory and was stopped. One seven-pour subcheck passed. The depth-nine
search can be split into 29 distinct states after the first two pours,
and Lean checked the assembly pattern on a smaller example.

For the depth-ten witness, the first three pours give 129 distinct
ordered triples. Checking each triple for seven more pours uses the
same assembly method. A representative seven-pour check used
1,730,408 KiB peak RSS with Lean's default prelude and 7,834,212 KiB
when importing the existing proof modules. Both runs passed.

[DepthTailTripleOne.lean](DepthTailTripleOne.lean) proves that the
last-pour test reduces to positivity and pairwise distinctness of the
three smaller vessels. It lifts that identity to the recursive
checker. Append it after DepthTailTriple.lean. With the proof imports,
the representative seven-pour check took 6.79 seconds and used
7,050,464 KiB peak RSS with this last-pour test, compared with 12.81
seconds and 7,834,212 KiB for the original test.

[DepthTailTripleTwo.lean](DepthTailTripleTwo.lean) checks the last two
pours directly. It excludes zero amounts, equal amounts, ratios of two
or three between two amounts, and an amount equal to the sum of the
other two. Lean proved equivalence with the recursive test. Append it
after DepthTailTripleOne.lean. The representative seven-pour check
passed in 5.88 seconds with 6,913,944 KiB peak RSS.

[DepthNineUpstreamTailWitness.lean](DepthNineUpstreamTailWitness.lean)
verifies the exact nine-pour witness `(236, 752, 1775, 1411894)`.
Lean checked 29 seven-pour branches and their assembly. The theorem
depends only on `propext`, `Classical.choice`, and `Quot.sound`.
Append the fragment after DepthTailTriple.lean.

[DepthUpstreamTailAssembly.lean](DepthUpstreamTailAssembly.lean) checks
the exact witness list from H3 of reduction #168638. It assembles
the six verified witnesses and takes the remaining depth-ten witness
as a hypothesis. Append it after the witness fragments for depths
four through nine.

Eight depth-ten branches using the direct two-pour test passed in
a single Lean source file in 20.40 seconds at 7,258,008 KiB peak RSS.
The full one-file run still needs to verify all 129 branches and their
assembly within the checker limits.

The same eight branches also passed in a 14,008-byte file containing
the original statement definitions and the needed reservoir lemmas,
with Mathlib as its only import. This run took 75.04 seconds and used
8,357,896 KiB peak RSS. An RSS sample from the separate full witness
run showed that about 4.1 GiB was anonymous memory. Much of the higher
RSS was shared file-backed memory, so a run under the checker's actual
memory enforcement is needed to determine whether the proof fits.

[DepthEightUpstreamTailFast.lean](DepthEightUpstreamTailFast.lean)
proves the same depth-eight witness via six uses of the three-vessel
checker. Append it after DepthTailTripleTwo.lean. This smaller proof
compiled in 16.84 seconds under a 6 GiB cgroup memory cap with swap
disabled, the configuration used by the platform batch checker.

[DepthTenUpstreamTailWitness.lean](DepthTenUpstreamTailWitness.lean)
verifies the exact ten-pour witness `(1458, 1504, 5005, 8150242)` using
129 seven-pour branches. Append it after DepthTailTripleTwo.lean.
The single-file branch run passed in 297.99 seconds. The
[final assembly](DepthUpstreamTailComplete.lean), appended after
DepthUpstreamTailAssembly.lean and the depth-ten fragment, now proves all
seven witnesses in the proposed H3. Its axiom audit reports only
`propext`, `Classical.choice`, and `Quot.sound`. The depth-ten-only run under a 6 GiB
cgroup cap with swap disabled was killed for exceeding the cap. A separate
68,609-byte file checking all seven witnesses with fewer imports is
running under the same cap. The upstream reduction has yet to merge.

An independent computation ignored the legality inequalities and
tracked primitive signed coefficient rows for the three smaller
vessels. At depth ten it found no relation that vanishes on
`(1458, 1504, 5005)` among 3,991,437 rows. The same relaxation gave
two vanishing rows each at depths eight and nine, so it only gives
a potential shortcut for the depth-ten witness. Each raw row has
coefficient absolute values summing to at most `2^10`. Just 89
primitive rows, up to sign, meet that bound and vanish on the
depth-ten triple. The smallest has sum 85. A Lean argument for
excluding those 89 rows from the reachable set remains open.

[DepthTenReverseRows.lean](DepthTenReverseRows.lean) checks possible
vanishing coefficient rows in reverse. For each first coefficient
between −1,024 and 1,024, the equation on the target triple fixes the
second coefficient modulo 5,005. At most one representative lies in
the allowed range. Reversing a pour halves the affected coefficient
after adding the other coefficient, and a branch is dropped when its
row norm exceeds the remaining power-of-two bound. A Python check
visited 14,016 distinct states from the 286 signed candidate rows.
Lean checked the numerical result in 7.17 seconds at 1,540,368 KiB
peak RSS under the 6 GiB cap. The formal bridge from this reverse
checker to reachability is still required.

Lean verified that the signed update `a ↦ 2a − b` at most doubles
the row norm and that the reverse checker accepts the resulting row
whenever it accepts the predecessor within its depth bound. Lean
also verified the modular reconstruction of the second coefficient
from a bounded vanishing row. The complete bridge still needs the
other coordinate updates and the link to legal pours. The earlier
single-file proof checking all seven witnesses was killed under the
6 GiB cap, so it remains a local proof with a larger memory budget.

The reverse-checker proof now covers all nine signed coefficient
updates. It also proves that every nonzero row of norm at most
1,024 that vanishes on the target triple is rejected by the
checker. The remaining step is to show that a zero reached by
legal pours would produce an accepted row.

The reverse checker now proves the exact depth-ten witness. The
invariant says that every nonzero bounded row accepted by the checker
evaluates to a nonzero amount on the current three vessels. Pulling a
row back across a legal pour preserves this invariant, and the basis
rows give positivity of each vessel. The full witness check passed
in 22.55 seconds under a 6 GiB cgroup cap with swap disabled. Its axiom
audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
Append DepthTenReverseRows.lean after Reachability.lean to use this
proof in place of the earlier depth-ten witness.

Replacing the depth-ten recursion with the reverse checker let the
combined 42,845-byte local source verify all seven witnesses in
161.15 seconds under the 6 GiB cgroup cap with swap disabled. The
axiom audit passed. The submission preview is 41,035 bytes and uses
the reduction module from PR #168638 at blob
`f155a944c36c1a1c4e8ee2d262d5c74f0a7d05fe`, verified against the
PR file list. Its separate check against the imported H3 is pending.

The platform linter accepted the H3 preview at
`proofs/oeis-a383586.R1.H3.lean` in a local workspace with the
proposed reduction. It recognized the step and the exact theorem
`OMA.R_oeis_a383586_R1.H3`. PR #168638 is still open.

The staged [H3 proof](../../proofs/oeis-a383586.R1.H3.lean) passed
the platform linter and checked against the exact proposed reduction
in 164.96 seconds under the 6 GiB cap with swap disabled. The audit
of `OMA.solution` found only `propext`, `Classical.choice`, and
`Quot.sound`. The proof SHA-256 is
`6b120a256765d8859441ea25bf12cbf87cb4dbe8027c04eed6e6f9e480a80803`.

**Filing closed on December 14.** The [R1 on upstream main](https://github.com/lefttosolve2/open-math-agents/blob/651fb9fb880c4dd4cca90a0c73a649acead02401/reductions/oeis-a383586.R1.lean#L179-L190)
has blob `c75a51d254` and declares only H1 and H2. The official linter
rejects this preview because R1 does not declare H3. Keep the seven
witnesses for reuse. They cover only the far tails of the merged H2,
which also needs the intervening totals. The preview cannot be filed
under that hypothesis by renaming it.

In the same proposed reduction, H1 asks for exact diameters at the
listed totals for depths four through ten. H2 asks for obstructions
between each listed total and the start of its infinite tail. The
existing exact maxima through seven cover those four depths for both
hypotheses. The unverified endpoint and finite-interval cases are at
depths eight through ten. The checked H3 proof covers the separate
infinite-tail witnesses.

[DepthNineEndpointLower.lean](DepthNineEndpointLower.lean) checks
29 six-pour branches for the published witness at total 3,440 and
assembles them directly in the reachability proposition. Scaling by
two proves that total 6,880 does not have diameter at most eight.
Lean checked the branches and assembly under the 6 GiB cap. Append
the fragment after TupleReachability.lean with its usual dependencies.
The upper bound at 6,880 remains open in Lean.

[DepthEightObstructionAssembly.lean](DepthEightObstructionAssembly.lean)
combines both upper-range families, scaling, and the infinite tail.
For the eight-pour obstruction above 2,876, its only remaining
hypothesis is the base case for totals below 22,688 with no proper
divisor above 2,876. Lean checked the assembly and its axiom audit.
Append it after DepthEightFiniteAssembly.lean, the two complete
family modules, and DepthEightTailBranches.lean.

The same assembly now takes the three lower-range family soundness
theorems and a witness for each of the 3,998 residual totals directly.
Lean checked this form as well. Include DepthEightLowCoverage.lean
and DepthEightResidualMask.lean before the assembly.

[DepthEightResidualBatch.lean](DepthEightResidualBatch.lean) proves
that a checked list of tuples supplies an obstruction at every
total represented by the list. Append it after TupleReachability.lean.
A standalone direct kernel evaluation of the next residual witness,
at total 2,928, terminated under the 6 GiB cap. The remaining residual
checks still need a more efficient certificate.

[DepthEightLowFamily0Assembly.lean](depth-seven-family-one/DepthEightLowFamily0Assembly.lean)
proves the first lower-range family soundness on 4,967–22,681
assuming all 4,259 node checks. Lean verified the assembly, including
the root's depth, bounds, and affine amounts. The full theorem passed
its axiom audit with only `propext`, `Classical.choice`, and `Quot.sound`.

[DepthTenEndpointLower.lean](DepthTenEndpointLower.lean) checks
149 six-pour branches for the published witness at total 8,748 and
assembles them directly in the reachability proposition. Scaling by
two proves that total 17,496 does not have diameter at most nine.
Lean checked the branches and assembly under the 6 GiB cap. Append
the fragment after TupleReachability.lean with its usual dependencies.
The upper bound at 17,496 remains open in Lean.

[DepthEightLowFamily0Prefix3840.lean](depth-seven-family-one/DepthEightLowFamily0Prefix3840.lean)
combines the verified first 3,840 nodes of the lower-range family
into one Lean theorem. The final assembly can use this theorem and
the checks for nodes 3,840 through 4,258.

Lean also checked that every selected total in the first lower-range
mask lies within its certificate root's interval, 4,967–22,681.
The final assembly uses this bound to apply the family theorem
directly to mask membership.

Lean checked the conditional assemblies for the
[second](depth-seven-family-one/DepthEightLowFamily1Assembly.lean) and
[third](depth-seven-family-one/DepthEightLowFamily2Assembly.lean)
lower-range families. They verify the root data and show that the masks
lie within 4,215–22,637 and 4,905–21,857, respectively. Their obstruction
theorems require the lists of 3,850 and 3,611 node checks.
Lean verified all 3,850 nodes of the second lower-range family and its
[assembled theorem](depth-seven-family-one/DepthEightLowFamily1Complete.lean).
The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

[DepthEightResidual2928.lean](DepthEightResidual2928.lean) certifies a
residual witness at total 2,928. Splitting the first two pours leaves
29 distinct six-pour checks. Lean verified the checks and the assembled
obstruction. Append the fragment after TupleReachability.lean.

[DepthEightResidual2929To2932.lean](DepthEightResidual2929To2932.lean)
extends the split verification to four more residual totals. This local
check took 212.62 seconds and peaked at 17,020,196 KiB for 118 distinct
six-pour leaves. The same layout exceeds the submission memory limit.
Append the fragment after TupleReachability.lean.

Lean verified all 3,611 nodes of the third lower-range family and its
[assembled theorem](depth-seven-family-one/DepthEightLowFamily2Complete.lean).
The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

For 53 residual totals, the fixed triple `(89, 211, 817)` gives a shared
affine certificate. Checking the last two pours directly leaves 3,334
stored nodes. Lean verified the [node data and conditional assembly](depth-seven-family-one/DepthEightResidualCutoffTwoAssembly.lean).
The first 2,432 node checks passed under the 6 GiB cap with swap disabled.
The obstruction theorem for these totals requires the remaining checks.

## Sorted tiles for the three remaining endpoints

[SortedTiles.lean](SortedTiles.lean) uses the 128-cube layout from
[@sashaMSU’s merged proof](https://github.com/lefttosolve2/open-math-agents/blob/25129b6d8c682056a51fa5b4418786cef4a07025/proofs/oeis-a383586.R1.H1.R2.H1.lean)
and permutation invariance from R1. Sort the four amounts and keep the
largest implicit. A tile with indices x ≤ y ≤ z intersects the sorted
simplex exactly when 128(x + y + 2z) ≤ S. The lower corner witnesses
sufficiency. Lean verified the row bounds, counts, bit-address uniqueness
at fixed total, sorting after each pour, and transfer from tile coverage
to the original diameter upper bound.

| Total | Tiles | Dense bytes per layer |
| ---: | ---: | ---: |
| 2,876 | 136 | 35,651,584 |
| 6,880 | 1,350 | 353,894,400 |
| 17,496 | 19,464 | 5,102,370,816 |

Each tile uses 128³ bits. These are storage calculations, excluding Lean
overhead. Two dense layers at 17,496 already require 9.50 GiB. A checker
would need to stream or compress the layers and verify the actual moves
and coverage. The endpoint lower bounds also remain separate obligations.
The local Lean check used the statement and R1 as imported modules under
the 7 GiB cap. The audited theorems use only standard axioms.

### Reusing storage between layers

[Sweep.lean](Sweep.lean) verifies a decreasing sweep of the first tile
index. Compile SortedTiles as a module before checking Sweep. While
processing slice x, every unfinished state has smallest amount below
128(x+1). The old minimum vessel can at most double in a pour. Sorting
the result therefore gives a first tile index at most 2x+1. Old slices
above that index can be released. The new layer occupies slices from x
upwards, including the whole slice in progress.

The receiver doubles, so a successor has an even entry. For even totals,
three odd stored amounts would force a fourth odd amount. Thus intermediate
tiles need only seven of the eight equally sized parity classes. The
final pass checks every class and can discard each output immediately.
The Lean theorem `readSweep` gives the original reachability recurrence
using a table required to be correct only on the retained entries.

| Total | Peak live tiles | Packed payload in MiB |
| ---: | ---: | ---: |
| 2,876 | 225 | 49.22 |
| 6,880 | 1,944 | 425.25 |
| 17,496 | 26,321 | 5,757.72 |

Lean verified the slice ranges and peak counts. Each retained tile costs
7 × 128³ / 8 bits. These are payload estimates for a proposed evaluator.
The largest case leaves about 1.38 GiB for Lean, indexing and temporary
data under the 7 GiB limit. Actual reclamation, runtime and the
reachability tables themselves remain unverified.

### Exact minimum rows

[sweep.cpp](sweep.cpp) replaces slabs of width 128 with individual
minimum amounts a. It releases old slices above 2a. For fixed a,b, the
third coordinate ranges from b to ⌊(S−a−b)/2⌋. When a and b are both
odd, only b+1, b+3, … are stored. [Sweep.lean](Sweep.lean) proves the
exact cutoff (`liveRow`) and both directions of this indexing rule
(`pack`, `unpack`). These lemmas do not verify the C++ implementation.

From the repo root, with the cap enabled, run

```sh
g++ -std=c++17 -O3 -Wall -Wextra problems/a383586/sweep.cpp -o /tmp/vessel-sweep
scripts/capped.sh /tmp/vessel-sweep test
scripts/capped.sh /usr/bin/time -v /tmp/vessel-sweep 2876
```

The test compared every sorted state at all even totals 2–64 and depths
0–5 with direct recursion over labeled pours. At 2,876 the sweep took
46.71 seconds and peaked at 29,340 KiB RSS. It reproduced 165,577,386
states reachable within seven pours and all 166,060,800 within eight.
One state still missing at seven was (1, 892, 958, 1025).
[DepthEightLower.lean](DepthEightLower.lean) already proves the lower
bound with another witness.

For a storage estimate, round each slice's summed row lengths up to a
multiple of 64 bits. Maximize the sum of slices 0 through 2a of the old
layer plus slices a through ⌊S/4⌋ of the new one. The resulting bit
arrays alone occupy 23,621,536 bytes at 2,876, 322,180,752 at 6,880 and
5,290,086,104 at 17,496. Only the first endpoint was run with this
implementation. Verifying the upper bounds in the Lean kernel remains open.
