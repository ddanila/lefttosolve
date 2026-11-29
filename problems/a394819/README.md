# A394819 Faro shuffle counts

The OEIS entry gives two empirical assertions. One predicts strict
growth as block size increases through the first (n-1) sizes.
The other predicts saturation from size (n-1) onward. The
platform displays the saturation formula. [OEIS A394819](https://oeis.org/A394819) · [Left to Solve](https://lefttosolve.com/p/oeis-a394819)

The reference program accepts both divisibility directions. Its
example also uses the direction absent from the prose definition.
The default enumeration follows the program. The
`--right-divides-left` flag reproduces the prose definition.

Each leaf in an expression repeats a distinct label. Operations
preserve the card order within each block, so a label word
determines the full permutation. Canonicalize each word by assigning
labels in order of first appearance. Relabeling acts freely because
every label occurs, so the full number of permutations is the
canonical count multiplied by (n!). Every expression splits at
its top into two smaller expressions. The canonical words of the
children suffice because their label sets are disjoint and all
relabelings commute with both operations.

- `python3 check.py 9 6 7 8 9` gives canonical counts
  41,430, 41,430, 41,860, 41,860. Enumeration of all ordered
  expression trees independently gave identical sets for sizes 6 and 7.
- `python3 check.py 11 8 9 10 11 12` gives canonical counts
  910,999, 910,607, 919,619, 919,619, 919,619. This is a drop before
  the claimed saturation size.
- `python3 check.py 3 2 --right-divides-left` gives 30 permutations,
  whereas the program convention gives 36, matching the data field.

The finite calculations refute strict growth under the program
convention. The saturation threshold still agrees with the checked
values through eleven blocks. A uniform proof or a counterexample for
the threshold remains open in this audit.
