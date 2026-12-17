"""Generate Lean interval certificates for simultaneous small digits."""
from bisect import bisect_left
import sys

bases = (3, 5, 7, 11)


def certificate(start, end):
    powers = []
    for tag, base in enumerate(bases):
        power = base
        exponent = 1
        while power < 2*end:
            assert exponent < 65536
            powers.append((power, 4*exponent + tag))
            power *= base
            exponent += 1
    powers.sort()
    rows = []
    x = start
    count = 0
    while x < end:
        best = 0
        for j in range(bisect_left(powers, (2*x+1,))-1, -1, -1):
            q, code = powers[j]
            if q <= 2*best:
                break
            r = x % q
            if 2*r >= q and q-r > best:
                best, choice = q-r, code
        if not best:
            raise ValueError(f'Uncovered integer {x}')
        if count % 64 == 0:
            rows.append(0)
        rows[-1] |= choice << (18*(count % 64))
        x += best
        count += 1
    return rows, count


def emit(name, start, end, expr, start_expr):
    rows, count = certificate(start, end)
    print(f'-- {count} jumps')
    print(f'private def {name} : List ℕ := [')
    print(',\n'.join(f'  {row:#x}' for row in rows) + ']')
    print(f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem {name}Bound : {expr} ≤ replay {start_expr} {name} := by decide +kernel
''')


digits = int(sys.argv[1])
print('import Jump\nnamespace DigitGaps')
emit('early', 2, 3160, '3160', '2')
start, label = 3161, '3161'
parts = []
for k in range(500, digits+500, 500):
    end = min(k, digits)
    name = f'part{end}'
    emit(name, start, 10**end, f'10^{end}', label)
    parts.append(name)
    start, label = 10**end, f'(10^{end})'
print(f'''theorem verified (n : ℕ) (bound : n < 10^{digits})
    (h3 : Small 3 n) (h5 : Small 5 n) (h7 : Small 7 n) (h11 : Small 11 n) :
    n = 0 ∨ n = 1 ∨ n = 3160 := by
  by_cases lo : n < 2
  · omega
  have a := earlyBound.trans (sound h3 h5 h7 h11 (by omega : 2 ≤ n) early)
  by_cases top : 3161 ≤ n
  case neg => omega''')
for name in parts:
    print(f'  have top := {name}Bound.trans (sound h3 h5 h7 h11 top {name})')
print('''  exact (bound.not_ge top).elim

end DigitGaps
#print axioms DigitGaps.verified''')
