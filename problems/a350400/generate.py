"""Generate A350400 H1 from the published OEIS b-file witnesses."""
import argparse
from math import isqrt
from pathlib import Path

HERE = Path(__file__).parent
WIDTH = 4096
BATCH = 16
LAST = 1000
RANGES = ((0, 543), (544, 735), (736, 879), (880, 1000))
SUBRANGES = {3: ((736, 815), (816, 879)), 4: ((880, 943), (944, 1000))}


def witnesses(path):
    pairs = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
             if line.strip() and not line.lstrip().startswith('#')]
    if [n for n, _ in pairs] != list(range(LAST + 1)):
        raise ValueError(f'expected each index from 0 to {LAST} in order')
    if any(k <= 0 for _, k in pairs):
        raise ValueError('witnesses must be positive')
    return [k for _, k in pairs]


def prime_sieve(stop):
    flags = bytearray(b'\x01') * stop
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(stop - 1) + 1):
        if flags[p]:
            flags[p * p::p] = b'\x00' * ((stop - 1 - p * p) // p + 1)
    return flags


def emit_sieve(flags, bound, size):
    cap = len(flags)
    factors = [p for p in range(bound + 1) if flags[p]]
    print(f'''open A350400Certificate

private def primeFactors : List ℕ := {factors}
private def mask : ℕ := cm {cap} primeFactors
private theorem sieveChecked : sieveOK {cap} {bound} primeFactors = true := by decide +kernel''')
    for j in range(size):
        start = j * WIDTH
        primes = [p for p in range(start, start + WIDTH) if flags[p]]
        print(f'\nprivate def primes{j} : List ℕ := [')
        for offset in range(0, len(primes), 16):
            line = primes[offset:offset + 16]
            print('  ' + ', '.join(map(str, line)) + (']' if offset + len(line) == len(primes) else ','))
        print(f'''set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem covered{j} : (List.range' {start} {WIDTH}).filter (primeBit mask) = primes{j} := by
  have h : withVal mask (fun m => (List.range' {start} {WIDTH}).filter (primeBit m)) = primes{j} := by
    decide +kernel
  simpa only [withVal_eq] using h''')
    names = ', '.join(f'primes{j}' for j in range(size))
    print(f'''
private def blockTable : Array (List ℕ) := #[{names}]

private theorem cover (i : ℕ) (hi : i < {size}) :
    (List.range' (i * {WIDTH}) {WIDTH}).filter (primeBit mask) = blockTable[i]! := by
  interval_cases i''')
    for j in range(size):
        print(f'  · exact covered{j}')


def emit_witnesses(values, cap, size, first, target, batch_size):
    print(f'''
private def batchOK (mask start len : ℕ) (ks : Array ℕ) : Bool :=
  allBelow (fun i => witnessOK {cap} mask {WIDTH} {size} (fun j => blockTable[j]!) (start + i) ks[i]!) len

private theorem batch_sound {{start len : ℕ}} {{ks : Array ℕ}}
    (check : withVal mask (fun m => batchOK m start len ks) = true)
    (n : ℕ) (hl : start ≤ n) (hu : n < start + len) :
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a350400.b k = n := by
  rw [withVal_eq, batchOK, allBelow_spec] at check
  have h := check (n - start) (by omega)
  rw [Nat.add_sub_of_le hl] at h
  exact witnessOK_sound sieveChecked (by decide) cover h''')
    starts = list(range(0, len(values), batch_size))
    for j, offset in enumerate(starts):
        batch = values[offset:offset + batch_size]
        start = first + offset
        print(f'''
private def witnessBatch{j} : Array ℕ := #[{', '.join(map(str, batch))}]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked{j} : withVal mask (fun m => batchOK m {start} {len(batch)} witnessBatch{j}) = true := by
  decide +kernel''')
    intro = 'n hlo hn' if first else 'n hn'
    first_group = first // batch_size
    last_group = first_group + len(starts) - 1
    print(f'''
theorem OMA.solution : {target} := by
  intro {intro}
  obtain ⟨j, hjl, hju, hl, hu⟩ :
      ∃ j : ℕ, {first_group} ≤ j ∧ j ≤ {last_group} ∧ j * {batch_size} ≤ n ∧ n < (j + 1) * {batch_size} :=
    ⟨n / {batch_size}, by omega, by omega, by omega, by omega⟩
  interval_cases j''')
    for j in range(len(starts)):
        print(f'  · exact batch_sound checked{j} n (by omega) (by omega)')


def main(path, part, subpart, batch_size):
    module = 'R_oeis_a350400_R1'
    hypothesis = 1
    first, last = 0, LAST
    if part:
        module += '_H1_R1'
        hypothesis = part
        first, last = RANGES[part - 1]
    if subpart:
        module += f'_H{part}_R1'
        hypothesis = subpart
        first, last = SUBRANGES[part][subpart - 1]
    values = witnesses(path)[first:last + 1]
    cap = 2 * max(values) + 1
    width_count = max(values) // WIDTH + 1
    flags = prime_sieve(cap)
    if width_count * WIDTH > cap:
        raise ValueError('prime blocks extend beyond the sieve')
    candidates = [p for p in range(max(values) + 1) if flags[p]]
    for n, k in enumerate(values, first):
        actual = sum(flags[2 * k - p] and flags[-p * p % (2 * k)]
                     for p in candidates if p <= k)
        if actual != n:
            raise ValueError(f'witness {k} gives {actual} instead of {n}')
    template = (HERE / 'sieve.lean.in').read_text()
    template = template.replace('import OMAReductions.R_oeis_a350400_R1', f'import OMAReductions.{module}', 1)
    print(template)
    emit_sieve(flags, isqrt(cap - 1), width_count)
    emit_witnesses(values, cap, width_count, first, f'OMA.{module}.H{hypothesis}', batch_size)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('b_file', type=Path)
    parser.add_argument('--part', type=int, choices=range(1, 5), help='generate one range of the reduction')
    parser.add_argument('--subpart', type=int, choices=(1, 2), help='generate half of range 3 or 4')
    parser.add_argument('--batch-size', type=int, choices=(1, 2, 4, 8, 16), default=BATCH)
    args = parser.parse_args()
    if args.subpart and args.part not in SUBRANGES:
        parser.error('--subpart requires --part 3 or --part 4')
    main(args.b_file, args.part, args.subpart, args.batch_size)
