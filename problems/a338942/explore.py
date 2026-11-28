"""Exact greedy enumeration independent of the Lean model and recurrence."""
from pathlib import Path
import json
HERE = Path(__file__).resolve().parent

def bfile():
    return dict(tuple(map(int,line.split())) for line in
                (HERE/'sources/b338942.txt').read_text().splitlines()
                if line.strip() and not line.startswith('#'))

def next_digit_term(a, used):
    # First find an unused witness by appending digits to a.
    scale = 10
    while True:
        lo = a*scale
        z = lo + (-lo) % 3
        while z < lo+scale and z//3 in used:
            z += 3
        if z < lo+scale:
            best = z//3
            break
        scale *= 10
    # Every occurrence in 3*k has the form prefix*10^(d+s)+a*10^s+suffix.
    # Enumerate all such intervals below our witness, in exact integers.
    digits = 10**len(str(a))
    suffix_scale = 1
    while a*suffix_scale <= 3*best:
        prefix = 0
        while True:
            lo = (prefix*digits+a)*suffix_scale
            if lo > 3*best:
                break
            hi = min(lo+suffix_scale-1, 3*best)
            z = lo + (-lo) % 3
            while z <= hi and z//3 in used:
                z += 3
            if z <= hi:
                best = min(best, z//3)
            prefix += 1
        suffix_scale *= 10
    assert best not in used and str(a) in str(3*best)
    return best


def digit_check():
    terms, used = [1], {1}
    for _ in range(999):
        nxt = next_digit_term(terms[-1], used)
        # Independent brute-force comparison for the small initial steps.
        if len(terms) < 40:
            brute = next(k for k in range(1, nxt+1)
                         if k not in used and str(terms[-1]) in str(3*k))
            assert brute == nxt
        terms.append(nxt)
        used.add(nxt)
    data = bfile()
    assert all(terms[n-1] == value for n, value in data.items())
    assert all(terms[n-1] == 100*terms[n-17] for n in range(222, 1001))
    return dict(terms_checked=1000, bfile_terms=len(data),
                recurrence_range=[222, 1000],
                last_failure=max(n for n in range(17,1001)
                                 if terms[n-1] != 100*terms[n-17]),
                cycle_seed_206_to_221=terms[205:221])



def semantic_check():
    # Arithmetic substring definition versus Python strings, including zero suffixes.
    count = 0
    for a in range(1,100):
        D = 10**len(str(a))
        for b in range(1,1000):
            v, found = b, False
            while v:
                if v % D == a:
                    found = True
                v //= 10
            assert found == (str(a) in str(b))
            count += 1
    return count

if __name__ == '__main__':
    result = digit_check()
    result['arithmetic_vs_string_pairs'] = semantic_check()
    print(json.dumps(result,indent=2))
