"""Independent exhaustive necklace counts; standard library only.

This is a finite sanity check, not a proof for arbitrary n.
Run from any directory: python3 problems/a185378/explore.py
"""
import json
from pathlib import Path


def rotations(w, length):
    mask = (1 << length) - 1
    return {((w << r) | (w >> (length - r))) & mask
            for r in range(length)}


def reverse(w, length):
    result = 0
    for _ in range(length):
        result = 2 * result + (w & 1)
        w >>= 1
    return result


def count(n):
    length = 2 * n
    seen = set()
    necklaces = achiral = palindromic = single = double = 0
    for w in range(1 << length):
        if w in seen:
            continue
        orbit = rotations(w, length)
        seen.update(orbit)
        necklaces += 1
        achiral += reverse(w, length) in orbit
        pals = sum(reverse(v, length) == v for v in orbit)
        assert pals <= 2
        palindromic += pals > 0
        single += pals == 1
        double += pals == 2
    odd = n
    while odd % 2 == 0:
        odd //= 2
    target = 2**n - 2**((odd - 1) // 2)
    assert achiral == 3 * 2**(n - 1)
    assert single == 2**((odd + 1) // 2)
    assert single + 2 * double == 2**n
    assert achiral - palindromic == target
    return dict(n=n, necklaces=necklaces,
        achiral=achiral, with_palindrome=palindromic,
        single_palindrome=single, two_palindromes=double,
        a185378=target)


def main():
    rows = [count(n) for n in range(1, 10)]
    assert [r['a185378'] for r in rows] == [1, 3, 6, 15, 28, 62, 120, 255, 496]
    report = dict(method='exhaustive rotation orbits of all binary words',
                  maximum_beads=18, rows=rows)
    path = Path(__file__).resolve().parent / 'reviews/enumeration.json'
    path.write_text(json.dumps(report, indent=2) + '\n')
    print('PASS: n=1..9; orbit counts, palindrome multiplicities and conjecture')


if __name__ == '__main__':
    main()
