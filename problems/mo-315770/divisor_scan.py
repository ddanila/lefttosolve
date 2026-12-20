"""Count inputs surviving simultaneous shifted prime tests, without testing integrality."""
from math import isqrt


def scan(limit):
    largest = [0] * (limit + 2)
    for p in range(2, limit + 2):
        if not largest[p]:
            for i in range(p, limit + 2, p):
                largest[i] = p

    # 0 = smooth at n+1, 1 = exceptional at n+1, 2 = eliminated at n+1.
    status = bytearray(limit + 1)
    eliminated = bytearray(limit + 1)
    for m in range(1, limit + 1):
        q = largest[m + 1]
        if q < 3 or q**3 <= 3*m:
            continue
        x = (1 + isqrt(1 + 8*(m + 1))) // 4
        if x % q == 0 and x * (2*x - 1) == m + 1:
            status[m] = 1
            continue
        status[m] = 2
        for c in range(1, min(q - 1, limit // m, isqrt((q**3 - 1) // (3*m))) + 1):
            eliminated[c*m] = 1
    # Q = p^a, a >= 2. At m+1 divisible by Q the admissible
    # complements satisfy 3*c^2*m < p*Q^2 and c < Q.
    stronger = eliminated.copy()
    for p in range(2, isqrt(limit+1)+1):
        if largest[p] != p:
            continue
        q = p*p
        while q <= limit+1:
            for m in range(q-1, limit+1, q):
                if 3*m >= p*q*q:
                    break
                x = (1 + isqrt(1 + 8*(m + 1))) // 4
                if x % q == 0 and x * (2*x - 1) == m + 1:
                    continue
                last = min(q-1, limit//m, isqrt((p*q*q-1)//(3*m)))
                for c in range(1, last+1):
                    stronger[c*m] = 1
            q *= p
    for label, code in [('smooth', 0), ('exceptional', 1), ('excluded', 2)]:
        group = [n for n in range(1, limit + 1) if status[n] == code]
        print(label, len(group), 'removed', sum(eliminated[n] for n in group))
        print('additional prime-power exclusions', sum(stronger[n]-eliminated[n] for n in group))
        if code == 1:
            print('first prime-power survivors', [n for n in group if not stronger[n]][:10])


if __name__ == '__main__':
    scan(1_000_000)
