"""Check an obstruction to using large powers of five in the multiplier proof."""

def polygonal(k):
    return k * (5*k - 3) // 2

B = 5**25
J = 8192
even, odd = 8254, 8207
mod = 2**16
x = ((3 * pow(5, -1, 2*mod) - B*(even+odd)) // 2) % mod + mod * 10**5

# Choose n just above P(BJ) with prescribed binary and 5-adic roots.
n = polygonal(B*J) + 1
period = 1
for residue, modulus in [(polygonal(x-B), B*5**6),
                         (polygonal(x+B*even), mod), (2, 9*49)]:
    n += ((residue-n)*pow(period, -1, modulus) % modulus)*period
    period *= modulus
assert (n-polygonal(x+B*odd)) % mod == 0
assert 10**8 <= n < polygonal(x+B*J) and n % 9 != 0 and n % 49 != 1
assert 0 <= x < B
print('n =', n)
count = 0
for j in range(J):
    k = x+B*j
    m = n-polygonal(k)
    assert m > 0 and m % B == 0
    q = 1
    for p in (2, 5):
        while m % (q*p) == 0:
            q *= p
    # q is the largest 2,5-smooth divisor. sigma(q) < 5q/2.
    assert 2*m > q*(5*q+2)
    count += 1
print(count, 'indices excluded')
