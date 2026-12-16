"""Exact bounded binomial ratio search. See Lattice.md."""
from math import comb


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def reduce_basis(u, v):
    while True:
        if dot(u, u) > dot(v, v):
            u, v = v, u
        d = dot(u, u)
        q = (2*dot(u, v) + d) // (2*d)
        if not q:
            return u, v
        v = (v[0] - q*u[0], v[1] - q*u[1])


def root_upper(ratio, k, scale):
    lo, hi = scale, 3*scale
    target = ratio * scale**k
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**k < target:
            lo = mid
        else:
            hi = mid
    return hi


def points(k, n, scale, root):
    # Scaled coordinates (width*scale*A, n²*(root*A-scale*B)).
    width = 12*k + 2
    unit = width*scale
    u, v = reduce_basis((unit, n*n*root), (0, -n*n*scale))
    box = ((n*unit, (2*n-1)*unit), (0, n*unit))
    area = abs(det(u, v))
    limit = (abs(u[0]) + 2*abs(u[1])) * n*unit // area
    for j in range(-limit, limit+1):
        radius = (abs(v[0]) + 2*abs(v[1])) * n*unit // area
        left, right = -radius, radius
        for c, offset, (low, high) in zip(u, v, box):
            low -= j*offset
            high -= j*offset
            if c < 0:
                c, low, high = -c, -high, -low
            if c:
                left = max(left, -((-low)//c))
                right = min(right, high//c)
            elif not low <= 0 <= high:
                right = left-1
                break
        for i in range(left, right+1):
            a = (i*u[0]+j*v[0])//unit
            b = (root*a - (i*u[1]+j*v[1])//(n*n))//scale
            yield a, b


def scan(ratio, k, bits):
    assert 2 <= ratio <= 25 and k >= 3
    scale = 1 << (2*bits)
    root = root_upper(ratio, k, scale)
    for power in range(k.bit_length()-1, bits):
        for x, y in points(k, 1 << power, scale, root):
            if x < k+1 or y < x+2*k or (x+k-1)%2 or (y+k-1)%2:
                continue
            a, b = (x+k-1)//2, (y+k-1)//2
            if comb(b, k) == ratio*comb(a, k):
                yield a, b


if __name__ == '__main__':
    for ratio in (4, 25):
        for k in range(3, 41):
            hits = list(scan(ratio, k, 128))
            print(ratio, k, hits, flush=True)
