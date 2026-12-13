"""Rigorous forward orbit check for A094077, using integer interval arithmetic."""
from math import isqrt


def orbit(steps):
    scale = 1 << 96
    a = isqrt(scale**2 // 2)
    x, y = 4, 2
    lo, hi = 4*a - 2*scale, 4*(a+1) - 2*scale
    evens = 0
    for i in range(1, steps+1):
        if x % 2 == 0:
            evens += 1
            x, y = x+y, y+x//2
            lo, hi = lo*(scale-a-1)//scale, -(-hi*(scale-a)//scale)
        else:
            if hi+a+1 < scale:
                carry = 0
            elif lo+a >= scale:
                carry = 1
            else:
                raise ArithmeticError(f"unresolved carry at {i}")
            x, y = y+carry, x//2
            lo, hi = (scale//2 + carry*a + ((-hi*(a+1))//scale),
                      scale//2 + carry*(a+1) - (lo*a//scale))
        if not (0 <= lo <= hi < scale):
            raise ArithmeticError(f"unresolved interval at {i}")
        if x == 4:
            raise ArithmeticError(f"return at {i}")
        if i <= 2000 or i % 100000 == 0:
            exact = isqrt((x*scale)**2 // 2)
            assert y*scale + lo <= exact < y*scale + hi
    print(steps, "steps without return,", evens, "even branches,", x.bit_length(), "final bits")


if __name__ == "__main__":
    orbit(1_000_000)
