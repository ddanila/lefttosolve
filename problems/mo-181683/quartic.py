"""Enumerate convergents to the positive root in (1, sqrt(2)) by integer signs."""
import argparse


def form(h, c, x):
    return (x*x + (c+h*x)**2)*(c*c-x*x) - h*h*x**4


def convergents(h, bound):
    # Previous and current convergents, starting with infinity and 1.
    a, b, c, x = 1, 0, 1, 1
    sign = 1
    while x <= bound:
        yield c, x
        cap = (bound-b)//x
        if not cap:
            return

        def stays(k):
            return sign * form(h, a+k*c, b+k*x) > 0

        lo, hi = 0, 1
        while hi <= cap and stays(hi):
            lo, hi = hi, 2*hi
        hi = min(hi, cap+1)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if stays(mid):
                lo = mid
            else:
                hi = mid
        if lo == cap:
            # At the cap we may have landed on the next convergent.
            # Test that last candidate even if its true coefficient is larger.
            yield a+lo*c, b+lo*x
            return
        if not lo:
            raise ArithmeticError("unexpected zero partial quotient")
        a, b, c, x = c, x, a+lo*c, b+lo*x
        sign = -sign


def search(h, bound):
    for c, x in convergents(h, bound):
        gap = c*c-x*x
        if 0 < gap < x*x and gap % h**3 == 0 and h**4 < 17*gap:
            value = form(h, c, x)
            if abs(value) == h*h:
                yield c, x, value//(h*h)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_h", type=int)
    parser.add_argument("max_x", type=int)
    args = parser.parse_args()
    if args.max_h < 3 or args.max_x < 1:
        parser.error("require max_h >= 3 and max_x >= 1")
    hits = 0
    for h in range(3, args.max_h+1):
        for c, x, e in search(h, args.max_x):
            print(h, x, c, e)
            hits += 1
    print(f"h <= {args.max_h}, x <= {args.max_x}, hits = {hits}")
