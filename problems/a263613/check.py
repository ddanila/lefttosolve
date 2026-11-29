"""Exhaustively enumerate base-four palindromic cubes by root width."""

import argparse

from flint import fmpz

def reverse_base4(value, digits):
    reverse=0
    for _ in range(digits):
        reverse=(reverse<<2)|(value&3)
        value>>=2
    return reverse

def palindrome_cubes(root_digits):
    s=(root_digits+1)//2
    modulus=4**s
    inverse_exponent=pow(3,-1,modulus//2)
    lo_root, hi_root=4**(root_digits-1),4**root_digits-1
    for length in (3*root_digits-2,3*root_digits-1,3*root_digits):
        scale=4**(length-s)
        # Prefix values whose cube interval meets this root width.
        prefix_low=max(4**(s-1),lo_root**3//scale)
        prefix_high=min(modulus-1,hi_root**3//scale)
        for prefix in range(prefix_low,prefix_high+1):
            if (prefix>>(2*(s-1)))%2==0:
                continue
            suffix=reverse_base4(prefix,s)
            residue=pow(suffix,inverse_exponent,modulus)
            lower=max(lo_root,int(fmpz(prefix*scale-1).root(3))+1)
            upper=min(hi_root,int(fmpz((prefix+1)*scale-1).root(3)))
            first=lower+(residue-lower)%modulus
            for x in range(first,upper+1,modulus):
                cube=x**3
                if cube==reverse_base4(cube,length):
                    yield x

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first_width", type=int)
    parser.add_argument("last_width", type=int)
    args = parser.parse_args()
    if not 1 <= args.first_width <= args.last_width:
        parser.error("require 1 <= first_width <= last_width")
    for width in range(args.first_width, args.last_width + 1):
        results = sorted(palindrome_cubes(width))
        expected = [1] if width == 1 else [4 ** (width - 1) + 1]
        if results != expected:
            raise SystemExit(f"Unexpected roots at width {width}: {results}")
        print(width, results, flush=True)


if __name__ == "__main__":
    main()
