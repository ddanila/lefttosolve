"""Small certificates for long exact finite windows. No primality assumptions in verify."""
from math import gcd, prod
from event_power import data


def contrast(y):
    return y[-1]-2*y[-13]+y[-25]-y[-2]+2*y[-14]-y[-26]


def adverse(y):
    if len(y)>=26 and not contrast(y):
        return False
    if len(y)>=5:
        _,d = data(y[-7:])
        if abs(d[-1]) <= y[-5]**2:
            return False
        if len(d)==3 and d[0]*d[2]==d[1]**2:
            return False
    return True


def candidates(start):
    # A heuristic filter only. Every congruence is checked directly.
    p = start+((3-start)%4)
    while True:
        if all(p%i for i in (3,5,7,11,13,17,19,23,29,31,37)) and pow(2,p-1,p)==1:
            yield p
        p += 4


def backward(y,next_height):
    p = y[-1]
    states = {-next_height%p}
    for x,z in reversed(list(zip(y,y[1:]))):
        previous = set()
        for v in states:
            delta = (z*z+4*x*v)%p
            t = pow(delta,(p+1)//4,p)
            if t*t%p == delta:
                previous.update(((-z+s)*((p+1)//2))%p for s in (t,-t))
        if not previous:
            return None
        states = previous
    return (min(states)+y[1])*pow(y[0],-1,p)%p


def build(edges=64):
    size = 5*edges+128
    base = 1<<size
    gap = 1<<(size-2*edges-36)
    y = [next(candidates(base)),next(candidates(base+gap))]
    residues = []
    for j in range(1,edges+1):
        for trial,z in enumerate(candidates(y[-1]+(1+j%3)*gap)):
            if trial>2000:
                raise RuntimeError(('search exhausted',j))
            if gcd(prod(y),z)!=1 or not adverse(y+[z]):
                continue
            t = backward(y,z)
            if t is not None:
                residues.append(t)
                y.append(z)
                break
    return size+2,y,residues


def verify(n,y,residues):
    """Certify CRT integrality and a dyadic error majorant without expanding the inputs."""
    k = len(residues)
    assert len(y)==k+2 and n>=10 and min(y)>0 and max(y)<2**n
    assert all(gcd(x,z)==1 for i,x in enumerate(y) for z in y[:i])
    assert all(adverse(y[:j]) for j in range(5,k+3))
    assert all(0<z-x and (z-x)*2**(2*k+30)<x for x,z in zip(y,y[1:]))
    for j,t in enumerate(residues,1):
        p = y[j]
        state = (t*y[0]-y[1])%p
        for i in range(j):
            state = state*(state+y[i+1])*pow(y[i],-1,p)%p
        assert (state+y[j+1])%p==0
    M = prod(y[1:-1])
    assert M.bit_length()+2*k+32 < 2**n
    # Error in b_i/A_{n+i} is bounded by E/2^(2k+30).
    # If |e|<=1, |(1+e)^2-1| <=3|e|. Denominator and additive terms cost <=3 units.
    E = 1
    for _ in range(k):
        E = 3*E+3
        assert E*2**20 < 2**(2*k+30)
    return k-23,k-4,k-2


if __name__ == '__main__':
    import json
    from pathlib import Path
    args = build()
    print(args[0], verify(*args))
    Path('clean_contrast.json').write_text(json.dumps(args,indent=2)+'\n')
