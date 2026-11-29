from functools import lru_cache

def phase_certificate(n):
    def val(x,p):
        count=0
        while x%p==0:
            x//=p
            count+=1
        return count
    b=n%5
    start=(val(n*n-1,2)+1 if b==0 else
           val(n-1 if b==1 else n+1 if b==4 else n*n+1,5)+2)

    def capped(h, limit):
        if limit<=1: return limit
        if h==1: return min(n,limit)
        exponent, power=0,1
        while power<limit:
            exponent+=1
            power*=n
        k=capped(h-1,exponent)
        return limit if k==exponent else n**k

    @lru_cache(None)
    def mod(h,a,b):
        two, five = 2**a, 5**b
        if a+b==0: return 0
        if h==1: return n%(two*five)
        if a==0:
            if n%5:
                return pow(n,mod(h-1,2,b-1),five)
            return pow(n,capped(h-1,b),five)
        if b==0:
            if n%2:
                return pow(n,mod(h-1,a-1,0),two)
            return pow(n,capped(h-1,a),two)
        x,y=mod(h,a,0),mod(h,0,b)
        return x+two*((y-x)*pow(two,-1,five)%five)

    certificate=[]
    for h in range(start,start+4):
        m=8
        while True:
            delta=(mod(h+1,m,m)-mod(h,m,m)) % 10**m
            if delta:
                shift=0
                while delta%10==0:
                    delta//=10
                    shift+=1
                certificate.append((shift, delta%10))
                break
            m*=2
    mod.cache_clear()
    return start, certificate

def phase(n):
    _, certificate=phase_certificate(n)
    digits=[(-digit)%10 for _, digit in certificate]
    if digits[:2]==digits[2:]:
        digits=digits[:1] if digits[0]==digits[1] else digits[:2]
    return int(''.join(map(str,digits)))

if __name__=='__main__':
    import sys
    seen=set()
    for n in range(2,int(sys.argv[1])+1):
        if n%10:
            x=phase(n)
            if x not in seen:
                print(n,x,flush=True)
                seen.add(x)
