def step(n):
    return n // 2 if n % 2 == 0 else n + int(str(n)[::-1])


def find(x):
    a = {}
    n = x
    for j in range(120):
        if n in a:
            break
        a[n] = j
        n = step(n)
        if n >= 10 * x and n % 10 == x % 10:
            s = str(x)
            t = str(n)
            d = len(t) - len(s)
            for i in range(1, len(s)):
                if t[:i] == s[:i] and t[i + d :] == s[i:]:
                    block = t[i : i + d]
                    if i * 2 + d < len(s) - 2 or i * 2 > len(s) + 2:
                        continue
                    m = n
                    for r in range(2, 7):
                        for _ in range(j + 1):
                            m = step(m)
                        if str(m) != s[:i] + block * r + s[i:]:
                            break
                    else:
                        print(x, j + 1, i, block, flush=True)
                        return


for i in range(1, 4):
    for l in range(10 ** (i - 1), 10**i):
        for r in range(1, 10**i, 2):
            for c in range(10):
                find(int(str(l) + str(c) * 8 + str(r).zfill(i)))
