"""Check actual digits in a rolling suffix, with no decimal padding."""

digits = set("0123456789")
limit = 1_000_000
width = 158
modulus = 10**width
residue = 1
hits = []
longest = (0, 0)
for k in range(limit + 1):
    if k < 107:
        if digits <= set(str(residue)):
            hits.append(k)
    else:
        s = str(residue)
        # If reduced, leading zeroes of this block are genuine digits.
        if k >= 500:
            s = s.zfill(width)
        elif 3**k >= modulus:
            s = s.zfill(width)
        positions = [s.rfind(d) for d in digits]
        assert min(positions) >= 0, (k, s)
        length = len(s) - min(positions)
        if length > longest[0]:
            longest = (length, k)
    residue = residue * 3 % modulus
assert len(hits) == 43 and hits[-1] == 105, hits
assert longest == (158, 891881)
print(len(hits), hits[-1], longest)
