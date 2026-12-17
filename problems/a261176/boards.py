"""Read the pinned packed layouts and check the current target scores."""
import hashlib
import math
import re
import sys
from pathlib import Path

def read(path, expected):
    data = Path(path).read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest() == expected
    return data.decode()

layouts = read(sys.argv[1], 'd658c6c39df6a351e483b1c853b37c2198b1af8f')
statement = read(sys.argv[2], '54f4e9429bd09254cfd3ef80814bf89717a4560a')
scores = list(map(int,re.findall(r'\d+',statement.split('def data : List ℕ :=')[1].split(']')[0])))
for n in range(7,24):
    b = int(re.search(rf'def B{n} : ℕ := (\d+)',layouts)[1])
    a = [(b >> (10*i)) % 1024 for i in range(n*n)]
    assert sorted(a) == list(range(1,n*n+1))
    score = sum(math.gcd(x,a[j])*((i//n-j//n)**2+(i%n-j%n)**2)
                for i,x in enumerate(a) for j in range(i))
    assert score == scores[n-1]
    print(n,*a)
