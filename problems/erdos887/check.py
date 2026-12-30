"""Compare the source declarations and check a known exceptional value."""

from hashlib import sha256
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source(path, expected):
    data = Path(path).read_bytes()
    require(sha256(data).hexdigest() == expected, f"source changed in {path}")
    return data.decode().splitlines(keepends=True)


def check(bowes, reduction, local):
    """Match the pinned source text, independent of the Lean proof."""
    for start, end in [(64, 65), (69, 71), (75, 76)]:
        decl = "".join(bowes[start-1:end])
        require(local.count(decl) == 1, f"mismatch at line {start}")
    require(bowes[3107].strip() ==
            "theorem sixSquare : SixSquareTheorem := sixSquare_of_forms quadraticForms",
            "different theorem")
    i = reduction.index("def H2 : Prop :=\n")
    h2 = "".join(reduction[i:reduction.index("\n", i)])
    require(local.count(h2) == 1, "H2 mismatch")
    # @zainhash, desk note 1955032
    h, n = 165546720, 6851429083699200
    z = [0, 3, 60, 135, 144, 256, 456]
    y = [12960, 34077, 141540, 211815, 218736, 291424, 388776]
    require(all(i < j for i, j in zip(z, z[1:])), "offset order")
    c = h*h - 4*n
    for a, b in zip(z, y, strict=True):
        require((h+a)**2 == b*b + 4*n, "square witness")
        require(a*a + 2*h*a + c == b*b, "quadratic identity")
    require(h*h != c and divmod(h*h - c, 4) == (n, 0), "recovery")
    return n


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 check.py Erdos887.lean Erdos887.erdos_887.parts.ii.R2.lean")
    b = source(sys.argv[1], "633200e9620a37af0f8c66cc8080fb7b4107f1fa92593ca069bb321a2a853aa6")
    r = source(sys.argv[2], "250eef827d610194c944258f84790f51614dfa020f9de0011c8c026b2e8ce043")
    proof = Path(__file__).with_name("Implication.lean").read_text()
    n = check(b, r, proof)
    print(f"Four declarations match. Recovered n = {n} from all seven square values.")
