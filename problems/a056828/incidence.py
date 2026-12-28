"""Generate Lean incidence and supply checks from the merged H1 lemmas.

The dynamic part is suggested data. Lean checks table coverage and the
connection to the counts used by Selection.lean. Run this from the repo root.
"""

from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).parent
H1 = "5426d7728f01ed9b5c26ebb717b9b1fb4804f987910b9837d90f6866e14ef020"
PRIMES = [11, 23, 31, 41, 43, 47]


def projective(p):
    # Match the order of rays() in check.cpp.
    yield (0, 0, 1)
    for a in range(p):
        yield (0, 1, a)
        for b in range(p):
            yield (1, a, b)


def vector(p):
    for a in range(p):
        for b in range(p):
            yield (1, a, b)
    for b in range(p):
        yield (0, 1, b)
    yield (0, 0, 1)


def pack(entries, width):
    result = 0
    for i, x in enumerate(entries):
        assert 0 <= x < (1 << width)
        result += x << (i * width)
    return hex(result)


def plane(p, d):
    def norm(x):
        a, b, c = x
        return (a*a + b*b + d*c*c) % p

    normal = [(a, b, d*c % p) for a, b, c in projective(p) if not norm((a, b, c))]
    assert len(normal) == p + 1
    counts = [1] + [2 if pow(-d*n, (p-1)//2, p) == 1 else 0 for n in range(1, p)]
    hits = []
    for x in vector(p):
        matches = [i for i, u in enumerate(normal)
                   if sum(a*b for a, b in zip(x, u, strict=True)) % p == 0]
        assert len(matches) == counts[norm(x)]
        hits.extend((matches + [0, 0])[:2])
    return pack((i for row in normal for i in row), 6), pack(counts, 2), pack(hits, 6)


def prelude(h1):
    raw = h1.read_bytes()
    if sha256(raw).hexdigest() != H1:
        raise ValueError("the H1 proof is not the pinned version")
    parts = raw.decode().splitlines()

    def lines(lo, hi):
        return "\n".join(parts[lo-1:hi]) + "\n"

    return """import Mathlib

/-!
# A056828 H2, existence of incident directions

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d477edf20517bfef4c9d45dabbaa07a3d5370890/proofs/oeis-a056828.R1.H1.R1.H1.lean
-- Credit: @Cameron-Lyons for the lemmas through plane_ok and the finite reduction.
-- Credit: @ddanila for the H2 data, generator, and proof connecting to supply.
-- Source: https://oeis.org/A056828
-- Credit: @divmxnd0x for the original statement
-- Credit: @dwilfand-sys for the reduction to the squarefree case
-- Apache-2.0. Portions of the H1 file above, adapted for H2 by incidence.py.
-/

namespace A056828.Selection

""" + "".join([
        lines(44, 48), lines(131, 135), lines(143, 145),
        lines(259, 261), lines(266, 266), "\n",
        "variable {q : ℤ} {u v : R3}\n\n",
        lines(296, 298), lines(310, 311), "\n",
        lines(397, 398), lines(401, 536), "\nend A056828.Selection\n\nnamespace A056828.Selection\n\n"
    ])


def checks():
    selection = (HERE / "Selection.lean").read_text()
    yield selection[selection.index("def supply "):selection.index("#print axioms selects")]
    yield """
theorem count_matches (p : ℕ) (hp : 0 < p) (d : ℕ) (P : Plane) (eq : P.p = p)
    (test : ∀ i : Fin p, P.need i.val = supply d p i.val)
    (t : ℤ) : P.need t = supply d p t := by
  let i : Fin p := ⟨idx p t,idx_lt hp t⟩
  have a : (i.val:ℤ) ≡ t [ZMOD (p:ℤ)] := idx_mod hp t
  rw [← supply_eq a]
  have b : (i.val:ℤ) ≡ t [ZMOD (P.p:ℤ)] := by rw [eq]; exact a
  exact (P.need_mod b).symm.trans (test i)

def D2 : Form := ⟨1,2,3⟩
def D5 : Form := ⟨1,5,1⟩

def Supported (d p : ℕ) (P : Plane) (D : Form) : Prop :=
  P.p = p ∧ ∀ x : R3, ¬ ((p:ℤ) ∣ x.a ∧ (p:ℤ) ∣ x.b ∧ (p:ℤ) ∣ x.c) →
    ∀ v : ℤ, D.pair x x ≡ v [ZMOD (p:ℤ)] → P.offers x (supply d p v)

theorem support (D : Form) (p d : ℕ) (P : Plane) (hint : ℕ)
    (hp : p.Prime) (eq : P.p = p)
    (counts : ∀ i : Fin p, P.need i.val = supply d p i.val)
    (checked : planeTest D P hint) : Supported d p P D := by
  refine ⟨eq,?_⟩
  intro x prim v hv
  have z : D.pair x x ≡ v [ZMOD (P.p:ℤ)] := by rw [eq]; exact hv
  rw [← count_matches p hp.pos d P eq counts, ← P.need_mod z]
  apply plane_ok checked
  · rw [eq]; exact hp
  · rw [eq]; exact prim

"""
    for d, special in ((2, 5), (5, 3)):
        for p in (special, *PRIMES):
            dirs, counts, hint = plane(p, d)
            yield f"""def p{d}_{p} : Plane := ⟨{p}, {dirs}, {counts}⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem support{d}_{p} : Supported {d} {p} p{d}_{p} D{d} := by
  apply support D{d} {p} {d} p{d}_{p} {hint} (by decide) rfl
  · decide +kernel
  · decide +kernel

"""
    yield "theorem all_supported :\n"
    statements = [f"    Supported {d} {p} p{d}_{p} D{d}"
                  for d, first in ((2, 5), (5, 3)) for p in (first, *PRIMES)]
    terms = [f"support{d}_{p}" for d, first in ((2, 5), (5, 3)) for p in (first, *PRIMES)]
    yield " ∧\n".join(statements) + " :=\n  ⟨" + ",\n   ".join(terms) + "⟩\n\n"
    yield "\n"


def bridge(reduction):
    raw = reduction.read_bytes()
    if sha256(raw).hexdigest() != "f9cb56d01d6b545b9ba5fdcc70a4ff39a6161d871e2fd3312018f230fe79f789":
        raise ValueError("the reduction is not the pinned version")
    h2 = raw.decode().split("def H2 : Prop :=", 1)[1].split("/-- Local check", 1)[0].strip()
    output = h2[h2.index("∃ (p : ℤ)"):]
    start = """def Exit (d f : ℤ) (S : Set Vec) : Prop :=
  let V := Vec
  let M := Matrix (Fin 3) (Fin 3) ℤ
  let L := level
  let r := red
  let q := q d
  """
    tail = (HERE / "Bridge.lean.in").read_text()
    tail = tail.replace("-- EXIT", start + output)
    tail = tail.replace("-- H2", "def H2 : Prop :=\n  " + h2)
    rows = ["""
theorem mode_ok {t : Row} {m c a b e f g h : ℕ}
    (ok : t.fits m c a b e f g h) : t.mode = m := by
  simp only [Row.fits,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1.1.1.1.1
"""]
    for d, special, v, f in ((5, 3, "(3*n)", 1), (2, 5, "n", 3)):
        primes = (special, *PRIMES)
        pp = " ".join(f"p{d}_{p}" for p in primes)
        counts = " ".join(f"(supply {d} {p} {v})" for p in primes)
        field = f"mode{d}"
        refs = ",\n    ".join(f"delivers support{d}_{p} (by decide) (by decide) prim e _ h{i}"
                               for i, p in enumerate(primes))
        rows.append(f"""
theorem directions{d} {{t : Row}} {{n : ℤ}} {{x : Vec}}
    (fit : t.fits ({field} n) {counts})
    (prim : primitive x) (norm : q {d} x ≡ {v} [ZMOD level]) :
    rowData t x {pp} := by
  have e : D{d}.pair (tripleOf x) (tripleOf x) ≡ {v} [ZMOD level] := by
    simpa only [q, D{d}, Form.pair, tripleOf, sq, mul_assoc] using norm
  simp only [Row.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨_,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := fit
  exact ⟨{refs}⟩

def Eliminate{d} (t : Row) : Prop :=
  ∀ n : ℤ, ¬ 3 ∣ n → ¬ 5 ∣ n → 3*n%8 = 7 → t.mode = {field} n →
    ∀ S : Set Vec, S.Nonempty →
    (∀ x ∈ S, Bad {d} x ∧ q {d} x ≡ {v} [ZMOD level] ∧ rowData t x {pp}) → Exit {d} {f} S
""")
    return tail.replace("-- ROWS", "".join(rows))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active")
    if len(sys.argv) != 4:
        raise SystemExit("Pass the merged H1 file, reduction and output path")
    base = prelude(Path(sys.argv[1]))
    Path(sys.argv[3]).write_text(base + "".join(checks()) + bridge(Path(sys.argv[2])))
