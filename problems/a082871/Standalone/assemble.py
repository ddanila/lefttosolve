"""Assemble the Lean 4.33.1 proof of A082871. See the accompanying notes."""
import argparse
import hashlib
from ast import literal_eval
from math import prod
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
SPECTRAL = "https://raw.githubusercontent.com/wzwzwz9394/spectral-oeis/04b0e4195db1961bd70632732182e5a57faf990a/Standalone/A068869/UnifiedA068869.lean"
DIGEST = "9e548672bb87975504a57963aeb221d8ffa14a1a9bb0dc689cf055e0a16af6e3"
HEADER = """import OMAStatements.S_oeis_a082871
import Mathlib

-- Problem: OEIS A082871. Classify the square sums of two factorials.
-- Credit: @ddanila
-- Credit: @niclorusso for the statement, @physbuzz for the final case split.
-- Credit: @wzwzwz9394 (Copyright 2026), Alex Berish and OpenAI.
-- Source: https://github.com/wzwzwz9394/spectral-oeis/blob/04b0e4195db1961bd70632732182e5a57faf990a/Standalone/A068869/UnifiedA068869.lean
-- Adapted the Apache-2.0 spectral library and consecutive-factor bound.
-- Removed the n^2-shift application, specialized the height argument to
-- 4UV=n!, and regenerated modular certificates for n!+1 up to 49152.
-- The credits below identify the original projects and their changes.
-- The independent interior argument follows the boundary proof.
"""
BOUNDARY = """
namespace FactorialSquares

-- Credit: Florent Tariolle, LargeReduce.split_factorial, specialized.
-- Source: https://github.com/Tariolle/brocard-ramanujan/blob/064826230832ae3fdbad50cc0b242df1a528839b/LargeReduce.lean
theorem edge_of (cmp : bLF.bLK.bLO) (n : ℕ) (sqn : IsSquare (1+n.factorial)) :
    n=4 ∨ n=5 ∨ n=7 := by
  by_cases sm : n < 8
  · interval_cases n <;> first | omega | exact absurd sqn (by decide +kernel)
  obtain ⟨m, hm⟩ := sqn
  have he : n.factorial + 1 = m^2 := by rw [Nat.add_comm,hm,sq]
  by_cases hn : n < 49152
  · exact (bL3.bML (by omega) hn he).elim
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ n)
  have odd : m = 2 * (m / 2) + 1 := by
    have t : m ^ 2 % 2 = 1 := by rw [← he,hk]; omega
    rw [sq,Nat.mul_mod] at t
    by_cases h : m % 2 = 0
    · simp [h] at t
    · omega
  let V := m / 2
  have hm' : m = 2 * V + 1 := odd
  have hf : n.factorial = 4 * ((V+1) * V) := by
    rw [hm'] at he
    exact Nat.add_right_cancel (he.trans (by ring))
  have hv : 0 < V := by
    by_contra! hz
    have eq : V = 0 := by omega
    apply n.factorial_ne_zero
    simp [hf,eq]
  exact (bLM.bMF cmp (by omega) hv rfl hf.symm).elim

end FactorialSquares
"""


def load_source(path):
    if path:
        raw = path.read_bytes()
    else:
        with urlopen(SPECTRAL, timeout=90) as response:
            raw = response.read()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Unexpected upstream source")
    return raw.decode()


def sieve(src):
    # The 14 first moduli of the earlier list already cover this problem.
    triples = literal_eval(src.split("def sN:List (ℕ×ℕ×ℕ):=")[1].splitlines()[0])[:14]
    moduli = [4*a*b*c+3 for a, b, c in triples]
    t = prod(moduli)
    out = [f"def sN:List (ℕ×ℕ×ℕ):={str(triples).replace(' ', '')}", f"def bLE:ℕ:={t}"]
    f = 5040 % t
    counts = [0] * len(triples)
    pieces = []
    for lo in range(8, 49152, 4096):
        hi = min(lo+4096, 49152)
        start = (lo*f) % t
        for n in range(lo, hi):
            f = n*f % t
            for i, p in enumerate(moduli):
                if pow(f+1, (p-1)//2, p) == p-1:
                    counts[i] += 1
                    break
            else:
                raise ValueError(f"No obstruction at n={n}")
        g = hi*f % t
        name = f"block{lo}"
        pieces.append(name)
        out += [
            "set_option maxRecDepth 65536 in",
            "set_option maxHeartbeats 3000000 in",
            f"lemma {name}:c5 bLE {lo} {hi} {start} {g}:=",
            f" bLI bLE {hi-lo} {lo} {start} {g} sN (by decide+kernel)",
        ]
    print(f"Checked {sum(counts)} cases with first successes {counts}")

    def join(names):
        if len(names) == 1:
            return names[0]
        j = len(names)//2
        return f"(join {join(names[:j])} {join(names[j:])})"

    out += [
        "lemma bML{n m:ℕ}(hn:8<=n)(hn':n<49152)",
        "   (he:n.factorial+1=m^2):False:=by",
        f" have hw:={join(pieces)}",
        " exact (hw (by decide)).2 n m hn hn' he",
        "end bL3",
        "end File4",
    ]
    return "\n".join(out) + "\n"


def make(src, interior, final, conditional=False):
    a = src.index("section File0\n")
    b = src.index("section File2\n")
    c = src.index("lemma bMK(n:ℕ)")
    d = src.index("section File3\n")
    e = src.index("section File4\n")
    f = src.index("def sN:List (ℕ×ℕ×ℕ):=")
    g = src.index("section File6\n")
    h = src.index("namespace SpectralTargetA068869")
    prefix = "import Mathlib\nnoncomputable section\n" if conditional else HEADER + src[src.index("/-\n"):a]
    arithmetic = src[a:b] + src[b:src.index("lemma bL0{n U:ℕ}", b)] + src[c:d]
    arithmetic = arithmetic.replace("4*n^2*(U*V)", "4*(U*V)").replace("4*(n:ℝ)^2*", "4*")
    arithmetic = arithmetic.replace(",log_mul (by norm_num) (by positivity),", ",")
    arithmetic = arithmetic.replace("log_pow,log_pow,Nat.cast_ofNat] at hf", "log_pow,Nat.cast_ofNat] at hf")
    arithmetic = arithmetic.replace("bMA cmp hn hv h he", "bLF.bLK.finish cmp hn hv h he")
    finite = src[e:f].replace("i^2", "1").replace("n^2", "1") + sieve(src)
    height = "" if conditional else src[g:h] + "end File8\n"
    main = "" if conditional else "\nlemma FactorialSquares.edge (n : ℕ) (h : IsSquare (1+n.factorial)) : n=4 ∨ n=5 ∨ n=7 := FactorialSquares.edge_of bLM.bM1 n h\n"
    if conditional:
        return prefix + arithmetic + finite + "end\n" + BOUNDARY + final
    # Run the two finite certificates first. Their intermediate kernel
    # computations can be released before elaborating the spectral library.
    heading, spectral = prefix.split("noncomputable section\n", 1)
    return (heading + interior + "noncomputable section\n" + finite +
            spectral + arithmetic + height + "end\n" + BOUNDARY + main + final)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--conditional", action="store_true")
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    source = load_source(options.source)
    inside = (HERE / "One.lean").read_text().split("import Mathlib\n", 1)[1].split("#print axioms")[0]
    conclusion = (HERE / "Conclusion.lean.in").read_text()
    if options.conditional:
        inside = ""
        conclusion = "\n#print axioms FactorialSquares.edge_of\n"
    proof = make(source, inside, conclusion, options.conditional)
    options.output.write_text(proof)
    print(options.output, len(proof.encode()), hashlib.sha256(proof.encode()).hexdigest())
