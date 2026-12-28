"""Rebuild the positive-gap proof from two pinned sibling proofs."""

import argparse
import hashlib
import re
from pathlib import Path

PIN = "24aa44e0fa384af9f5fb6f19f4bdb4fcb434fd1f"
SHA256 = "94c5de6422954587d791e864cd76290665a39b61b35ee70efd725bc894b03737"
FAST_SHA256 = "6c25f7aaf395276ba50017e9854bd0d9511ba8613c14ecf23f6dc18dde7e26a6"
MERGED_SHA256 = "fc08e094efaa44c373a0887a26505f2cd905bd3699bbb9262cdf3ddf86690551"
STEM = "oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1"
D = 186_323_681
RULE = re.compile(r"^(def t(\d+)_(\d+) : Rule := ⟨)(.*)⟩$", re.MULTILINE)
COLORS = re.compile(r"⟩, (true|false), (true|false)⟩$", re.MULTILINE)


def flip(bits, side, radix):
    """Exchange operand tags and their lift digits in a packed relation."""
    if not side:
        assert not bits
        return 0
    width = radix * radix
    assert bits.bit_length() <= side * side * width
    tile = (1 << width) - 1
    transpose = [
        sum(
            ((r >> (i + radix * j)) & 1) << (j + radix * i)
            for i in range(radix)
            for j in range(radix)
        )
        for r in range(tile + 1)
    ]
    new = 0
    for u in range(side):
        for v in range(side):
            record = (bits >> ((u * side + v) * width)) & tile
            new |= transpose[record] << ((v * side + u) * width)
    return new


def reflect_rule(match):
    head, stage, modulus, fields = match.groups()
    raw = fields.split(", ")
    q, _, _, _, _, _, side, _, bits = (int(x, 0) for x in raw)
    assert q == int(modulus)
    radix = 3 if stage == "6" else 2
    if not side:
        assert D % q == 0
    result = flip(bits, side, radix)
    assert flip(result, side, radix) == bits
    raw[-1] = hex(result)
    return head + ", ".join(raw) + "⟩"


def separate_checks(text):
    """Prove each rule individually so the kernel can discard its computation."""
    for level, k, m in [(4, 2, 2), (6, 2, 3), (12, 6, 2), (24, 12, 2), (48, 24, 2)]:
        start = text.index("set_option", text.index(f"def stage{level} :"))
        end = text.index(f"def gate{level} ", start)
        names = re.search(rf"def stage{level} : List Rule := \[(.*)\]", text)[1].split(
            ", "
        )
        goal = f"Rule.Good data {k} {m}"
        statement = f"theorem pass{level} : ∀ r ∈ stage{level}, {goal} r := by"
        options, tactic = text[start:end].split(statement)
        individual = "".join(
            f"{options}theorem good_{name} : {goal} {name} := by{tactic}"
            for name in names
        )
        proofs = ", ".join(f"good_{name}" for name in names)
        combine = (
            f"{statement}\n  unfold stage{level}\n"
            f"  simp only [List.forall_mem_cons]\n  exact ⟨{proofs}, by simp⟩\n\n"
        )
        text = text[:start] + individual + combine + text[end:]
    return text


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def rows(primes):
    return "[" + ", ".join(f"r{p}" for p in primes) + "]"


# 0 omits the next prime, 1 assigns it to the left, 2 to the right.
# Split these prefixes further, based on the number of candidate lifts.
# This affects only the size of the kernel decisions. Each split always
# generates all three children and combines them via the branch lemma.
SPLIT_PREFIXES = """
1 10 100 1000 1001 1002 101 1010 1011 10111 10112 1012 10120 101201 10121 10122 101221
1012212 10122121 101221211 1012212111 10122121111 102 1020 10201 1021 10211 1022 10220
102201 102202 10222 11 110 1100 11000 11001 11002 1101 11010 11011 11012 110121 110122
1102 11020 11021 110211 11022 111 1110 11100 11101 11102 111021 111022 1111 11110 11111
111111 11112 111120 111121 1111211 111122 1111222 11112222 1112 11120 111200 111201
111202 11121 111210 111211 111212 11122 111220 111221 1112212 11122122 111222 112 1120
11200 11201 112012 11202 112020 1120201 112022 1120221 11202211 112022111 1120221111
11202211111 1121 11210 112102 1121022 11211 112111 1121112 112112 1121122 11212 112120
112121 1121211 1121212 112122 1121222 1122 11220 112201 112202 1122022 11221 112210
1122102 112211 1122112 11221121 112212 1122122 11222 112220 1122200 1122201 11222011
1122202 112221 1122212 112222 1122220 1122221 11222211 112222111 1122221111 11222211111
11222212 1122222 12 120 1200 12000 12001 120012 12002 1201 12010 120102 12011 120111
1201112 12011121 120112 1201122 12011221 12012 120120 120121 120122 1202 12020 12021
120212 12022 121 1210 12100 12101 121012 12102 121021 1211 12110 121102 12111 121111
121112 1211120 1211122 12111221 121112211 1211122111 12111221110 12111221112 12111222
12112 121120 121121 1211210 1211211 12112112 121122 1211220 1211221 1211222 1212 12120
121200 121201 1212012 12120121 121202 12121 121210 121211 121212 1212120 1212122 12121221
121212211 1212122111 12122 121220 1212202 121221 1212212 12122121 121221211 1212212111
12122121111 121222 1212221 122 1220 12200 12201 122012 12202 122021 1221 12210 122100
1221000 1221001 122101 1221010 1221011 12210112 122102 12211 122110 122111 1221112
12211121 122111211 12211122 122112 1221120 1221122 12211221 12212 122120 1221200 12212002
122120022 1221200222 1221201 12212012 122120122 122121 1221210 12212102 122121022 1221211
12212110 12212112 122121122 1221211222 12212112222 1221212 122122 1222 12220 122201
122202 12221 122210 122211 1222112 122212 1222121 1222122 12222 122221 122222
"""
SPLIT = frozenset(SPLIT_PREFIXES.split())


def case_tree(text):
    """Keep related kernel checks in the same tactic block."""
    head, rest = text.split("def startSet := first seed (seed.oct.two::odds)\n", 1)
    _, tail = rest.split("end TwelvePos\n", 1)
    out = [head, "def startSet := first seed (seed.oct.two::odds)\n\n"]
    choices = set()

    def tactic(prefix, indent=0):
        if prefix not in SPLIT:
            choices.add(prefix)
            return "as_aux_lemma => decide +kernel"
        script = "refine branch ?_ ?_ ?_"
        for k in "012":
            script += "\n" + " " * indent + "· " + tactic(prefix + k, indent + 2)
        return script

    def emit(prefix):
        left = [p for p, side in zip(PRIMES, prefix) if side == "1"]
        right = [p for p, side in zip(PRIMES, prefix) if side == "2"]
        mask = "startSet"
        for p, side in zip(PRIMES, prefix):
            if side == "0":
                mask = f"(Nat.land {mask} (Nat.xor seed.all r{p}.col))"
        statement = (
            f"theorem case{prefix} :\n"
            f"    visit data seed go4 {rows(PRIMES[len(prefix) :])} "
            f"{rows(left[::-1])} {rows(right[::-1])} {mask} = true :="
        )
        if sum(p.startswith(prefix) for p in SPLIT) <= 16:
            out.extend(
                [
                    "set_option maxRecDepth 6500 in\n",
                    "set_option maxHeartbeats 7000000 in\n",
                    statement,
                    " by\n  ",
                    tactic(prefix, 2),
                    "\n\n",
                ]
            )
        else:
            assert len(prefix) < len(PRIMES)
            for k in "012":
                emit(prefix + k)
            out.extend(
                [statement, f"\n  branch case{prefix}0 case{prefix}1 case{prefix}2\n\n"]
            )

    emit("1")
    assert len(choices) == 2 * len(SPLIT) + 1
    assert sum(3 ** (len(PRIMES) - len(key)) for key in choices) == 3**11
    return "".join(out) + "end TwelvePos\n" + tail


def faster_lifts(text, sibling):
    """Port H1's proof of the ternary search and the special case at 2."""
    data = sibling.read_bytes()
    if hashlib.sha256(data).hexdigest() != FAST_SHA256:
        raise ValueError(f"Expected {STEM}.H1.lean from {PIN}")
    other = data.decode().replace("LiftGrid11p", "LiftGrid12p")
    other = other.replace("ElevenPos", "TwelvePos")
    rev = other.index("theorem reverse_gap")
    # Keep the new data and all five sieve stages, changing how the middle
    # one computes each ternary mask and how the remaining lifts are indexed.
    engine = other[other.index("namespace LiftGrid12p") : rev]
    engine += other[
        other.index("end LiftGrid12p", rev) : other.index("namespace TwelvePos")
    ]
    end_gate = text.index("set_option", text.index("def gate6 "))
    rules = text[text.index("namespace TwelvePos") : end_gate]
    assert rules.count("(board 3 us vs a b ") == 18
    rules = rules.replace("(board 3 us vs a b ", "(launch3 us vs a b ")
    rules += text[text.index("def t12_16 ") : text.index("def go6 ")]
    finish = other[other.index("def go6 ") : other.index("def startSet")]
    return engine + rules + finish + text[text.index("def startSet") :]


def generate(source):
    encoded = source.read_bytes()
    if hashlib.sha256(encoded).hexdigest() != SHA256:
        raise ValueError(f"Expected {STEM}.H4.lean from {PIN}")
    old = encoded.decode()
    text, count = RULE.subn(reflect_rule, old)
    assert count == 91
    text, count = COLORS.subn(r"⟩, \2, \1⟩", text)
    assert count == 12
    data = re.search(r"def data : Data := ⟨\[.*?\], (\d+),\s+(\d+)⟩", text)
    gap, modulus = map(int, data.groups())
    assert modulus - gap == D and modulus % 2 == 0
    text = text[: data.start(1)] + str(D) + text[data.end(1) :]
    text = text.replace("TwelveNeg", "TwelvePos")
    text = text.replace("LiftGrid12m", "LiftGrid12p")
    text = text.replace(".H4 := by", ".H3 := by")
    text = (
        text[: text.index("  exact TwelvePos.excluded hy hx")]
        + "  exact TwelvePos.excluded hx hy ht h\n"
    )
    attr = old[old.index("-- Source: Esteban") : old.index("/-!")].replace(
        "my ", "@Cameron-Lyons's "
    )
    header = f"""{old.splitlines()[0]}

-- Credit: @ddanila
-- Adapted from @Cameron-Lyons's H4, including the kernel sieve and masks.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/{PIN}/proofs/{STEM}.H4.lean (via LTS Wiki)
-- The ternary lift and the test for the exponent of 2 use @Cameron-Lyons's H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/{PIN}/proofs/{STEM}.H1.lean
-- Earlier versions: https://lefttosolve.com/r/148852 and https://lefttosolve.com/r/153735
{attr}/-!
# A308247, the first operand even

Use the positive gap 186323681 directly. To reflect the residue tests
from the opposite orientation, exchange the two character targets for
each prime, and transpose both levels of every lift table. A bit for
tags (u,v) and digits (i,j) becomes the bit for (v,u) and (j,i).
When a modulus divides the gap the direct test is unchanged.

The old conclusion alone does not imply this one. The kernel checks the
new tables against the positive gap and performs a fresh search over
the supports, always with 2 on the left. The result holds for all
37-smooth operands, including 1, without using the two size bounds.
Each rule has a separate proof. A variable-depth ternary tree
distributes all 177147 supports over 579 kernel decisions.
-/

"""
    text = faster_lifts(text, source.with_name(f"{STEM}.H1.lean"))
    text = header + case_tree(separate_checks(text))
    return "\n".join(line.rstrip() for line in text.splitlines()) + "\n"


def carry_credits(proof, merged):
    """Keep the original wording of every credit and source from receipt 164464."""
    data = merged.read_bytes()
    if hashlib.sha256(data).hexdigest() != MERGED_SHA256:
        raise ValueError("Expected the merged H3 from receipt 164464")
    current = set(proof.splitlines())
    missing = [
        line for line in data.decode().splitlines()
        if line.startswith(("-- Credit:", "-- Source:")) and line not in current
    ]
    assert len(missing) == 3
    label = "-- Credit: @ddanila\n"
    assert proof.count(label) == 1
    context = (
        "-- Headers from @Cameron-Lyons's merged direct proof, preserved verbatim.\n"
        "-- Source: https://lefttosolve.com/r/164464\n"
    )
    return proof.replace(label, label + context + "\n".join(missing) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--merged", type=Path, help="preserve the headers of the merged H3 from #164464"
    )
    args = parser.parse_args()
    result = generate(args.source)
    if args.merged is not None:
        result = carry_credits(result, args.merged)
    args.output.write_text(result)
