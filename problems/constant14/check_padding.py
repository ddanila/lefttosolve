"""Verify the finite transition data in the exact 748-state construction.

Run this script under scripts/capped.sh. The Lean proof separately establishes
simulation at every step and the two nonprovability results.
"""
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
STEP = "Constant14.c14_le_748.R1.H3"
BASE = "Constant14.c14_le_432.R1.H3.R2.H1.R1"
BASE_SHA256 = "0bf9abfa2e21a5b1b49caffdd9177fdec488de4d56b19bbf3cf8f13ba3feb71d"
TABLE = re.compile(r"0x[0-9a-f]{1150}\b")
BLOCK = re.compile(
    r"^private theorem bt(\d+): brun (\d+) \((\d+)\) \((0x[0-9a-f]+)\) "
    r"\((0x[0-9a-f]+)\) = some \((\d+),(0x[0-9a-f]+),(0x[0-9a-f]+)\) := by decide \+kernel$",
    re.MULTILINE,
)


def check(source, template):
    """Compare the table and every checkpoint with an absolute tape simulation."""
    if not __debug__:
        raise RuntimeError("Run the verifier without -O so all assertions are checked.")
    assert sha256(template.encode()).hexdigest() == BASE_SHA256, "unrecognized reference"
    (literal,) = TABLE.findall(template)
    assert TABLE.findall(source) == [literal] * 3, "machine encodings disagree"
    assert source.count("theorem OMA.solution : OMA.R_Constant14_c14_le_748_R1.H3 := by") == 1
    assert "M = padMachine (by decide: 230 ≤ 748) exBase.choose" in source
    assert "def slot (q: ℕ): ℕ := if q < 230 then q else 748" in source
    assert "transitionCode exTab.choose (Fin.castLE (by decide: 230 ≤ 748) q)" in source
    assert "(slot (nx q.val b),(bit (wr q.val b)).val,if mv q.val b then 2 else 0)" in source
    for name in ("C", "ZZ"):
        assert f"def {name} (q: ℕ) (l r: S H) := Live H h O (slot q)" in source
    packed = int(literal, 16)
    assert packed.bit_length() == 4600
    table = {}
    for q in range(230):
        for bit in (0, 1):
            word = (packed >> (10 * (2 * q + bit))) & 1023
            target, action = divmod(word, 4)
            assert target <= 230
            table[q, bit] = (target if target < 230 else 748, action >> 1,
                             1 if action & 1 else -1)
    assert [key for key, row in table.items() if row[0] == 748] == [(68, 1)]
    assert table[68, 1] == (748, 1, 1)
    assert len(table) == 460 and all(row[0] < 230 or row[0] == 748 for row in table.values())

    # Positions on the infinite blank tape are absolute integers. The Lean
    # checkpoints store two stacks relative to the head, closest cell first.
    ones = set()
    head = state = steps = 0

    def snapshot():
        return (state, sum(1 << (head - 1 - i) for i in ones if i < head),
                sum(1 << (i - head) for i in ones if i >= head))

    blocks = BLOCK.findall(source)
    assert len(blocks) == 205
    for i, block in enumerate(blocks):
        index, power, q, left, right, dest, lhs, rhs = (int(s, 0) for s in block)
        assert i == index and power <= 11, f"invalid index or exponent at block {i}"
        assert snapshot() == (q, left, right), f"input of block {index}"
        for _ in range(1 << power):
            state, write, direction = table[state, int(head in ones)]
            if write:
                ones.add(head)
            else:
                ones.discard(head)
            head += direction
            steps += 1
        assert snapshot() == (dest, lhs, rhs), f"output of block {index}"
    (boot,) = re.findall(r"bootR_eq: ofL bootR = (0x[0-9a-f]+)", source)
    assert steps == 408419 and snapshot() == (84, 1, int(boot, 16))
    return steps, len(blocks), len(table)


def main():
    source = (ROOT / "proofs" / f"{STEP}.lean").read_text()
    template = (ROOT / "reductions" / f"{BASE}.lean").read_text()
    steps, blocks, rows = check(source, template)
    print(f"Verified {rows} rows, {blocks} blocks and {steps:,} transitions.")
    print("Only (68, 1) has a halting transition. Its state code changes from 230 to 748.")


if __name__ == "__main__":
    main()
