"""Generate Lean proof chunks from the encoded four-prime replay."""

import argparse
import sys
from itertools import batched


def advance(stack, code):
    box = stack.pop()
    if code == 0:
        return ".close"
    bound, tag = divmod(code, 32)
    if 1 <= tag <= 8:
        index = tag - 1
        tail = box.copy()
        tail[index] = ("lower", bound)
        box[index] = ("fixed", box[index][1])
        stack.extend((tail, box))
        return f".split {index} {bound}"
    if 9 <= tag <= 12:
        index = tag - 9
        box[index] = ("lower", bound)
        stack.append(box)
        return f".tighten {index} {bound}"
    raise ValueError(f"invalid replay code: {code}")


def render_stack(stack):
    boxes = []
    for box in reversed(stack):
        boxes.append("![" + ", ".join(f".{tag} {value}" for tag, value in box) + "]")
    return "[" + ",\n  ".join(boxes) + "]"


def generate(codes, chunk_size):
    stack = [[("lower", 3)] * 4 + [("lower", 1)] * 4]
    print("import Replay\nopen A228947\n")
    print("set_option maxRecDepth 20000\nset_option maxHeartbeats 0\n")
    print("private def boxes0 : List (Box 8) := [initialBox 4]")
    chunk_count = 0
    for index, chunk in enumerate(batched(codes, chunk_size)):
        steps = [advance(stack, code) for code in chunk]
        print(f"private def steps{index} : List (ReplayStep 8) := [")
        print("  " + ",\n  ".join(steps) + "]")
        print(f"private def boxes{index + 1} : List (Box 8) := {render_stack(stack)}")
        print(f"private theorem checked{index} :")
        print("    replayPrefix (replayLeaf (k := 4)) replayGap (orderedTighten isPrimeSlot)")
        print(
            f"      steps{index} boxes{index} = some boxes{index + 1} := by decide +kernel"
        )
        chunk_count = index + 1
    if stack:
        raise ValueError("the trace left open boxes")
    print(f"private def suffix{chunk_count} : List (ReplayStep 8) := []")
    print(f"private theorem finished{chunk_count} :")
    print("    replay (replayLeaf (k := 4)) replayGap (orderedTighten isPrimeSlot)")
    print(f"      suffix{chunk_count} boxes{chunk_count} = true := by rfl")
    for index in reversed(range(chunk_count)):
        print(f"private def suffix{index} := steps{index} ++ suffix{index + 1}")
        print(f"private theorem finished{index} :")
        print("    replay (replayLeaf (k := 4)) replayGap (orderedTighten isPrimeSlot)")
        print(f"      suffix{index} boxes{index} = true :=")
        print(f"  replay_append_of_prefix checked{index} finished{index + 1}")
    print("""
theorem no_four_prime_solution {m : ℕ} (hm : Odd m) (hcard : m.primeFactors.card = 4)
    (h15 : ¬ 15 ∣ m) :
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) :=
  replay_rules_out_equation finished0 hm hcard h15

#print axioms no_four_prime_solution
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chunk-size", type=int, default=32)
    args = parser.parse_args()
    if args.chunk_size < 1:
        parser.error("--chunk-size must be positive")
    generate(map(int, sys.stdin.read().strip().split(",")), args.chunk_size)
