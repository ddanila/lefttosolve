"""Render the screened A276830 witness cover as a single Lean proof file."""

import base64
from math import prod
from pathlib import Path
import subprocess
import sys
from textwrap import wrap

HERE = Path(__file__).resolve().parent
BLOCK_SIZE = 192
KERNEL_OPTIONS = "set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in"


def lean_list(values):
    return "[\n  " + "\n  ".join(wrap(", ".join(map(str, values)), width=96)) + "\n]"


def screened_cover():
    output = subprocess.check_output(
        [sys.executable, HERE / "screen_cover.py"], text=True
    ).splitlines()
    roots = list(map(int, output[0].removeprefix("roots ").split()))
    factors = list(map(int, output[1].removeprefix("small primes ").split()))
    binary = base64.b64decode("".join(output[2:]), validate=True)
    assert len(binary) == 3 * 10_277
    records = [
        int.from_bytes(binary[i : i + 3], "big") for i in range(0, len(binary), 3)
    ]
    assert len({record // 128 for record in records}) == len(records)
    return roots, factors, records


def render():
    roots, factors, records = screened_cover()
    print((HERE / "certificate-prefix.lean.in").read_text())
    print(f"private def roots : List ℕ := {lean_list(roots)}")
    print(f"private def factors : List ℕ := {lean_list(factors)}")
    print(f"private def primeProduct : ℕ := {prod(factors)}")
    print(f"{KERNEL_OPTIONS}\nprivate theorem exactProduct :")
    print("    primeProduct = smallProduct 316 := by decide +kernel")
    print(f"{KERNEL_OPTIONS}\nprivate theorem rootChecks :")
    print("    roots.all (fun r => certifiedPrime primeProduct (2 * r + 1)) = true := by")
    print("  decide +kernel")
    print("""
private theorem rootsPrime : ∀ r ∈ roots, (2 * r + 1).Prime :=
  fun r hr => certifiedPrime_sound exactProduct (List.all_eq_true.mp rootChecks r hr)
""")

    total = 0
    for start in range(0, len(records), BLOCK_SIZE):
        block = records[start : start + BLOCK_SIZE]
        index = start // BLOCK_SIZE
        print(f"private def records{index} : List ℕ := {lean_list(block)}")
        print(f"{KERNEL_OPTIONS}\nprivate theorem checked{index} :")
        print(f"    records{index}.all (checkRecord primeProduct factors) = true := by")
        print("  decide +kernel")
        mask_expr = f"remainderMask (records{index}.map recordRemainder)"
        if index:
            mask_expr += f" ||| mask{index - 1}"
        print(f"private def mask{index} : ℕ := {mask_expr}")
        print(f"private theorem valid{index} : validMask mask{index} :=")
        sound = f"checkedBlock_sound exactProduct checked{index}"
        if index:
            sound = f"validMask_union ({sound}) valid{index - 1}"
        print(f"  {sound}\n")
        total |= sum(1 << (record // 128) for record in block)

    print(f"private def mask : ℕ := {total:#x}")
    print(f"{KERNEL_OPTIONS}\nprivate theorem mask_eq : mask = mask{index} := by decide +kernel")
    print("""
private theorem maskValid : validMask mask := by
  rw [mask_eq]""")
    print(f"  exact valid{index}")
    print(f"""
{KERNEL_OPTIONS}
private theorem onceCovers :
    (cover mask roots).1 &&& required = required := by decide +kernel

{KERNEL_OPTIONS}
private theorem twiceCovers :
    ((cover mask roots).2 ||| remainderMask exceptions) &&& required = required := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a276830_R1.H1 :=
  bound_from_certificate maskValid rootsPrime (by decide) onceCovers twiceCovers
""")


if __name__ == "__main__":
    render()
