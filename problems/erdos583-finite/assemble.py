"""Emit a single upstream Lean file from the checked modules and numeric rows."""

from pathlib import Path

from certificates import certificate_digits

ROOT = Path(__file__).parent
PARENT = "OMAReductions.R_Erdos583_erdos_583_R3_H2_R1"
MODULES = ("PackedCheck", "PathWitness", "CertificateBridge", "TableProof", "FiniteBase")


def join(names):
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return f"(joinRanges {join(names[:middle])} {join(names[middle:])})"


def emit():
    imports = {PARENT}
    sources = []
    for module in MODULES:
        lines = (ROOT / f"{module}.lean").read_text().splitlines()
        for line in lines:
            if line.startswith("import "):
                dependency = line.removeprefix("import ")
                if dependency not in MODULES:
                    imports.add(dependency)
        sources.append("\n".join(line for line in lines if not line.startswith("import ")))
    print(f"import {PARENT}")
    for dependency in sorted(imports - {PARENT}):
        print(f"import {dependency}")
    print("\n/-! Finite graph decompositions for Erdős problem 583. -/\n")
    for source in sources:
        print(source)
    print("namespace Erdos583Finite\n")
    for n in (2, 4, 6):
        rows = [sum(digit << (3 * i) for i, digit in enumerate([*digits, 1]))
                for digits in certificate_digits(n)]
        names = []
        for start in range(0, len(rows), 1024):
            stop = min(start + 1024, len(rows))
            name = f"g{n}_{start}"
            names.append(name)
            print("set_option maxHeartbeats 0 in")
            print("set_option maxRecDepth 10000 in")
            print(f"private theorem {name} : CheckedRange {n} {start} {stop - start} := by")
            blocks = []
            for offset in range(start, stop, 64):
                block = rows[offset:offset + 64]
                block_name = f"b{offset}"
                blocks.append(block_name)
                print(f"  have {block_name} : CheckedRange {n} {offset} {len(block)} :=")
                print(f"    checkedBlock [{','.join(map(str, block))}] (by decide +kernel)")
            print(f"  exact {join(blocks)}")
        print(f"private theorem table{n} : CheckedRange {n} 0 {len(rows)} :=\n  {join(names)}\n")
    print("""
end Erdos583Finite

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R3_H2_R1.H1 := by
  apply Erdos583Finite.finiteBase
  intro n positive small even mask bound
  obtain ⟨k, hk⟩ := even
  have cases : n = 2 ∨ n = 4 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl
  · simpa only [Nat.zero_add] using Erdos583Finite.table2 mask bound
  · simpa only [Nat.zero_add] using Erdos583Finite.table4 mask bound
  · simpa only [Nat.zero_add] using Erdos583Finite.table6 mask bound

""".strip())


if __name__ == "__main__":
    emit()
