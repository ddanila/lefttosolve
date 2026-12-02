"""Assemble the compact coverage proof and certificate as one Lean file."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from export_lean_tables import decode, emit
from pack_closure_indexes import closure_indexes, pack_dictionary, pack_indexes, prefix_pack


SOURCE = Path(__file__).resolve().parent
MODULES = (
    "DiagramPreimage", "ResetCriterion", "LocalDigits", "PackedPrefix",
    "CertificateReset", "StreamReset", "DecimalPumping", "PackedPumping",
    "TermTail", "AdmissibleTail", "GreedyRecurrence", "PackedCoverage",
)
IMPORTS = (
    "Mathlib.Data.Nat.Dist", "Mathlib.Data.Nat.Digits.Lemmas",
    "Mathlib.Data.Set.Finite.Lattice", "Mathlib.Tactic.ByContra",
    "Mathlib.Tactic.Convert", "Mathlib.Tactic.IntervalCases", "Std",
)

# Remove independent experiments and the original, uncompacted checker.
EXCLUDED = {
    'DiagramPreimage': [
        ('/-- Characterize a preimage computed', 'def digitWidth'),
        ('def digitClosureCheck', 'def zeroFields'),
        ('def pullMemoSpec', 'def restrictedPullMemoSpec'),
        ('theorem intern_pull_memo_sound', 'theorem intern_restrictedPull_memo_sound'),
        ('def pullChild (', 'def restrictedPullMeaning'),
        ('theorem pull_sound', 'theorem TablesGrow.pullMeaning'),
        ('theorem preList_sound', 'def seedRow'),
        ('/-- The universe reference', 'theorem seedMeaning_reset'),
        ('def verifyStart ', '/-- Zero output from a difference'),
        ('theorem intersection_zero_imp', 'theorem reset_member_of_empty_difference'),
        ('theorem closure_of_empty_escape', 'def predecessorMeaning'),
        ('/-- Test closure directly', 'def resetStepMeaning'),
        ('theorem resetStep_sound', 'theorem resetStepMeaning_iff'),
        ('def levels (', 'theorem levelMeaning_congr'),
        ('attribute [local irreducible] verifyStart levels', '/-- Verify child bounds'),
        ('def checkTables (', 'def checkTablesRestricted'),
        ('def check (bytes', 'end Replay'),
    ],
    'CertificateReset': [
        ('theorem reset_of_check', '/-- Execute a word'),
        ('theorem reset_word_of_check', '/-- The reset property'),
        ('structure PolicyRow', 'theorem reset_words_of_verified'),
        ('theorem reset_words_of_tables', 'end CertificateReset'),
    ],
    'PackedCoverage': [
        ('theorem coverage_of_check', 'theorem corrected_main_of_reset_words'),
        ('theorem corrected_main_of_tables', 'theorem corrected_main_of_restricted_tables'),
    ],
}

def remove_sections(text, sections):
    for start, end in sections:
        first = text.index(start)
        last = text.index(end, first)
        text = text[:first] + text[last:]
    return text


def assemble(certificate, *, packed=False, closure=False, dictionary=False):
    closure = closure or dictionary
    parts = ["\n".join(f"import {name}" for name in IMPORTS), "open scoped BigOperators"]
    for name in MODULES:
        text = (SOURCE / f"{name}.lean").read_text()
        sections = EXCLUDED.get(name, [])
        if closure and name == "DiagramPreimage":
            sections = [
                ("/-- Characterize a preimage computed", "/-- A relation on references"),
                ("private theorem mem_eraseReps", "def digitWidth"),
                ("inductive Diagram", "abbrev FieldMap"),
                ("def Diagram.eval", "def move"),
                ("def Diagram.pull", "abbrev Tables"),
                ("def decimalChoices", "namespace Replay"),
                *sections[1:],
            ]
        elif closure and name == "ResetCriterion":
            sections = [("/-- A rank on dead states", "theorem path_of_resetLevels")]
        elif closure and name == "CertificateReset":
            sections = [("theorem verified_of_ranks", "theorem reset_of_verified"), *sections]
        text = remove_sections(text, sections)
        if name == "DiagramPreimage":
            text = text.replace(
                "theorem TablesGrow.pullMeaning",
                "attribute [local irreducible] apply\n\ntheorem TablesGrow.pullMeaning", 1,
            )
            text = text.replace(
                "def resetStepMeaning",
                "attribute [local irreducible] seed\n\ndef resetStepMeaning", 1,
            )
        parts.append(strip_imports(text))

    layers, root = decode(certificate.read_bytes())
    exported = StringIO()
    with redirect_stdout(exported):
        emit(layers, root, packed=packed)
    parts.append(strip_imports(exported.getvalue()))
    if closure:
        parts.append(closure_source(layers, root, dictionary=dictionary))
    return "\n\n".join(parts) + "\n"


def closure_source(layers, root, *, dictionary):
    sections = [
        ("private def sextet", "private def varint"),
        ("private def readVarints", "private def copy"),
        ("/-- Decode a standalone stream", "private def readSlots"),
        ("/-- Decode one stream", "inductive PrefixTree"),
    ]
    if dictionary:
        sections += [
            ("/-- Each integer carries a byte count", "private def prefixBytes"),
            ("/-- Check the outgoing obligations", "def fixedRead"),
            ("theorem fixedRead_eq", "theorem checkDigit_sound"),
        ]
    else:
        sections += [
            ("private def prefixBytes", "/-- The identifiers are stored"),
            ("/-- Check the outgoing obligations", "theorem checkDigit_sound"),
        ]
    source = remove_sections((SOURCE / "PackedClosureIndexes.lean").read_text(), sections)
    indexes = closure_indexes(layers, root)
    data = pack_dictionary(indexes, 64) if dictionary else prefix_pack(pack_indexes(indexes))
    ids = ",".join(map(str, data["index_ids"]))
    decoder = dictionary_source(data) if dictionary else f"""
private def decoded : Option (Array PairIndex) := do
  let (tree, _) ← decodePrefixTree 32 {data["tree_bits"]}
  decodePrefix [{",".join(map(str, data["lengths"]))}] tree {chunk_source(data["blocks"])}
"""
    return strip_imports(source) + f"""

namespace A284516Certificate
open DiagramPreimage PackedClosureIndexes

{decoder}
private def schedule : Array Nat := #[{ids}]

def closureCheck : Bool :=
  checkDecoded tables root decoded schedule

theorem closure_of_check (accepted : closureCheck = true)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true :=
  checkDecoded_sound tables root decoded schedule accepted chosen source dest step member

end A284516Certificate
"""


def chunk_source(chunks):
    return "[" + ",".join(f"({count},{literal})" for count, literal in chunks) + "]"


def dictionary_source(data):
    width = data["block_slots"]
    dictionary = ",\n".join(
        "fun _=>" + chunk_source(chunks) for chunks in data["dictionary"]
    )
    names = [f"pi{i}" for i in range(len(data["blocks"]))]
    indexes = "\n".join(
        f"private def {name} : List ByteChunks := [" +
        ",".join("fun _=>" + chunk_source(chunks) for chunks in blocks) + "]"
        for name, blocks in zip(names, data["blocks"])
    )
    counts = ",".join(map(str, data["lengths"]))
    return f"""
private def codeTree : PrefixTree :=
  (decodePrefixTree 32 {data["tree_bits"]}).map Prod.fst |>.getD (.byte 0)

private abbrev ByteChunks := Unit → List (Nat × Nat)

private def dictionaryPayload : List ByteChunks := [{dictionary}]
private def dictionary : List (Unit → PairIndex) :=
  dictionaryPayload.zipIdx.map fun (block, i) _ =>
    (decodeDictionary (min {width} ({data["dictionary_size"]} - {width} * i)) codeTree (block ())).getD #[]

private def readDictionary (slot : Nat) : Option (List Nat) :=
  fixedRead {width} dictionary slot

{indexes}
private def packedIndexes : List (List ByteChunks) := [{",".join(names)}]

private def readIndexBlock (length blockIndex : Nat) (block : ByteChunks) : Option PairIndex :=
  decodeDictionaryBlock (min {width} (length - {width} * blockIndex))
    codeTree (block ()) readDictionary

private def packedLengths : List Nat := [{counts}]

private def readPackedBlock (index number : Nat) : Option PairIndex := do
  let length ← packedLengths[index]?
  let blocks ← packedIndexes[index]?
  let block ← blocks[number]?
  readIndexBlock length number block

private def decoded : Option (Array PairIndex) := do
  let indexes ← (packedLengths.zip packedIndexes).mapM fun (length, blocks) =>
    blocks.zipIdx.foldlM (fun rows (block, i) => do
      let tail ← readIndexBlock length i block
      return rows ++ tail) #[]
  return indexes.toArray
"""


def strip_imports(text):
    return "\n".join(
        line for line in text.splitlines()
        if not line.startswith(("import ", 'local notation "ℕ"'))
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--packed", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--closure-indexes", action="store_true")
    mode.add_argument("--closure-dictionary", action="store_true")
    args = parser.parse_args()
    print(assemble(args.certificate, packed=args.packed, closure=args.closure_indexes,
                   dictionary=args.closure_dictionary), end="")
