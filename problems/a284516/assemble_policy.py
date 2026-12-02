"""Assemble the domain, override policy and conditional coverage theorem."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import iter_unpack

from assemble_restricted import SOURCE, assemble, remove_sections, strip_imports
from export_reset_policy import emit
from pack_closure_indexes import pack_words


def policy_source(policy):
    source = (SOURCE / "CertificateReset.lean").read_text()
    start = source.index("structure PolicyRow")
    stop = source.index("theorem resetWords_of_policyDiagram")
    checker = remove_sections(source[start:stop], [
        ("/-- Check one chosen move", "private def contextKey"),
        ("/-- States admitted", "theorem resetWords_of_policy"),
        ("/-- Visit accepted contexts without", "/-- Visit accepted contexts, threading"),
    ])
    codec = (SOURCE / "PackedClosureIndexes.lean").read_text()
    codec = codec[:codec.index("private def readSlots")]
    codec = remove_sections(codec, [("private def readVarints", "private def copy")])
    encoded = StringIO()
    with redirect_stdout(encoded):
        emit(policy.read_bytes(), has_default=True)
    return checker, strip_imports(codec) + "\nend PackedClosureIndexes", strip_imports(encoded.getvalue())


def assemble_policy(domain, policy):
    base = remove_sections(assemble(domain, packed=True), [
        ("theorem restrictedRounds_inclusion", "def verifyRestrictedStart"),
        ("def finishRestricted", "end Replay"),
        ("theorem reset_of_verified", "/-- Execute a word"),
        ("theorem reset_words_of_verified", "end CertificateReset"),
        ("theorem corrected_main_of_restricted_tables", "end PackedCoverage"),
    ])
    base = base[:base.index("namespace A284516Certificate")].rstrip()
    checker, codec, encoded_policy = policy_source(policy)
    base = base.replace("end CertificateReset", checker + "end CertificateReset", 1)
    words = tuple(word for (word,) in iter_unpack("<H", domain.read_bytes()))
    return "\n\n".join((base, codec, encoded_policy, conclusion(pack_words(words))))


def conclusion(payload):
    return r'''namespace A284516PolicyAssembly
open DiagramPreimage DiagramPreimage.Replay CertificateReset

private def decodeDomain (words : List Nat) : Option (Tables × Nat) := do
  let mut remaining := words
  let mut tables := #[]
  for depth in [:10] do
    let size :: rest := remaining | none
    remaining := rest
    let mut layer := #[]
    for _ in [:size] do
      let (children, rest) := remaining.splitAt (digitWidth depth)
      if children.length != digitWidth depth then return ← none
      layer := layer.push children.toArray
      remaining := rest
    tables := tables.push layer
  match remaining with
  | [root] => some (tables, root)
  | _ => none

def domain : Option (Tables × Nat) := do
  let words ← PackedClosureIndexes.decodePackedWords "''' + payload + r'''"
  decodeDomain words

def accept : Option (Tables × Nat) → Option PolicyDiagram → Bool
  | some (tables, root), some policy => checkPolicyTables tables root policy
  | _, _ => false

def check : Bool := accept domain A284516ResetPolicy.policy

private theorem accept_sound (tables : Option (Tables × Nat)) (policy : Option PolicyDiagram)
    (accepted : accept tables policy = true) : ResetWords := by
  cases tables with
  | none => simp [accept] at accepted
  | some decoded =>
    obtain ⟨tab, root⟩ := decoded
    cases policy with
    | none => simp [accept] at accepted
    | some strategy => exact checkPolicyTables_sound tab root strategy accepted

attribute [local irreducible] domain A284516ResetPolicy.policy

theorem corrected_main (accepted : check = true) :
    ∃ terms, PackedCoverage.IsEarliest terms ∧
      ∀ value, PackedCoverage.PossibleTerm value → value ∈ Set.range terms :=
  PackedCoverage.corrected_main_of_reset_words
    (accept_sound domain A284516ResetPolicy.policy accepted)

end A284516PolicyAssembly'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("domain", type=Path, help="reachable-domain certificate")
    parser.add_argument("policy", type=Path, help="ascending override-policy certificate")
    args = parser.parse_args()
    print(assemble_policy(args.domain, args.policy))
