"""Assemble the domain, override policy and conditional coverage theorem."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import iter_unpack

from assemble_restricted import SOURCE, assemble, remove_sections, strip_imports
from export_reset_policy import emit, emit_chunks
from pack_closure_indexes import pack_word_blocks, pack_words


def policy_source(policy, block_rows):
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
        if block_rows is None:
            emit(policy.read_bytes(), has_default=True)
        else:
            emit_chunks(policy.read_bytes(), True, block_rows)
    return checker, strip_imports(codec) + "\nend PackedClosureIndexes", strip_imports(encoded.getvalue())


def assemble_policy(domain, policy, *, domain_words=None, domain_ops=None, policy_rows=None):
    base = remove_sections(assemble(domain, packed=True), [
        ("theorem restrictedRounds_inclusion", "def verifyRestrictedStart"),
        ("def finishRestricted", "end Replay"),
        ("theorem reset_of_verified", "/-- Execute a word"),
        ("theorem reset_words_of_verified", "end CertificateReset"),
        ("theorem corrected_main_of_restricted_tables", "end PackedCoverage"),
    ])
    base = base[:base.index("namespace A284516Certificate")].rstrip()
    checker, codec, encoded_policy = policy_source(policy, policy_rows)
    base = base.replace("end CertificateReset", checker + "end CertificateReset", 1)
    words = tuple(word for (word,) in iter_unpack("<H", domain.read_bytes()))
    encoded_domain = (streamed_domain_source(words, domain_ops) if domain_ops is not None
                      else domain_source(words, domain_words))
    return "\n\n".join((base, codec, encoded_policy, conclusion(encoded_domain)))


def domain_source(words, block_words):
    if block_words is None:
        return f'''def domain : Option (Tables × Nat) := do
  let words ← PackedClosureIndexes.decodePackedWords "{pack_words(words)}"
  decodeDomain words'''
    chunks = [pack_words(words[i:i + block_words]) for i in range(0, len(words), block_words)]
    definitions = "\n".join(
        f'def domainChunk{i} (_ : Unit) := PackedClosureIndexes.decodePackedWords "{chunk}"'
        for i, chunk in enumerate(chunks)
    )
    names = ", ".join(f"domainChunk{i}" for i in range(len(chunks)))
    return definitions + f'''

def domainChunks : List (Unit → Option (List Nat)) := [{names}]

def domain : Option (Tables × Nat) := do
  let blocks ← domainChunks.mapM fun read => read ()
  decodeDomain blocks.flatten'''


def streamed_domain_source(words, block_ops):
    chunks = pack_word_blocks(words, block_ops)
    definitions = "\n".join(
        f'def domainBlock{i} (start : Array Nat) := PackedClosureIndexes.decodePackedWordsFrom start "{chunk}"'
        for i, chunk in enumerate(chunks)
    )
    names = ", ".join(f"domainBlock{i}" for i in range(len(chunks)))
    return definitions + f'''

def domainBlocks : List (Array Nat → Option (Array Nat)) := [{names}]

def domain : Option (Tables × Nat) := do
  let words ← domainBlocks.foldlM (fun acc block => block acc) #[]
  decodeDomain words.toList'''


def conclusion(encoded_domain):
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

''' + encoded_domain + r'''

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
    domain_blocks = parser.add_mutually_exclusive_group()
    domain_blocks.add_argument("--domain-words", type=int, help="domain words per independent block")
    domain_blocks.add_argument("--domain-ops", type=int, help="domain compression operations per streamed block")
    parser.add_argument("--policy-rows", type=int, help="policy rows per compression block")
    args = parser.parse_args()
    for flag, size in (("--domain-words", args.domain_words), ("--domain-ops", args.domain_ops),
                       ("--policy-rows", args.policy_rows)):
        if size is not None and size < 1:
            parser.error(f"{flag} must be positive")
    print(assemble_policy(args.domain, args.policy, domain_words=args.domain_words, domain_ops=args.domain_ops,
                          policy_rows=args.policy_rows))
