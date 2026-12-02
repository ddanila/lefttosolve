"""Assemble the domain, override policy and conditional coverage theorem."""

import argparse
from base64 import b64encode
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import iter_unpack

from assemble_restricted import SOURCE, assemble, decode, remove_sections, strip_imports
from export_reset_policy import emit, emit_bit_chunks, emit_chunks, emit_delta_chunks
from pack_closure_indexes import pack_word_blocks, pack_words


def policy_source(policy, block_rows, bit_rows, delta_rows):
    source = (SOURCE / "CertificateReset.lean").read_text()
    start = source.index("structure PolicyRow")
    stop = source.index("theorem resetWords_of_policyDiagram")
    checker = remove_sections(source[start:stop], [
        ("/-- Check one chosen move", "private def contextKey"),
        ("/-- States admitted", "theorem resetWords_of_policy"),
        ("/-- Visit accepted contexts without", "/-- Visit accepted contexts, threading"),
        ("/-- Use one simulation per digit", "/-- Use separate proofs of row validity"),
    ])
    codec = (SOURCE / "PackedClosureIndexes.lean").read_text()
    codec = codec[:codec.index("private def readSlots")]
    codec = remove_sections(codec, [("private def readVarints", "private def copy")])
    encoded = StringIO()
    with redirect_stdout(encoded):
        if delta_rows is not None:
            emit_delta_chunks(policy.read_bytes(), True, delta_rows)
        elif bit_rows is not None:
            emit_bit_chunks(policy.read_bytes(), True, bit_rows)
        elif block_rows is None:
            emit(policy.read_bytes(), has_default=True)
        else:
            emit_chunks(policy.read_bytes(), True, block_rows)
    return checker, strip_imports(codec) + "\nend PackedClosureIndexes", strip_imports(encoded.getvalue())


def assemble_policy(domain, policy, *, domain_words=None, domain_ops=None, domain_rows=None,
                    policy_rows=None, policy_bit_rows=None, policy_delta_rows=None,
                    domain_hex=False, domain_indexed=False):
    base = remove_sections(assemble(domain, packed=True), [
        ("theorem restrictedRounds_inclusion", "def verifyRestrictedStart"),
        ("def finishRestricted", "end Replay"),
        ("theorem reset_of_verified", "/-- Execute a word"),
        ("theorem reset_words_of_verified", "end CertificateReset"),
        ("theorem corrected_main_of_restricted_tables", "end PackedCoverage"),
    ])
    base = base[:base.index("namespace A284516Certificate")].rstrip()
    checker, codec, encoded_policy = policy_source(policy, policy_rows, policy_bit_rows, policy_delta_rows)
    base = base.replace("end CertificateReset", checker + "end CertificateReset", 1)
    raw = domain.read_bytes()
    if domain_rows is not None:
        encoded_domain = bit_domain_source(*decode(raw), domain_rows,
                                           numeric=domain_hex or domain_indexed, indexed=domain_indexed)
        main = conclusion(encoded_domain, use_word_decoder=False)
    else:
        words = tuple(word for (word,) in iter_unpack("<H", raw))
        encoded_domain = (streamed_domain_source(words, domain_ops) if domain_ops is not None
                          else domain_source(words, domain_words))
        main = conclusion(encoded_domain)
    if (domain_hex or domain_indexed) and policy_delta_rows:
        return "\n\n".join((base, encoded_policy, main))
    parts = (base, codec, encoded_policy, main)
    return "\n\n".join(parts)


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


def bit_domain_source(layers, root, block_rows, *, numeric=False, indexed=False):
    declarations = ["""
private def readFields (base : Nat) : Nat → Nat → Nat → List Nat → List Nat × Nat
  | 0, _, data, _ => ([], data)
  | width + 1, mask, data, prior =>
    let changed := mask % 2 == 1
    let value := if changed then data % base else prior.headD 0
    let next := if changed then data / base else data
    let (tail, rest) := readFields base width (mask / 2) next prior.tail
    (value :: tail, rest)

"""]
    if indexed:
        return "\n".join(declarations + [indexed_domain_source(layers, root, block_rows)])
    declarations.append("""
private def readRows (width base : Nat) : Nat → Nat → List Nat → Array Row → Array Row
  | 0, _, _, rows => rows
  | count + 1, data, prior, rows =>
    let marker := 2 ^ width
    let (row, rest) := readFields base width ((data / 2) % marker) (data / (2 * marker))
      (if data % 2 = 1 then prior else [])
    readRows width base count rest row (rows.push row.toArray)

""")
    if numeric:
        declarations.append("""
private def readBlock (width bits count data : Nat) : Array Row :=
  readRows width (2 ^ bits) count data [] #[]
""")
    else:
        declarations.append("""
private def readBlock (width bits count : Nat) (payload : String) : Option (Array Row) := do
  let data ← PackedClosureIndexes.decodeLittleEndian payload
  return readRows width (2 ^ bits) count data [] #[]
""")
    previous_count = 1
    for depth, layer in enumerate(layers):
        width = 2 * depth + 3
        child_bits = previous_count.bit_length()
        names = []
        for offset in range(0, len(layer), block_rows):
            rows = layer[offset:offset + block_rows]
            name = f"rows{depth}_{offset // block_rows}"
            names.append(name)
            data, used = pack_domain_rows(rows, width, child_bits)
            if numeric:
                payload = f"{data:#x}"
            else:
                encoded = b64encode(data.to_bytes((used + 7) // 8, "little")).decode("ascii")
                payload = f'"{encoded}"'
            declarations.append(
                f'def {name} (_ : Unit) := readBlock {width} {child_bits} {len(rows)} {payload}')
        result_type = "Array Row" if numeric else "Option (Array Row)"
        declarations.append(f'def layer{depth} : List (Unit → {result_type}) := [{", ".join(names)}]')
        previous_count = len(layer)
    if numeric:
        names = ", ".join(f"materialize layer{i}" for i in range(len(layers)))
        declarations.append(f"""
def materialize (blocks : List (Unit → Array Row)) : Array Row :=
  blocks.foldl (fun rows block => rows ++ block ()) #[]

def tables : Tables := #[{names}]

def domain : Option (Tables × Nat) := some (tables, {root})""")
        return "\n".join(declarations)
    names = ", ".join(f"layer{i}" for i in range(len(layers)))
    declarations.append(f'''
def domain : Option (Tables × Nat) := do
  let layers ← [{names}].mapM fun blocks =>
    blocks.foldlM (fun acc block => (block ()).map (acc ++ ·)) #[]
  return (layers.toArray, {root})''')
    return "\n".join(declarations)


def indexed_domain_source(layers, root, block_rows):
    declarations = ["""
private def readRowAt (width base : Nat) (index data : Nat) (prior : List Nat) : Row :=
  let marker := 2 ^ width
  let (row, rest) := readFields base width ((data / 2) % marker) (data / (2 * marker))
    (if data % 2 = 1 then prior else [])
  match index with
  | 0 => row.toArray
  | next + 1 => readRowAt width base next rest row

def readIndexedRow (width bits rows : Nat) (groups : Array (Unit → Array Nat)) (index : Nat) : Row :=
  if rows = 0 then #[] else
    let packet := index / rows
    let group := groups[packet / 32]?.getD (fun _ => #[])
    readRowAt width (2 ^ bits) (index % rows) ((group ())[packet % 32]?.getD 0) []
"""]
    previous_count = 1
    for depth, layer in enumerate(layers):
        width = 2 * depth + 3
        bits = previous_count.bit_length()
        payloads = [f"{pack_domain_rows(layer[offset:offset + block_rows], width, bits)[0]:#x}"
                    for offset in range(0, len(layer), block_rows)]
        groups = [f"(fun _ => #[{', '.join(payloads[start:start + 32])}])"
                  for start in range(0, len(payloads), 32)]
        declarations.append(f"""def packets{depth} : Array (Unit → Array Nat) := #[{", ".join(groups)}]
def readLayer{depth} : Nat → Row := readIndexedRow {width} {bits} {block_rows} packets{depth}
def layer{depth} : Array Row := Array.ofFn fun row : Fin {len(layer)} => readLayer{depth} row.val""")
        previous_count = len(layer)
    names = ", ".join(f"layer{i}" for i in range(len(layers)))
    declarations.append(f"""
def tables : Tables := #[{names}]

def domain : Option (Tables × Nat) := some (tables, {root})""")
    return "\n\n".join(declarations)


def pack_domain_rows(rows, width, child_bits):
    previous = (0,) * width
    data = used = 0
    for row in rows:
        differing = [[i for i, (child, old) in enumerate(zip(row, reference)) if child != old]
                     for reference in ((0,) * width, previous)]
        tag = int(len(differing[1]) < len(differing[0]))
        changed = differing[tag]
        mask = sum(1 << i for i in changed)
        data |= (tag + 2 * mask) << used
        used += width + 1
        for field in changed:
            data |= row[field] << used
            used += child_bits
        previous = row
    return data, used


def conclusion(encoded_domain, *, use_word_decoder=True):
    header = """namespace A284516PolicyAssembly
open DiagramPreimage DiagramPreimage.Replay CertificateReset
"""
    word_decoder = """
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
"""
    return header + (word_decoder if use_word_decoder else "") + "\n" + encoded_domain + r'''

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
    domain_blocks.add_argument("--domain-rows", type=int, help="domain rows per fixed-width bit-packed block")
    domain_format = parser.add_mutually_exclusive_group()
    domain_format.add_argument("--domain-hex", action="store_true", help="use numeric literals with --domain-rows")
    domain_format.add_argument("--domain-indexed", action="store_true", help="index numeric row blocks directly")
    policy_blocks = parser.add_mutually_exclusive_group()
    policy_blocks.add_argument("--policy-rows", type=int, help="policy rows per compression block")
    policy_blocks.add_argument("--policy-bit-rows", type=int, help="policy rows per fixed-width block")
    policy_blocks.add_argument("--policy-delta-rows", type=int, help="policy rows per numeric difference block")
    args = parser.parse_args()
    if (args.domain_hex or args.domain_indexed) and args.domain_rows is None:
        parser.error("--domain-hex and --domain-indexed require --domain-rows")
    for flag, size in (("--domain-words", args.domain_words), ("--domain-ops", args.domain_ops),
                       ("--domain-rows", args.domain_rows),
                       ("--policy-rows", args.policy_rows), ("--policy-bit-rows", args.policy_bit_rows),
                       ("--policy-delta-rows", args.policy_delta_rows)):
        if size is not None and size < 1:
            parser.error(f"{flag} must be positive")
    print(assemble_policy(args.domain, args.policy, domain_words=args.domain_words, domain_ops=args.domain_ops,
                          domain_rows=args.domain_rows,
                          policy_rows=args.policy_rows, policy_bit_rows=args.policy_bit_rows,
                          policy_delta_rows=args.policy_delta_rows, domain_hex=args.domain_hex,
                          domain_indexed=args.domain_indexed))
