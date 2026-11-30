"""Emit the encoded child rows used by the recursive Faro join evaluator."""

import argparse

from check import patterns
from generate_ordinal_certificate import ordinal_certificate


def emit(width):
    namespace = f"FaroNineRecursiveChildrenW{width}"
    print(f"import FaroJoinOrdinals\n\nnamespace {namespace}\n")
    print("def fields : Array (Nat × Nat × Nat) := #[")
    print("  (0, 0, 0),")
    print("  (1, 0, 0),")
    for blocks in range(2, 9):
        count, representatives, _ = ordinal_certificate(blocks, width)
        bits = (count - 1).bit_length()
        payload = sum(ordinal << (bits * index) for index, ordinal in enumerate(representatives))
        suffix = "," if blocks < 8 else "]"
        print(f"  ({len(representatives)}, {bits}, {payload:#x}){suffix}")
    print(f"\nend {namespace}")


def emit_cache(width):
    namespace = f"FaroWidth{'Six' if width == 6 else 'Seven'}Cache"
    stride = 4 * width
    print(f"import FaroNineRecursiveChildrenW{width}")
    print("import FaroCachedLookup\n")
    print(f"open A394819 FaroNineRecursiveChildrenW{width}")
    print(f"namespace {namespace}\n")
    print("def cachedPayloads : Array Nat := #[0, 0,")
    for blocks in range(2, 7):
        words = sorted(patterns(blocks, width))
        keys = [sum(label << (4 * index) for index, label in enumerate(word)) for word in words]
        payload = sum(key << (stride * blocks * index) for index, key in enumerate(keys))
        suffix = "," if blocks < 6 else "]"
        print(f"  {payload:#x}{suffix}")
    print(f"""
def key (blocks index : Nat) : Nat :=
  (cachedPayloads[blocks]! >>> ({stride}*blocks*index)) % 2^({stride}*blocks)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked (b i : Nat) (positive : 1 < b) (small : b ≤ 6)
    (valid : i < (fields[b]!).1) :
    key b i = ordinalEncodedKeyAt {width} fields b b i := by
  have test (blocks : Nat) (hlo : 1 < blocks) (hhi : blocks ≤ 6) :
      (List.range (fields[blocks]!).1).all
        (fun j => key blocks j == ordinalEncodedKeyAt {width} fields blocks blocks j) = true := by
    interval_cases blocks <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (test b positive small) i (List.mem_range.mpr valid))

def join (blocks : Nat) : Nat → Nat :=
  packedJoinAtOrdinalWith {width} blocks (ordinalEncodedRowSize fields)
    (ordinalEncodedKeyAtCached {width} 6 fields key (blocks-1))

theorem join_eq (blocks ordinal : Nat) :
    join blocks ordinal =
      packedJoinAtOrdinalWith {width} blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt {width} fields (blocks-1)) ordinal := by
  unfold join
  apply packedJoinAtOrdinalWith_key_congr
  intro b _ hb i
  exact ordinalEncodedKeyAtCached_eq {width} 6 fields key checked (blocks-1) b i (by omega)

theorem eval_eq (ordinal : Nat) :
    packedJoinAtOrdinalWith {width} 9 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAtCached {width} 6 fields key 8) ordinal =
    packedJoinAtOrdinalWith {width} 9 (ordinalEncodedRowSize fields)
      (ordinalEncodedKeyAt {width} fields 8) ordinal :=
  join_eq 9 ordinal

end {namespace}""")


def emit_order_checks():
    batch_size = 96
    print("""import FaroRootOrder
import FaroWidthSixCache

open A394819 FaroNineRecursiveChildrenW6

namespace FaroWidthSixOrderedRows

def childKey (blocks : Nat) :=
  ordinalEncodedKeyAtCached 6 6 fields FaroWidthSixCache.key (blocks-1)

theorem matching (blocks size index : Nat) (_ : 0 < size) (smaller : size < blocks) :
    childKey blocks size index = ordinalEncodedKeyAt 6 fields size size index := by
  unfold childKey
  rw [ordinalEncodedKeyAtCached_eq 6 6 fields FaroWidthSixCache.key FaroWidthSixCache.checked
    (blocks-1) size index (by omega)]
  exact ordinalEncodedKeyAt_fuel_irrelevant 6 fields size (blocks-1) size (by omega) (by omega) index
""")
    print(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batchChecked (blocks batch : Nat) (lo : 1 < blocks) (hi : blocks ≤ 8)
    (inside : batch * {batch_size} + 1 < (fields[blocks]!).1) :
    checkEncodedOrdinalOrderBatch 6 blocks fields (childKey blocks) (batch * {batch_size}) {batch_size} = true := by
  interval_cases blocks""")
    for blocks in range(2, 9):
        row_size = len(patterns(blocks, 6))
        batch_count = (row_size - 2 + batch_size) // batch_size
        print(f"  · change batch * {batch_size} + 1 < {row_size} at inside")
        print(f"    have upper : batch < {batch_count} := by omega")
        print("    interval_cases batch <;> decide +kernel")
    print(f"""
theorem checks (blocks : Nat) (lo : 1 < blocks) (hi : blocks ≤ 8) :
    (decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2).IsChain
      (fun a b => checkOrdinalOrder 6 blocks (ordinalEncodedRowSize fields)
        (childKey blocks) a b = true) := by
  apply encodedOrdinalOrder_of_batches 6 blocks fields (childKey blocks) {batch_size} (by decide)
  intro batch inside
  exact batchChecked blocks batch lo hi inside

theorem ordered
    (sound : ∀ size, 0 < size → size ≤ 8 →
      ((ordinalEncodedRows 6 fields)[size]!).toList ⊆ (packedJoinTable 6 size)[size]!) :
    ∀ blocks, 0 < blocks → blocks ≤ 8 →
      ((ordinalEncodedRow 6 fields blocks).map (packedLexKey (blocks * 6))).IsChain (· < ·) :=
  ordinalEncodedRows_ordered (by decide) (by decide) fields childKey matching (by decide) sound checks

end FaroWidthSixOrderedRows""")


def emit_sparse_cache():
    page_size = 64
    key_bits = 4 * 7 * 7
    words = sorted(patterns(7, 7))
    # The ten busiest pages during the full width-seven root duplicate check.
    pages = (0, 1, 2, 3, 4, 5, 6, 10, 11, 19)
    page_count = (len(words) + page_size - 1) // page_size
    slots = {page: index + 1 for index, page in enumerate(pages)}
    print("""import FaroWidthSevenCache

open A394819 FaroNineRecursiveChildrenW7

namespace FaroWidthSevenSparseCache
""")
    print(f"private def slots : Array Nat := #[{', '.join(str(slots.get(p, 0)) for p in range(page_count))}]")
    print("private def payloads : Array Nat := #[0,")
    for page in pages:
        group = words[page * page_size:(page + 1) * page_size]
        assert len(group) == page_size
        keys = [sum(label << (4 * index) for index, label in enumerate(word)) for word in group]
        payload = sum(key << (key_bits * index) for index, key in enumerate(keys))
        print(f"  {payload:#x}" + ("]" if page == pages[-1] else ","))
    print(f"""
private def pageKey (page offset : Nat) : Nat :=
  (payloads[slots[page]!]! >>> ({key_bits} * offset)) % 2^{key_bits}

private def fallback :=
  ordinalEncodedKeyAtCached 7 6 fields FaroWidthSevenCache.key 7 7

def key (blocks index : Nat) : Nat :=
  if blocks ≤ 6 then FaroWidthSevenCache.key blocks index
  else if slots[index / {page_size}]! = 0 then fallback index
  else pageKey (index / {page_size}) (index % {page_size})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pageChecked (page : Nat) (bound : page < {page_count}) (hit : slots[page]! ≠ 0) :
    (List.range {page_size}).all (fun offset =>
      pageKey page offset == fallback (page * {page_size} + offset)) = true := by
  interval_cases page <;> first | exact (hit (by decide)).elim | decide +kernel

theorem checked (blocks index : Nat) (positive : 1 < blocks) (small : blocks ≤ 7)
    (inside : index < (fields[blocks]!).1) :
    key blocks index = ordinalEncodedKeyAt 7 fields blocks blocks index := by
  by_cases h : blocks ≤ 6
  · exact (if_pos h).trans (FaroWidthSevenCache.checked blocks index positive h inside)
  have eq : blocks = 7 := by omega
  subst blocks
  have fallbackEq : fallback index = ordinalEncodedKeyAt 7 fields 7 7 index :=
    ordinalEncodedKeyAtCached_eq 7 6 fields FaroWidthSevenCache.key FaroWidthSevenCache.checked
      7 7 index (by decide)
  change index < {len(words)} at inside
  unfold key
  rw [if_neg (by decide : ¬ 7 ≤ 6)]
  split
  · exact fallbackEq
  · rename_i hit
    have eq := beq_iff_eq.mp (List.all_eq_true.mp
      (pageChecked (index / {page_size}) (by omega) hit) (index % {page_size})
      (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    rw [Nat.mul_comm (index / {page_size}), Nat.div_add_mod] at eq
    exact eq.trans fallbackEq

def join (blocks : Nat) : Nat → Nat :=
  packedJoinAtOrdinalWith 7 blocks (ordinalEncodedRowSize fields)
    (ordinalEncodedKeyAtCached 7 7 fields key (blocks-1))

theorem join_eq (blocks ordinal : Nat) :
    join blocks ordinal =
      packedJoinAtOrdinalWith 7 blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt 7 fields (blocks-1)) ordinal := by
  unfold join
  apply packedJoinAtOrdinalWith_key_congr
  intro size _ smaller index
  exact ordinalEncodedKeyAtCached_eq 7 7 fields key checked (blocks-1) size index (by omega)

end FaroWidthSevenSparseCache""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(6, 7))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cache", action="store_true", help="emit a checked cache through six blocks")
    mode.add_argument("--order-checks", action="store_true", help="emit width-six child ordering checks")
    mode.add_argument("--sparse-cache", action="store_true", help="emit hot width-seven child cache pages")
    args = parser.parse_args()
    if args.order_checks:
        if args.width != 6:
            parser.error("--order-checks requires width 6")
        emit_order_checks()
    elif args.sparse_cache:
        if args.width != 7:
            parser.error("--sparse-cache requires width 7")
        emit_sparse_cache()
    else:
        (emit_cache if args.cache else emit)(args.width)
