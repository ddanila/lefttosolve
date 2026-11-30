import FaroPackedPaired

namespace A394819

/-- A column describes contiguous fragments of the two words. -/
structure PairDictionaryColumn where
  leftDigits : ℕ
  rightDigits : ℕ
  indexBits : ℕ
  entries : Array ℕ

private def base64Digit (c : Char) : ℕ :=
  let n := c.toNat
  if n ≤ 57 then n - 48 + 52
  else if n ≤ 90 then n - 65
  else if n ≤ 122 then n - 97 + 26 else 0

private def packedBase64 : List Char → ℕ
  | [] => 0
  | c :: tail =>
    let n := c.toNat
    let digit := if n = 43 then 62 else if n = 47 then 63 else base64Digit c
    digit + 64 * packedBase64 tail

def pairBase64Nat (payload : String) : ℕ :=
  packedBase64 payload.toList

private def readDictionaryPair : List PairDictionaryColumn → ℕ → PackedPair × ℕ
  | [], rest => ((0,0), rest)
  | column :: columns, payload =>
    let slot := payload % (2^column.indexBits)
    let stride := 4 * (column.leftDigits + column.rightDigits)
    let block := column.entries[slot / 64]!
    let entry := (block / 2^(stride * (slot % 64))) % (2^stride)
    let shift := 4 * column.leftDigits
    let left := entry % (2^shift)
    let right := entry / 2^shift
    let (tail, rest) := readDictionaryPair columns (payload / 2^column.indexBits)
    ((left + (tail.1 * 2^shift), right + (tail.2 * 2^(4*column.rightDigits))), rest)

private def readDictionaryRows (columns : List PairDictionaryColumn) : ℕ → ℕ → List PackedPair
  | 0, _ => []
  | n+1, payload =>
    let (pair, rest) := readDictionaryPair columns payload
    pair :: readDictionaryRows columns n rest

/-- Decode proposed keys. The coverage checker verifies the decoded rows separately. -/
def decodePairDictionary (columns : List PairDictionaryColumn) (count : ℕ) (payload : String) :
    List PackedPair :=
  readDictionaryRows columns count (pairBase64Nat payload)

end A394819
