import FaroPackedPaired

namespace A394819

/-- A column describes contiguous fragments of the two words. -/
structure PairDictionaryColumn where
  leftDigits : ℕ
  rightDigits : ℕ
  indexBits : ℕ
  entries : Array ℕ

private def base64Digit (byte : UInt8) : ℕ :=
  let n := byte.toNat
  if n = 43 then 62
  else if n = 47 then 63
  else if n ≤ 57 then n - 48 + 52
  else if n ≤ 90 then n - 65
  else if n ≤ 122 then n - 97 + 26 else 0

private def packedBase64 : List UInt8 → ℕ
  | [] => 0
  | byte :: tail => base64Digit byte + 64 * packedBase64 tail

/-- The generated payload is ASCII, so read the UTF-8 bytes directly. -/
def pairBase64Nat (payload : String) : ℕ :=
  packedBase64 payload.toUTF8.data.toList

private def readDictionaryPair : List PairDictionaryColumn → ℕ → ℕ → ℕ → ℕ → ℕ → PackedPair
  | [], _, _, _, left, right => (left, right)
  | column :: columns, payload, leftPlace, rightPlace, left, right =>
    let indexBase := 2^column.indexBits
    let slot := payload % indexBase
    let stride := 4 * (column.leftDigits + column.rightDigits)
    let block := column.entries[slot / 64]!
    let entry := (block / 2^(stride * (slot % 64))) % (2^stride)
    let leftBase := 16^column.leftDigits
    let rightBase := 16^column.rightDigits
    readDictionaryPair columns (payload / indexBase) (leftPlace*leftBase) (rightPlace*rightBase)
      (left + leftPlace*(entry % leftBase)) (right + rightPlace*(entry / leftBase))

private def readDictionaryRows (columns : List PairDictionaryColumn) (rowBase : ℕ) :
    ℕ → ℕ → List PackedPair
  | 0, _ => []
  | n+1, payload =>
    readDictionaryPair columns (payload % rowBase) 1 1 0 0 ::
      readDictionaryRows columns rowBase n (payload / rowBase)

/-- Decode proposed keys. The coverage checker verifies the decoded rows separately. -/
def decodePairDictionaryNat (columns : List PairDictionaryColumn) (count payload : ℕ) :
    List PackedPair :=
  let rowBase := 2^(columns.foldl (fun bits column => bits+column.indexBits) 0)
  readDictionaryRows columns rowBase count payload

def decodePairDictionary (columns : List PairDictionaryColumn) (count : ℕ) (payload : String) :
    List PackedPair :=
  decodePairDictionaryNat columns count (pairBase64Nat payload)

/-- Keep text decoding local to two rows at a time. -/
def decodePairDictionaryBlocks (columns : List PairDictionaryColumn) : ℕ → List String → List PackedPair
  | _, [] => []
  | count, payload :: blocks =>
    decodePairDictionary columns (min 2 count) payload ++
      decodePairDictionaryBlocks columns (count-2) blocks

end A394819
