import FaroPackedBatches

namespace A394819

private def decodeKeySuffix : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, payload, _ => (0, payload)
  | count+1, payload, old =>
    let literal := payload % 2 == 1
    let label := if literal then (payload / 2) % 8 else old % 16
    let next := if literal then payload / 16 else payload / 2
    let (tail, remainder) := decodeKeySuffix count next (old / 16)
    (label + 16*tail, remainder)

/-- Decode the prefix and predicted suffix directly into a packed base-16 key. -/
private def readKeyRows (length : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count+1, payload, previous =>
    let shared := payload % 64
    let base := 16^shared
    let (suffix, remainder) := decodeKeySuffix (length-shared) (payload/64) (previous/base)
    let key := previous % base + base*suffix
    key :: readKeyRows length count remainder key

def decodePackedKeyChunk (length count payload : ℕ) : List ℕ :=
  readKeyRows length count payload 0

end A394819
