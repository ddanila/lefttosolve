import FaroBatches

namespace A394819

/-- Each record contains the shared prefix length (offset by 33),
followed by pairs of base-eight labels packed into printable characters. -/
def decodeFaroChunk (width : ℕ) (encoded : String) : List (List ℕ) :=
  let records := List.splitOnPTR (· == '|') encoded.toList
  let (_, reversed) := records.foldl (fun (previous, words) record =>
    match record with
    | [] => (previous, words)
    | first :: suffix =>
      let labels := suffix.flatMap (fun c =>
        let pair := c.toNat - 33
        [pair / 8, pair % 8])
      let word := (previous.take (first.toNat - 33) ++ labels).take width
      (word, word :: words)) (([] : List ℕ), ([] : List (List ℕ)))
  reversed.reverse

end A394819
