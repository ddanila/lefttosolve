import FaroFast

namespace A394819

private def packedOnes : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 16 * packedOnes n

theorem packWord_append (left right : List ℕ) :
    packWord (left ++ right) = packWord left + 16^left.length * packWord right := by
  induction left with
  | nil => simp [packWord]
  | cons label tail ih =>
    simp only [List.cons_append, packWord, List.length_cons, ih, pow_succ]
    ring

private theorem packWord_shift (word : List ℕ) (offset : ℕ) :
    packWord (word.map (· + offset)) = packWord word + offset * packedOnes word.length := by
  induction word with
  | nil => simp [packWord, packedOnes]
  | cons label tail ih =>
    simp only [List.map_cons, packWord, List.length_cons, packedOnes, ih]
    ring

/-- Concatenate packed label words arithmetically and decode them only
when the split also permits a shuffle. -/
def packedJoin (width i j left right : ℕ) : List ℕ :=
  let leftLength := i*width
  let rightLength := j*width
  let appendKey := left + 16^leftLength * (right + i*packedOnes rightLength)
  if i ∣ j ∨ j ∣ i then
    let l := unpackWord leftLength left
    let r := (unpackWord rightLength right).map (· + i)
    [appendKey, packWord (canonicalSequential (faroSequential l r))]
  else [appendKey]

theorem packedJoin_eq (width i j : ℕ) (left right : List ℕ)
    (hl : left.length = i*width) (hr : right.length = j*width)
    (hleft : ∀ a ∈ left, a < 16) (hright : ∀ a ∈ right, a < 16) :
    packedJoin width i j (packWord left) (packWord right) =
      (joinPatterns i j left right).map packWord := by
  have hul := unpack_pack hleft
  have hur := unpack_pack hright
  rw [hl] at hul
  rw [hr] at hur
  by_cases hd : i ∣ j ∨ j ∣ i <;>
    simp [packedJoin, joinPatterns, hd, hul, hur, packWord_append,
      packWord_shift, canonicalSequential_eq, faroSequential_eq, hl, hr]

/-- Bottom-up enumeration with a packed concatenation path. -/
def packedJoinTable (width : ℕ) : ℕ → Array (List ℕ)
  | 0 => #[[]]
  | 1 => #[[], [0]]
  | n+2 =>
    let previous := packedJoinTable width (n+1)
    let seen := (List.range (n+1)).foldl (fun (seen : Std.TreeSet ℕ) k =>
      let i := k+1
      let j := n+2-i
      previous[i]!.foldl (fun seen left =>
        previous[j]!.foldl (fun seen right =>
          (packedJoin width i j left right).foldl (fun keys key => keys.insert key) seen)
          seen) seen) {}
    previous.push seen.toList

def packedJoinCount (n width : ℕ) : ℕ := ((packedJoinTable width n)[n]!).length

end A394819
