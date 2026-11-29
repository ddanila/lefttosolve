import OMAStatements.S_oeis_a394819

namespace A394819

open OMA.S_oeis_a394819

/-- Relabeling cards commutes with the platform's Faro operation. -/
theorem map_faro (f : ℕ → ℕ) (left right : List ℕ) :
    (faro left right).map f = faro (left.map f) (right.map f) := by
  simp only [faro, List.length_map]
  split <;>
    simp [List.map_flatMap, List.zipIdx_map, List.flatMap_map]

/-- Normalize a label word by numbering labels in order of first occurrence. -/
def canonical (word : List ℕ) : List ℕ :=
  let labels := word.eraseDups
  word.map labels.idxOf

/-- Form canonical outputs from a pair of disjoint canonical words. -/
def joinPatterns (leftCount rightCount : ℕ) (left right : List ℕ) : List (List ℕ) :=
  let shifted := right.map (· + leftCount)
  if leftCount ∣ rightCount ∨ rightCount ∣ leftCount then
    [left ++ shifted, canonical (faro left shifted)]
  else [left ++ shifted]

/-- Store one representative per output in a balanced search tree. -/
def distinctPatterns (words : List (List ℕ)) : List (List ℕ) :=
  (words.foldl (fun (seen : Std.TreeSet (List ℕ)) word => seen.insert word) {}).toList

theorem mem_distinctPatterns (word : List ℕ) (words : List (List ℕ)) :
    word ∈ distinctPatterns words ↔ word ∈ words := by
  have h (seen : Std.TreeSet (List ℕ)) (rest : List (List ℕ)) :
      word ∈ rest.foldl (fun s w => s.insert w) seen ↔ word ∈ seen ∨ word ∈ rest := by
    induction rest generalizing seen with
    | nil => simp
    | cons head tail ih =>
      rw [List.foldl_cons, ih, Std.TreeSet.mem_insert]
      simp only [List.mem_cons]
      aesop
  simpa [distinctPatterns] using h {} words

theorem distinctPatterns_nodup (words : List (List ℕ)) :
    (distinctPatterns words).Nodup := by
  let seen := words.foldl (fun (s : Std.TreeSet (List ℕ)) word => s.insert word) {}
  change seen.toList.Nodup
  have h := Std.TreeSet.distinct_toList (t := seen)
  exact h.imp (fun hab he => hab (by simp [he]))

/-- A bottom-up table of relabeling classes, indexed by positive block count. -/
def patternTable (width : ℕ) : ℕ → Array (List (List ℕ))
  | 0 => #[[]]
  | 1 => #[[], [List.replicate width 0]]
  | n+2 =>
    let previous := patternTable width (n+1)
    let next := (List.range (n+1)).flatMap fun i =>
      let leftCount := i+1
      let rightCount := n+2-leftCount
      previous[leftCount]!.flatMap fun left =>
        previous[rightCount]!.flatMap fun right => joinPatterns leftCount rightCount left right
    previous.push (distinctPatterns next)

def patternCount (blocks width : ℕ) : ℕ :=
  ((patternTable width blocks)[blocks]!).length

/-- Encode nine-block label words as base-16 numerals, with the first
label in the lowest place. The word length is supplied on decoding. -/
def packWord : List ℕ → ℕ
  | [] => 0
  | label :: tail => label + 16 * packWord tail

def unpackWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | length+1, value => value % 16 :: unpackWord length (value / 16)

theorem unpack_pack {word : List ℕ} (h : ∀ j ∈ word, j < 16) :
    unpackWord word.length (packWord word) = word := by
  induction word with
  | nil => rfl
  | cons label tail ih =>
    have hlabel := h label (List.mem_cons_self ..)
    have htail (j : ℕ) (hj : j ∈ tail) := h j (List.mem_cons_of_mem _ hj)
    simp only [List.length_cons, packWord, unpackWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlabel, List.cons.injEq, true_and]
    rw [show (label + 16 * packWord tail) / 16 = packWord tail by omega]
    exact ih htail

theorem packWord_injective_of_length {left right : List ℕ}
    (hl : ∀ j ∈ left, j < 16) (hr : ∀ j ∈ right, j < 16)
    (hlen : left.length = right.length) (hpack : packWord left = packWord right) :
    left = right := by
  simpa only [unpack_pack hl, unpack_pack hr] using
    (congrArg₂ unpackWord hlen hpack)

/-- Use packed keys throughout the finite enumeration to bound retained data. -/
def packedTable (width : ℕ) : ℕ → Array (List ℕ)
  | 0 => #[[]]
  | 1 => #[[], [0]]
  | n+2 =>
    let previous := packedTable width (n+1)
    let seen := (List.range (n+1)).foldl (fun (seen : Std.TreeSet ℕ) i =>
      let leftCount := i+1
      let rightCount := n+2-leftCount
      previous[leftCount]!.foldl (fun seen leftKey =>
        let left := unpackWord (leftCount*width) leftKey
        previous[rightCount]!.foldl (fun seen rightKey =>
          let right := unpackWord (rightCount*width) rightKey
          (joinPatterns leftCount rightCount left right).foldl
            (fun seen word => seen.insert (packWord word)) seen) seen) seen) {}
    previous.push seen.toList

theorem packedTable_size (width n : ℕ) : (packedTable width n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (packedTable width (n+2)).size = n+2+1
      rw [packedTable, Array.size_push, ih]

/-- Extending the table does not change an already computed block count. -/
theorem packedTable_prefix (width n j : ℕ) (hj : j ≤ n) :
    (packedTable width (n+1))[j]! = (packedTable width n)[j]! := by
  cases n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n =>
    have hl : j < (packedTable width (n+1)).size := by rw [packedTable_size]; omega
    change (packedTable width (n+2))[j]! = (packedTable width (n+1))[j]!
    simp only [getElem!_def]
    rw [packedTable.eq_3, Array.getElem?_push_lt hl]
    rw [getElem?_pos (packedTable width (n+1)) j hl]

def packedCount (blocks width : ℕ) : ℕ :=
  ((packedTable width blocks)[blocks]!).length

end A394819
