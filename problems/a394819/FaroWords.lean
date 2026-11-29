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

/-- Consecutively equal sorted words represent one canonical output. -/
def uniqueSorted : List (List ℕ) → List (List ℕ)
  | [] => []
  | [x] => [x]
  | x :: y :: tail =>
    if x = y then uniqueSorted (y :: tail)
    else x :: uniqueSorted (y :: tail)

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
    previous.push (uniqueSorted (next.mergeSort (· ≤ ·)))

def patternCount (blocks width : ℕ) : ℕ :=
  ((patternTable width blocks)[blocks]!).length

end A394819
