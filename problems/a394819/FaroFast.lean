import FaroWords

namespace A394819

open OMA.S_oeis_a394819

private def weaveSequential (ratio : ℕ) (shortFirst : Bool) :
    List ℕ → List ℕ → List ℕ
  | [], _ => []
  | card :: tail, long =>
    let chunk := long.take ratio
    let rest := weaveSequential ratio shortFirst tail (long.drop ratio)
    if shortFirst then card :: (chunk ++ rest) else chunk ++ card :: rest

private theorem weaveSequential_eq (ratio : ℕ) (shortFirst : Bool)
    (short long : List ℕ) (start : ℕ) :
    weaveSequential ratio shortFirst short (long.drop (start * ratio)) =
      (short.zipIdx start).flatMap (fun (card, i) =>
        let chunk := (long.drop (i * ratio)).take ratio
        if shortFirst then card :: chunk else chunk ++ [card]) := by
  induction short generalizing start with
  | nil => rfl
  | cons card tail ih =>
    simp only [weaveSequential, List.zipIdx_cons, List.flatMap_cons]
    rw [List.drop_drop, show start * ratio + ratio = (start + 1) * ratio by
      rw [Nat.add_mul, Nat.one_mul]]
    rw [ih (start+1)]
    cases shortFirst <;> simp [List.append_assoc]

def faroSequential (left right : List ℕ) : List ℕ :=
  if left.length ≤ right.length then
    weaveSequential (right.length / left.length) true left right
  else
    weaveSequential (left.length / right.length) false right left

theorem faroSequential_eq (left right : List ℕ) :
    faroSequential left right = faro left right := by
  simp only [faroSequential, faro]
  split
  · simpa [List.drop_zero] using
      weaveSequential_eq (right.length / left.length) true left right 0
  · simpa [List.drop_zero] using
      weaveSequential_eq (left.length / right.length) false right left 0

def joinPatternsSequential (leftCount rightCount : ℕ) (left right : List ℕ) : List (List ℕ) :=
  let shifted := right.map (· + leftCount)
  if leftCount ∣ rightCount ∨ rightCount ∣ leftCount then
    [left ++ shifted, canonical (faroSequential left shifted)]
  else [left ++ shifted]

theorem joinPatternsSequential_eq (i j : ℕ) (left right : List ℕ) :
    joinPatternsSequential i j left right = joinPatterns i j left right := by
  simp only [joinPatternsSequential, joinPatterns, faroSequential_eq]

end A394819
