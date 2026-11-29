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

private def canonicalFrom (seen : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest =>
    let i := seen.idxOf a
    let next := if i = seen.length then seen ++ [a] else seen
    i :: canonicalFrom next rest

private def finalLabels (seen word : List ℕ) : List ℕ :=
  List.eraseDupsBy.loop (· == ·) word seen.reverse

private theorem finalLabels_cons (seen rest : List ℕ) (a : ℕ) :
    finalLabels seen (a :: rest) =
      finalLabels (if a ∈ seen then seen else seen ++ [a]) rest := by
  by_cases h : a ∈ seen <;>
    simp [finalLabels, List.eraseDupsBy.loop, List.any_beq, List.reverse_append, h]

private theorem seen_prefix_finalLabels (seen word : List ℕ) :
    seen <+: finalLabels seen word := by
  induction word generalizing seen with
  | nil => simp [finalLabels, List.eraseDupsBy.loop]
  | cons a rest ih =>
    rw [finalLabels_cons]
    by_cases h : a ∈ seen
    · simpa only [if_pos h] using ih seen
    · rw [if_neg h]
      exact (show seen <+: seen ++ [a] from ⟨[a], rfl⟩).trans (ih (seen ++ [a]))

private theorem canonicalFrom_eq (seen word : List ℕ) :
    canonicalFrom seen word = word.map (finalLabels seen word).idxOf := by
  induction word generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    rw [finalLabels_cons]
    simp only [canonicalFrom, List.map_cons, List.idxOf_eq_length_iff]
    by_cases h : a ∈ seen
    · simp only [h, not_true_eq_false, if_true, if_false, ih]
      obtain ⟨extra, he⟩ := seen_prefix_finalLabels seen rest
      rw [← he, List.idxOf_append_of_mem h]
    · simp only [h, not_false_eq_true, if_true, if_false, ih]
      obtain ⟨extra, he⟩ := seen_prefix_finalLabels (seen ++ [a]) rest
      rw [← he, List.idxOf_append_of_mem (show a ∈ seen ++ [a] by simp),
        List.idxOf_append_of_notMem h, List.idxOf_eq_length h]
      simp

def canonicalSequential (word : List ℕ) : List ℕ := canonicalFrom [] word

theorem canonicalSequential_eq (word : List ℕ) :
    canonicalSequential word = canonical word :=
  canonicalFrom_eq [] word

def joinPatternsSequential (leftCount rightCount : ℕ) (left right : List ℕ) : List (List ℕ) :=
  let shifted := right.map (· + leftCount)
  if leftCount ∣ rightCount ∨ rightCount ∣ leftCount then
    [left ++ shifted, canonicalSequential (faroSequential left shifted)]
  else [left ++ shifted]

theorem joinPatternsSequential_eq (i j : ℕ) (left right : List ℕ) :
    joinPatternsSequential i j left right = joinPatterns i j left right := by
  simp only [joinPatternsSequential, joinPatterns, faroSequential_eq, canonicalSequential_eq]

end A394819
