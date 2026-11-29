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

private theorem weave_append_last (ratio pieces short : ℕ) (inner last : List ℕ)
    (hlen : inner.length = pieces * ratio) :
    weaveSequential ratio true (List.replicate (pieces + 1) short) (inner ++ last) =
      short :: (weaveSequential ratio false (List.replicate pieces short) inner ++ last.take ratio) := by
  induction pieces generalizing inner with
  | zero =>
    have hi : inner = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst inner
    simp [List.replicate_succ, weaveSequential]
  | succ pieces ih =>
    have hle : ratio ≤ inner.length := by
      rw [hlen, Nat.succ_mul]
      omega
    have hrest : (inner.drop ratio).length = pieces * ratio := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    conv_lhs =>
      rw [List.replicate_succ, weaveSequential]
    conv_rhs =>
      rw [List.replicate_succ, weaveSequential]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle, ih _ hrest]
    simp [List.append_assoc]

/-- If each long-input chunk is a whole block wide, moving the first
constant block inside the shuffle moves the last one outside it. -/
theorem faro_rotate_constant_blocks (pieces first short last : ℕ) (hp : 0 < pieces)
    (inner : List ℕ) (hlen : inner.length = pieces * (pieces+1)) :
    List.replicate (pieces+1) first ++
        faro (List.replicate (pieces+1) short) (inner ++ List.replicate (pieces+1) last) =
      faro (List.replicate (pieces+1) first ++ inner) (List.replicate (pieces+1) short) ++
        List.replicate (pieces+1) last := by
  let width := pieces+1
  have hw : 0 < width := by omega
  have hs : inner.length + width = width * width := by
    rw [hlen]
    exact (Nat.succ_mul pieces width).symm
  have hle : width ≤ width * width :=
    Nat.le_mul_of_pos_left _ hw
  have hlt : width < width * width := by
    rw [show width * width = pieces * width + width from Nat.succ_mul pieces width]
    have := Nat.mul_pos hp hw
    omega
  have hd : width * width / width = width := Nat.mul_div_cancel _ hw
  change List.replicate width first ++
      faro (List.replicate width short) (inner ++ List.replicate width last) =
    faro (List.replicate width first ++ inner) (List.replicate width short) ++
      List.replicate width last
  rw [← faroSequential_eq, ← faroSequential_eq]
  simp only [faroSequential, List.length_append, List.length_replicate, hs,
    show width + inner.length = width * width by omega, if_pos hle,
    if_neg (Nat.not_le_of_lt hlt), hd]
  rw [show width = pieces + 1 from rfl]
  rw [weave_append_last _ _ _ inner _ hlen]
  conv_rhs =>
    rw [List.replicate_succ, weaveSequential]
  have hfirst : (List.replicate (pieces + 1) first).length = pieces + 1 := by simp
  simp only [hfirst ▸ @List.take_append_length _ (List.replicate (pieces+1) first) inner,
    hfirst ▸ @List.drop_append_length _ (List.replicate (pieces+1) first) inner,
    Bool.false_eq_true, if_false, List.take_replicate, min_self, List.append_assoc, List.cons_append]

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
