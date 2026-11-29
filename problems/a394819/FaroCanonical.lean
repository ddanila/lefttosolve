import FaroProjection

namespace A394819

private theorem eraseDups_map (f : ℕ → ℕ) (hf : Function.Injective f) (word : List ℕ) :
    (word.map f).eraseDups = word.eraseDups.map f := by
  have hloop (rest seen : List ℕ) :
      List.eraseDupsBy.loop (· == ·) (rest.map f) (seen.map f) =
        (List.eraseDupsBy.loop (· == ·) rest seen).map f := by
    induction rest generalizing seen with
    | nil => simp [List.eraseDupsBy.loop]
    | cons head tail ih =>
      have he (x : ℕ) : (f head == f x) = (head == x) := by
        by_cases h : head = x
        · simp [h]
        · have hn : f head ≠ f x := fun e => h (hf e)
          simp [h, hn]
      have hany : (seen.map f).any (fun x => f head == x) = seen.any (fun x => head == x) := by
        rw [List.any_map]
        congr 1
        exact funext he
      simp only [List.map_cons, List.eraseDupsBy.loop, hany]
      cases h : seen.any (fun x => head == x)
      · exact ih (head :: seen)
      · exact ih seen
  exact hloop word []

private theorem idxOf_map (f : ℕ → ℕ) (hf : Function.Injective f) (word : List ℕ) (label : ℕ) :
    (word.map f).idxOf (f label) = word.idxOf label := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    by_cases h : head = label
    · simp [h]
    · have hn : f head ≠ f label := fun e => h (hf e)
      simp [h, hn, ih]

/-- Relabeling by an injection leaves the canonical word unchanged. -/
theorem canonical_map (f : ℕ → ℕ) (hf : Function.Injective f) (word : List ℕ) :
    canonical (word.map f) = canonical word := by
  simp only [canonical, eraseDups_map f hf, List.map_map]
  apply List.map_congr_left
  intro a _
  exact idxOf_map f hf word.eraseDups a

/-- First appearances record enough information to undo normalization. -/
theorem canonical_decode (word : List ℕ) :
    (canonical word).map (fun i => word.eraseDups[i]!) = word := by
  unfold canonical
  rw [List.map_map]
  trans word.map id
  · apply List.map_congr_left
    intro label hlabel
    have hm : label ∈ word.eraseDups := by simpa using hlabel
    change word.eraseDups[word.eraseDups.idxOf label]! = label
    rw [getElem!_pos word.eraseDups _ (List.idxOf_lt_length_of_mem hm)]
    exact List.getElem_idxOf _
  · exact List.map_id word

theorem canonical_label_lt {word : List ℕ} {i : ℕ} (hi : i ∈ canonical word) :
    i < word.eraseDups.length := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  exact List.idxOf_lt_length_of_mem (by simpa using ha)

end A394819
