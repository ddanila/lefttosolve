import FaroProjection

namespace A394819

private theorem eraseDups_map_on (f : ℕ → ℕ) (word : List ℕ)
    (hf : Set.InjOn f {a | a ∈ word}) :
    (word.map f).eraseDups = word.eraseDups.map f := by
  have hloop (rest seen : List ℕ) (hr : rest ⊆ word) (hs : seen ⊆ word) :
      List.eraseDupsBy.loop (· == ·) (rest.map f) (seen.map f) =
        (List.eraseDupsBy.loop (· == ·) rest seen).map f := by
    induction rest generalizing seen with
    | nil => simp [List.eraseDupsBy.loop]
    | cons head tail ih =>
      have hh := hr (List.mem_cons_self ..)
      have ht : tail ⊆ word := fun _ h => hr (List.mem_cons_of_mem _ h)
      have hany : (seen.map f).any (fun x => f head == x) = seen.any (fun x => head == x) := by
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_apply, beq_iff_eq]
        exact exists_congr fun x => and_congr_right fun hx => ⟨hf hh (hs hx), congrArg f⟩
      simp only [List.map_cons, List.eraseDupsBy.loop, hany]
      cases h : seen.any (fun x => head == x)
      · apply ih (head :: seen) ht
        intro x hx
        rcases List.mem_cons.mp hx with he | hm
        · exact he.symm ▸ hh
        · exact hs hm
      · exact ih seen ht hs
  exact hloop word [] (fun _ h => h) (by simp)

private theorem idxOf_map_on (f : ℕ → ℕ) (word : List ℕ) (label : ℕ)
    (hf : ∀ a ∈ word, f a = f label → a = label) :
    (word.map f).idxOf (f label) = word.idxOf label := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    have ht := ih (fun a h => hf a (List.mem_cons_of_mem _ h))
    by_cases h : head = label
    · simp [h]
    · have hn : f head ≠ f label := fun e => h (hf head (List.mem_cons_self ..) e)
      simp [h, hn, ht]

/-- Canonicalization is unchanged by a relabeling that is injective on
the labels occurring in the word. -/
theorem canonical_map_on (f : ℕ → ℕ) (word : List ℕ)
    (hf : Set.InjOn f {a | a ∈ word}) :
    canonical (word.map f) = canonical word := by
  simp only [canonical, eraseDups_map_on f word hf, List.map_map]
  apply List.map_congr_left
  intro a ha
  exact idxOf_map_on f word.eraseDups a
    (fun x hx => hf (List.mem_eraseDups.mp hx) ha)

theorem canonical_map (f : ℕ → ℕ) (hf : Function.Injective f) (word : List ℕ) :
    canonical (word.map f) = canonical word :=
  canonical_map_on f word hf.injOn

/-- Injectively relabeling a prefix preserves the index of the next
label, including when it has yet to appear. -/
theorem eraseDups_idxOf_map (f : ℕ → ℕ) (hf : Function.Injective f)
    (word : List ℕ) (label : ℕ) :
    (word.map f).eraseDups.idxOf (f label) = word.eraseDups.idxOf label := by
  rw [eraseDups_map_on f word hf.injOn]
  exact idxOf_map_on f word.eraseDups label (fun _ _ eq => hf eq)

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

theorem normalization_injective (word : List ℕ) :
    Set.InjOn word.eraseDups.idxOf {a | a ∈ word} := by
  intro a ha b hb h
  have ha' : a ∈ word.eraseDups := List.mem_eraseDups.mpr ha
  have hb' : b ∈ word.eraseDups := List.mem_eraseDups.mpr hb
  have he := congrArg (fun i => word.eraseDups[i]?) h
  rw [List.getElem?_idxOf ha', List.getElem?_idxOf hb'] at he
  exact Option.some.inj he

theorem canonical_eraseDups_length (word : List ℕ) :
    (canonical word).eraseDups.length = word.eraseDups.length := by
  unfold canonical
  rw [eraseDups_map_on _ _ (normalization_injective word), List.length_map]

theorem canonical_idempotent (word : List ℕ) : canonical (canonical word) = canonical word :=
  canonical_map_on word.eraseDups.idxOf word (normalization_injective word)

theorem canonical_count (word : List ℕ) {a : ℕ} (ha : a ∈ word) :
    (canonical word).count (word.eraseDups.idxOf a) = word.count a := by
  simp only [canonical, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro b hb
  simp only [Function.comp_apply, beq_iff_eq]
  exact ⟨normalization_injective word hb ha, congrArg word.eraseDups.idxOf⟩

end A394819
