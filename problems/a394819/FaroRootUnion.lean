import FaroRootCount

namespace A394819

structure RootChoice where
  left : ℕ
  right : ℕ
  shuffle : Bool

def RootChoice.legal (root : RootChoice) : Prop :=
  0 < root.left ∧ 0 < root.right ∧
    (root.shuffle = true → root.left ∣ root.right ∨ root.right ∣ root.left)

def RootChoice.words (root : RootChoice) (width : ℕ) : List (List ℕ) :=
  rootWords width root.left root.right root.shuffle

def RootChoice.accepts (root : RootChoice) (width : ℕ) (word : List ℕ) : Bool :=
  rootAccepted width root.left root.right root.shuffle word

theorem RootChoice.accepts_iff {width : ℕ} (hw : 0 < width) {root : RootChoice}
    (h : root.legal) (word : List ℕ) :
    root.accepts width word = true ↔ word ∈ root.words width := by
  rw [RootChoice.accepts, rootAccepted_spec hw h.1 h.2.1, RootChoice.words,
    mem_rootWords hw h.1 h.2.1]
  exact and_iff_right h.2.2

def rootsFor (blocks : ℕ) : List RootChoice :=
  (List.range (blocks-1)).flatMap fun index =>
    let i := index+1
    let j := blocks-i
    if i ∣ j ∨ j ∣ i then [⟨i,j,false⟩, ⟨i,j,true⟩] else [⟨i,j,false⟩]

theorem mem_rootsFor (blocks : ℕ) (root : RootChoice) :
    root ∈ rootsFor blocks ↔ root.legal ∧ root.left + root.right = blocks := by
  obtain ⟨i, j, shuffle⟩ := root
  simp only [rootsFor, List.mem_flatMap, List.mem_range, RootChoice.legal]
  change (∃ index < blocks-1, (⟨i,j,shuffle⟩ : RootChoice) ∈
    (if index+1 ∣ blocks-(index+1) ∨ blocks-(index+1) ∣ index+1 then
      [⟨index+1,blocks-(index+1),false⟩, ⟨index+1,blocks-(index+1),true⟩]
    else [⟨index+1,blocks-(index+1),false⟩])) ↔
    (0 < i ∧ 0 < j ∧ (shuffle = true → i ∣ j ∨ j ∣ i)) ∧ i+j = blocks
  constructor
  · rintro ⟨index, hi, hm⟩
    by_cases hd : index+1 ∣ blocks-(index+1) ∨ blocks-(index+1) ∣ index+1
    · simp only [if_pos hd, List.mem_cons, List.not_mem_nil, or_false, RootChoice.mk.injEq] at hm
      rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
        exact ⟨⟨by omega, by omega, fun _ => hd⟩, by omega⟩
    · simp only [if_neg hd, List.mem_singleton, RootChoice.mk.injEq] at hm
      obtain ⟨rfl,rfl,rfl⟩ := hm
      exact ⟨⟨by omega, by omega, by simp⟩, by omega⟩
  · rintro ⟨⟨hi,hj,hd⟩, hsum⟩
    refine ⟨i-1, by omega, ?_⟩
    rw [show i-1+1 = i by omega, show blocks-i = j by omega]
    cases shuffle
    · split <;> simp
    · simp [hd rfl]

theorem canonicalFullWords_iff_root {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks)
    (word : List ℕ) :
    word ∈ canonicalFullWords blocks width ↔
      ∃ root ∈ rootsFor blocks, word ∈ root.words width := by
  constructor
  · intro h
    rcases canonicalFullWords_decompose hw h with ⟨he, _⟩ |
      ⟨i, j, hi, hj, he, left, hl, right, hr, hm⟩
    · omega
    have make (shuffle : Bool) (hd : shuffle = true → i ∣ j ∨ j ∣ i)
        (hout : word = canonicalRootOutput i shuffle left right) :
        ∃ root ∈ rootsFor blocks, word ∈ root.words width := by
      exact ⟨⟨i,j,shuffle⟩, (mem_rootsFor blocks _).mpr ⟨⟨hi,hj,hd⟩,by omega⟩,
        (mem_rootWords hw hi hj shuffle word).mpr ⟨left,hl,right,hr,hout⟩⟩
    by_cases hd : i ∣ j ∨ j ∣ i
    · simp only [joinPatterns, if_pos hd, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · exact make false (by simp) hm
      · exact make true (fun _ => hd)
          (by simpa [canonicalRootOutput, canonicalSequential_eq, faroSequential_eq] using hm)
    · exact make false (by simp) (by simpa [joinPatterns, canonicalRootOutput, hd] using hm)
  · rintro ⟨root, hm, hout⟩
    obtain ⟨⟨hi,hj,hd⟩,hsum⟩ := (mem_rootsFor blocks root).mp hm
    obtain ⟨left, hl, right, hr, rfl⟩ := (mem_rootWords hw hi hj root.shuffle word).mp hout
    rw [← hsum]
    apply joinPatterns_canonicalFullWords hw hl hr
    cases hs : root.shuffle
    · by_cases h : root.left ∣ root.right ∨ root.right ∣ root.left <;>
        simp [joinPatterns, canonicalRootOutput, h]
    · simp [joinPatterns, canonicalRootOutput, hd hs, canonicalSequential_eq, faroSequential_eq]

/-- Assign a word to the last root in the list that produces it. -/
def assignedRootWords (width : ℕ) : List RootChoice → List (List ℕ)
  | [] => []
  | root :: rest =>
    (root.words width).filter (fun word => !(rest.any fun later => later.accepts width word)) ++
      assignedRootWords width rest

private theorem assignedRootWords_spec {width : ℕ} (hw : 0 < width)
    (roots : List RootChoice) (hlegal : ∀ root ∈ roots, root.legal) :
    (assignedRootWords width roots).Nodup ∧
      ∀ word, word ∈ assignedRootWords width roots ↔ ∃ root ∈ roots, word ∈ root.words width := by
  induction roots with
  | nil => simp [assignedRootWords]
  | cons root rest ih =>
    have hroot := hlegal root (List.mem_cons_self ..)
    have hrest (later : RootChoice) (hm : later ∈ rest) : later.legal :=
      hlegal later (List.mem_cons_of_mem _ hm)
    obtain ⟨hnodup, hmem⟩ := ih hrest
    have hany (word : List ℕ) :
        (rest.any fun later => later.accepts width word) = true ↔
          ∃ later ∈ rest, word ∈ later.words width := by
      rw [List.any_eq_true]
      exact exists_congr fun later => and_congr_right fun hm =>
        RootChoice.accepts_iff hw (hrest later hm) word
    constructor
    · rw [assignedRootWords, List.nodup_append]
      refine ⟨(rootWords_nodup hw hroot.1 hroot.2.1 root.shuffle hroot.2.2).filter _, hnodup, ?_⟩
      intro word hx other hy he
      subst other
      have hf := (List.mem_filter.mp hx).2
      rw [(hany word).mpr ((hmem word).mp hy)] at hf
      cases hf
    · intro word
      simp only [assignedRootWords, List.mem_append, List.mem_filter, hmem, List.mem_cons]
      by_cases hl : ∃ later ∈ rest, word ∈ later.words width
      · constructor
        · intro _
          obtain ⟨later, hm, hw⟩ := hl
          exact ⟨later, Or.inr hm, hw⟩
        · intro _
          exact Or.inr hl
      · have hf : (rest.any fun later => later.accepts width word) = false :=
          Bool.eq_false_iff.mpr fun h => hl ((hany word).mp h)
        simp only [Bool.not_eq_true', hf, hl, and_true, or_false]
        constructor
        · intro hm
          exact ⟨root, Or.inl rfl, hm⟩
        · rintro ⟨later, he | hm, hword⟩
          · simpa [he] using hword
          · exact False.elim (hl ⟨later, hm, hword⟩)

theorem patternCount_eq_assignedRootWords {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks) :
    patternCount blocks width = (assignedRootWords width (rootsFor blocks)).length := by
  obtain ⟨hnd, hmem⟩ := assignedRootWords_spec hw (rootsFor blocks)
    (fun root hm => ((mem_rootsFor blocks root).mp hm).1)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (patternTable_last_nodup width blocks) hnd).mpr
  intro word
  rw [mem_patternTable hw blocks (by omega), hmem, canonicalFullWords_iff_root hw hn]
/-- Count each root's contribution separately, with no list of all the words. -/
def assignedRootCounts (width : ℕ) : List RootChoice → List ℕ
  | [] => []
  | root :: rest =>
    (root.words width).countP (fun word => !(rest.any fun later => later.accepts width word)) ::
      assignedRootCounts width rest

theorem assignedRootWords_length (width : ℕ) (roots : List RootChoice) :
    (assignedRootWords width roots).length = (assignedRootCounts width roots).sum := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    simp only [assignedRootWords, List.length_append, assignedRootCounts, List.sum_cons,
      List.countP_eq_length_filter, ih]

theorem patternCount_eq_sum_rootCounts {width blocks : ℕ} (hw : 0 < width)
    (hn : 1 < blocks) :
    patternCount blocks width = (assignedRootCounts width (rootsFor blocks)).sum :=
  (patternCount_eq_assignedRootWords hw hn).trans (assignedRootWords_length _ _)

end A394819
