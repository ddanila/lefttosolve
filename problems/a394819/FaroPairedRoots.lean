import FaroPairedTable
import FaroRootPrune

namespace A394819

/-- Both words are produced by the same root with paired children. -/
def PairedAtRoot (width width' : ℕ) (root : RootChoice) (pair : WordPair) : Prop :=
  ∃ left right : WordPair,
    PairedPatterns width width' root.left left ∧
    PairedPatterns width width' root.right right ∧
    pair.1 = canonicalRootOutput root.left root.shuffle left.1 right.1 ∧
    pair.2 = canonicalRootOutput root.left root.shuffle left.2 right.2

theorem PairedPatterns.has_pairedRoot {width width' n : ℕ} {pair : WordPair}
    (h : PairedPatterns width width' n pair) (hn : 1 < n) :
    ∃ root ∈ rootsFor n, PairedAtRoot width width' root pair := by
  cases h with
  | block => omega
  | @join i j left right pair hl hr hm =>
    have hi := hl.positive
    have hj := hr.positive
    by_cases hd : i ∣ j ∨ j ∣ i
    · simp only [joinPatternPairs, joinPatterns, if_pos hd, List.zip_cons_cons, List.zip_nil_left,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨⟨i,j,false⟩, (mem_rootsFor _ _).mpr ⟨⟨hi,hj,by simp⟩, rfl⟩,
          left, right, hl, hr, rfl, rfl⟩
      · exact ⟨⟨i,j,true⟩, (mem_rootsFor _ _).mpr ⟨⟨hi,hj,fun _ => hd⟩, rfl⟩,
          left, right, hl, hr,
          by simp [canonicalRootOutput, canonicalSequential_eq, faroSequential_eq],
          by simp [canonicalRootOutput, canonicalSequential_eq, faroSequential_eq]⟩
    · simp only [joinPatternPairs, joinPatterns, if_neg hd, List.zip_cons_cons, List.zip_nil_left,
        List.mem_singleton] at hm
      subst pair
      exact ⟨⟨i,j,false⟩, (mem_rootsFor _ _).mpr ⟨⟨hi,hj,by simp⟩, rfl⟩,
        left, right, hl, hr, rfl, rfl⟩

theorem PairedAtRoot.right_mem {width width' : ℕ} (hw : 0 < width) (hw' : 0 < width')
    {root : RootChoice} (hroot : root.legal) {pair : WordPair}
    (h : PairedAtRoot width width' root pair) : pair.2 ∈ root.words width' := by
  obtain ⟨left, right, hl, hr, _, he⟩ := h
  exact (mem_rootWords hw' hroot.1 hroot.2.1 root.shuffle pair.2).mpr
    ⟨left.2, (hl.full hw hw').2, right.2, (hr.full hw hw').2, he⟩

/-- Every word at the second width has at most one corresponding word at the first. -/
def PairedRightUnique (width width' n : ℕ) : Prop :=
  ∀ a b c, PairedPatterns width width' n (a,c) → PairedPatterns width width' n (b,c) → a = b

theorem pairedAtRoot_right_unique {width width' : ℕ} (hw : 0 < width) (hw' : 0 < width')
    {root : RootChoice} (hroot : root.legal)
    (hleft : PairedRightUnique width width' root.left)
    (hright : PairedRightUnique width width' root.right)
    {a b c : List ℕ} (ha : PairedAtRoot width width' root (a,c))
    (hb : PairedAtRoot width width' root (b,c)) : a = b := by
  obtain ⟨al, ar, hal, har, hoa, hca⟩ := ha
  obtain ⟨bl, br, hbl, hbr, hob, hcb⟩ := hb
  have recA := canonicalRoot_children hw' hroot.1 hroot.2.1 root.shuffle hroot.2.2
    (hal.full hw hw').2 (har.full hw hw').2
  have recB := canonicalRoot_children hw' hroot.1 hroot.2.1 root.shuffle hroot.2.2
    (hbl.full hw hw').2 (hbr.full hw hw').2
  dsimp only at recA recB hca hcb hoa hob
  rw [← hca] at recA
  rw [← hcb] at recB
  have el := recA.1.symm.trans recB.1
  have er := recA.2.symm.trans recB.2
  have hl : al.1 = bl.1 :=
    hleft _ _ al.2 (by simpa only [Prod.eta] using hal)
      (by simpa only [el, Prod.eta] using hbl)
  have hr : ar.1 = br.1 :=
    hright _ _ ar.2 (by simpa only [Prod.eta] using har)
      (by simpa only [er, Prod.eta] using hbr)
  rw [hoa, hob, hl, hr]

/-- Only pairs of distinct compatible roots have to be checked for right uniqueness. -/
theorem pairedRightUnique_of_distinct_roots {width width' bound : ℕ}
    (hw : 0 < width) (hw' : 0 < width')
    (hcross : ∀ n ≤ bound, ∀ root ∈ rootsFor n, ∀ other ∈ rootsFor n,
      root ≠ other → rootPairCompatible width' root other = true →
        ∀ a b c, PairedAtRoot width width' root (a,c) →
          PairedAtRoot width width' other (b,c) → a = b) :
    ∀ n ≤ bound, PairedRightUnique width width' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn a b c ha hb
    by_cases hsmall : n ≤ 1
    · have hapos := ha.positive
      have h : n = 1 := by omega
      subst n
      have first (x : List ℕ) (hx : x ∈ canonicalFullWords 1 width) :
          x = List.replicate width 0 := by
        rcases canonicalFullWords_decompose hw hx with ⟨_,he⟩ | ⟨i,j,hi,hj,he,_⟩
        · exact he
        · omega
      exact (first a (ha.full hw hw').1).trans (first b (hb.full hw hw').1).symm
    · have hlarge : 1 < n := by omega
      obtain ⟨root, hr, hpa⟩ := ha.has_pairedRoot hlarge
      obtain ⟨other, ho, hpb⟩ := hb.has_pairedRoot hlarge
      have ⟨hroot, hsum⟩ := (mem_rootsFor n root).mp hr
      have hother := ((mem_rootsFor n other).mp ho).1
      by_cases he : root = other
      · subst other
        exact pairedAtRoot_right_unique hw hw' hroot
          (ih root.left (by have := hroot.2.1; omega) (by omega))
          (ih root.right (by have := hroot.1; omega) (by omega)) hpa hpb
      · have hcompat := rootPairCompatible_of_mem hw' hlarge hr ho
          (hpa.right_mem hw hw' hroot) (hpb.right_mem hw hw' hother)
        exact hcross n hn root hr other ho he hcompat a b c hpa hpb

theorem eightBlock_widthSeven_compatiblePairs :
    ((prunedRootTestCounts 7 (rootsFor 8)).map Prod.snd).sum = 36 := by
  decide +kernel

end A394819
