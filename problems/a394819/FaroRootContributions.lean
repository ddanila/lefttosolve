import FaroRootPrune
import FaroRootCheckpoint

namespace A394819

/-- Count the candidates in one rectangle of child rows that survive all later roots. -/
def rootContributionOn (width : ℕ) (row : ℕ → List (List ℕ)) (root : RootChoice)
    (later : List RootChoice) (lefts rights : List (List ℕ)) : ℕ :=
  (lefts.map fun left => rights.countP fun right =>
    !(later.any fun other =>
      rootAcceptedFrom width root.left other.left other.right root.shuffle other.shuffle
        (row other.left) (row other.right) left right)).sum

theorem rootContributionOn_eq_countP {width : ℕ} (hw : 0 < width)
    (row : ℕ → List (List ℕ)) (root : RootChoice) (later : List RootChoice)
    (hlegal : ∀ other ∈ later, other.legal)
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    rootContributionOn width row root later (row root.left) (row root.right) =
      (root.words width).countP (fun word => !(later.any fun other => other.accepts width word)) := by
  simp only [rootContributionOn, RootChoice.words, rootWords, List.countP_map, List.product,
    List.countP_flatMap, Function.comp_def]
  rw [((hrow root.left).map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro left _
  rw [(hrow root.right).countP_eq]
  apply List.countP_congr
  intro right _
  have he (other : RootChoice) (hm : other ∈ later) :
      rootAcceptedFrom width root.left other.left other.right root.shuffle other.shuffle
          (row other.left) (row other.right) left right =
        other.accepts width (canonicalRootOutput root.left root.shuffle left right) := by
    have hp := hlegal other hm
    have hl (word : List ℕ) := (hrow other.left).mem_iff.trans
      (mem_patternTable hw other.left hp.1 word)
    have hr (word : List ℕ) := (hrow other.right).mem_iff.trans
      (mem_patternTable hw other.right hp.2.1 word)
    rw [rootAcceptedFrom_eq hw hp.1 hp.2.1 root.shuffle other.shuffle hl hr]
    exact rootAcceptedOn_congr width other.left other.right other.shuffle
      (hrow other.left) (hrow other.right) _
  have hany : (later.any fun other =>
      rootAcceptedFrom width root.left other.left other.right root.shuffle other.shuffle
        (row other.left) (row other.right) left right) =
      (later.any fun other =>
        other.accepts width (canonicalRootOutput root.left root.shuffle left right)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact exists_congr fun other => and_congr_right fun hm => by rw [he other hm]
  simp only [hany]

/-- Each child rectangle can be partitioned into any list of smaller rectangles. -/
theorem rootContributionOn_flatten (width : ℕ) (row : ℕ → List (List ℕ))
    (root : RootChoice) (later : List RootChoice) (lefts rights : List (List (List ℕ))) :
    rootContributionOn width row root later lefts.flatten rights.flatten =
      (lefts.map fun lb =>
        (rights.map fun rb => rootContributionOn width row root later lb rb).sum).sum := by
  have happend (lb rb rc : List (List ℕ)) :
      rootContributionOn width row root later lb (rb ++ rc) =
        rootContributionOn width row root later lb rb +
          rootContributionOn width row root later lb rc := by
    induction lb with
    | nil => rfl
    | cons left tail ih =>
      simp only [rootContributionOn, List.map_cons, List.sum_cons, List.countP_append] at ih ⊢
      rw [ih]
      ac_rfl
  have hright (lb : List (List ℕ)) :
      rootContributionOn width row root later lb rights.flatten =
        (rights.map fun rb => rootContributionOn width row root later lb rb).sum := by
    induction rights with
    | nil => simp [rootContributionOn]
    | cons rb rest ih =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, happend, ih]
  calc
    _ = (lefts.map fun lb => rootContributionOn width row root later lb rights.flatten).sum := by
      simp only [rootContributionOn, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    _ = _ := by simp only [hright]

/-- Compute each pruned contribution using previously certified child rows. -/
def rootCountsOn (width : ℕ) (row : ℕ → List (List ℕ)) : List RootChoice → List ℕ
  | [] => []
  | root :: rest =>
    rootContributionOn width row root (rest.filter (rootPairCompatible width root))
      (row root.left) (row root.right) :: rootCountsOn width row rest

theorem rootContributionOn_no_later (width : ℕ) (row : ℕ → List (List ℕ))
    (root : RootChoice) (lefts rights : List (List ℕ)) :
    rootContributionOn width row root [] lefts rights = lefts.length * rights.length := by
  simp only [rootContributionOn, List.any_nil, Bool.not_false, List.countP_true]
  change (lefts.map (Function.const _ rights.length)).sum = _
  rw [List.map_const, List.sum_replicate]
  rfl

theorem rootCountsOn_drop (width : ℕ) (row : ℕ → List (List ℕ))
    (roots : List RootChoice) (n : ℕ) :
    (rootCountsOn width row roots).drop n = rootCountsOn width row (roots.drop n) := by
  induction n generalizing roots with
  | zero => rfl
  | succ n ih =>
    cases roots with
    | nil => simp [rootCountsOn]
    | cons root rest => exact ih rest

/-- The last two nine-block roots have no compatible later root. -/
theorem nineBlock_terminalRootCounts {width : ℕ} (hw : width = 6 ∨ width = 7)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    (rootCountsOn width row (rootsFor 9)).drop 10 =
      [patternCount 8 width, patternCount 8 width] := by
  have hroots : (rootsFor 9).drop 10 = [⟨8,1,false⟩, ⟨8,1,true⟩] := rfl
  have hno : rootPairCompatible width ⟨8,1,false⟩ ⟨8,1,true⟩ = false := by
    rcases hw with rfl | rfl <;> decide +kernel
  have hright : (row 1).length = 1 := (hrow 1).length_eq
  have hleft : (row 8).length = patternCount 8 width := (hrow 8).length_eq
  rw [rootCountsOn_drop, hroots]
  simp [rootCountsOn, hno, rootContributionOn_no_later, hright, hleft]

theorem nineBlock_count_eq_firstTen_add_terminal {width : ℕ} (hw : width = 6 ∨ width = 7)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    (rootCountsOn width row (rootsFor 9)).sum =
      ((rootCountsOn width row (rootsFor 9)).take 10).sum + 2 * patternCount 8 width := by
  have hsplit := congrArg List.sum (List.take_append_drop 10 (rootCountsOn width row (rootsFor 9)))
  simp only [List.sum_append, nineBlock_terminalRootCounts hw row hrow, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hsplit
  rw [← hsplit, two_mul]

theorem rootCountsOn_eq {width : ℕ} (hw : 0 < width) (row : ℕ → List (List ℕ))
    (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!)
    (roots : List RootChoice) (hlegal : ∀ root ∈ roots, root.legal) :
    rootCountsOn width row roots = assignedRootCountsPruned width roots := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    have hrest (other : RootChoice) (hm : other ∈ rest) := hlegal other (List.mem_cons_of_mem _ hm)
    simp only [rootCountsOn, assignedRootCountsPruned, ih hrest]
    congr 1
    exact rootContributionOn_eq_countP hw row root _ (fun other hm =>
      hrest other (List.mem_filter.mp hm).1) hrow

theorem patternCount_eq_rootCountsOn {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks)
    (row : ℕ → List (List ℕ)) (hrow : ∀ n, (row n).Perm (patternTable width n)[n]!) :
    patternCount blocks width = (rootCountsOn width row (rootsFor blocks)).sum := by
  rw [rootCountsOn_eq hw row hrow _ (fun root hm => ((mem_rootsFor blocks root).mp hm).1)]
  exact patternCount_eq_sum_prunedRootCounts hw hn

/-- Use decoded keys for certified rows and the original table outside the checkpoint. -/
def contributionRows (width bound : ℕ) (keys : Array (List ℕ)) (n : ℕ) : List (List ℕ) :=
  if 0 < n ∧ n ≤ bound then (keys[n]!).map (unpackWord (n*width))
  else (patternTable width n)[n]!

theorem contributionRows_perm {width bound : ℕ} (hw : 0 < width) (hb : bound ≤ 16)
    (keys : Array (List ℕ))
    (hnd : ∀ n, 0 < n → n ≤ bound → (keys[n]!).Nodup)
    (hkeys : ∀ n key : ℕ, key ∈ (packedJoinTable width bound)[n]! ↔ key ∈ keys[n]!) (n : ℕ) :
    (contributionRows width bound keys n).Perm (patternTable width n)[n]! := by
  unfold contributionRows
  split
  · rename_i h
    refine checkpoint_decode_perm hw h.1 (h.2.trans hb) _ (hnd n h.1 h.2) ?_
    intro key
    rw [← packedJoinTable_entry width bound n h.2]
    exact (hkeys n key).symm
  · exact List.Perm.refl _

theorem refute_pending_statement_rootCounts
    (six seven : ℕ → List (List ℕ))
    (hsix : ∀ n, (six n).Perm (patternTable 6 n)[n]!)
    (hseven : ∀ n, (seven n).Perm (patternTable 7 n)[n]!)
    (he : (rootCountsOn 6 six (rootsFor 9)).sum = (rootCountsOn 7 seven (rootsFor 9)).sum) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  apply refute_pending_statement
  rw [packedJoinCount_eq_patternCount (by decide) (by decide) (by decide),
    packedJoinCount_eq_patternCount (by decide) (by decide) (by decide)]
  exact (patternCount_eq_rootCountsOn (by decide) (by decide) six hsix).trans
    (he.trans (patternCount_eq_rootCountsOn (by decide) (by decide) seven hseven).symm)

/-- Once the eight-block difference is certified, only the first ten roots need comparison. -/
theorem refute_pending_statement_rootPrefix
    (six seven : ℕ → List (List ℕ))
    (hsix : ∀ n, (six n).Perm (patternTable 6 n)[n]!)
    (hseven : ∀ n, (seven n).Perm (patternTable 7 n)[n]!)
    (height : patternCount 8 7 = patternCount 8 6 + 86)
    (hprefix : ((rootCountsOn 6 six (rootsFor 9)).take 10).sum =
      ((rootCountsOn 7 seven (rootsFor 9)).take 10).sum + 172) :
    ¬ (type_of% @OMA.S_oeis_a394819.main) := by
  apply refute_pending_statement_rootCounts six seven hsix hseven
  rw [nineBlock_count_eq_firstTen_add_terminal (Or.inl rfl) six hsix,
    nineBlock_count_eq_firstTen_add_terminal (Or.inr rfl) seven hseven]
  omega

end A394819
