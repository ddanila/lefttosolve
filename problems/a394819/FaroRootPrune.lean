import FaroRootUnion

namespace A394819
open OMA.S_oeis_a394819

def RootChoice.mask (root : RootChoice) (width : ℕ) : List ℕ :=
  rootMask root.left root.right width root.shuffle

theorem RootChoice.has_mask {width : ℕ} (hw : 0 < width) {root : RootChoice}
    (hroot : root.legal) {word : List ℕ} (hword : word ∈ root.words width) :
    ∃ tag : ℕ → ℕ, word.map tag = root.mask width := by
  obtain ⟨left, hl, right, hr, rfl⟩ :=
    (mem_rootWords hw hroot.1 hroot.2.1 root.shuffle word).mp hword
  exact canonicalRootOutput_has_mask hw root.shuffle hroot.2.2 hl hr

/-- The common zero positions must be occupied by whole labels. -/
def rootMasksCompatible (width : ℕ) (root other : RootChoice) : Bool :=
  let common := List.zipWith (fun a b => a == 0 && b == 0)
    (root.mask width) (other.mask width)
  common.count true % width == 0

theorem rootMasksCompatible_of_mem {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks)
    {root other : RootChoice} (hr : root ∈ rootsFor blocks) (ho : other ∈ rootsFor blocks)
    {word : List ℕ} (hleft : word ∈ root.words width) (hright : word ∈ other.words width) :
    rootMasksCompatible width root other = true := by
  have hword := (canonicalFullWords_iff_root hw hn word).mpr ⟨root, hr, hleft⟩
  have hroot := root.has_mask hw ((mem_rootsFor blocks root).mp hr).1 hleft
  have hother := other.has_mask hw ((mem_rootsFor blocks other).mp ho).1 hright
  exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd
    (rootMask_intersection_dvd hw hword.1 hroot hother 0 0))

private theorem concatRoot_slices {width blocks : ℕ} (hw : 0 < width)
    {root : RootChoice} (hr : root ∈ rootsFor blocks) (hc : root.shuffle = false)
    {word : List ℕ} (hm : word ∈ root.words width) :
    (word.take (root.left*width)).Disjoint (word.drop (root.left*width)) ∧
      canonical (word.take (root.left*width)) ∈ canonicalFullWords root.left width ∧
      canonical (word.drop (root.left*width)) ∈ canonicalFullWords (blocks-root.left) width := by
  obtain ⟨⟨hi, hj, hd⟩, hsum⟩ := (mem_rootsFor blocks root).mp hr
  obtain ⟨left, hl, right, hr, he⟩ := (mem_rootWords hw hi hj root.shuffle word).mp hm
  obtain ⟨hlen, _, hdisj, _⟩ := canonicalRootOutput_data hw root.shuffle hd hl hr
  have hcanon : canonical (right.map (· + root.left)) = right :=
    (canonical_map (· + root.left) (fun _ _ h => Nat.add_right_cancel h) right).trans hr.2
  simp only [he, canonicalRootOutput, hc, Bool.false_eq_true, if_false]
  rw [← hlen, List.take_left, List.drop_left,
    hl.2, hcanon, ← hsum, Nat.add_sub_cancel_left]
  exact ⟨hdisj, hl, hr⟩

theorem singletonRoot_disjoint_concat {width blocks : ℕ} (hw : width = 6 ∨ width = 7)
    (hn : 1 < blocks) (hb : blocks ≤ 9) {root other : RootChoice}
    (hr : root ∈ rootsFor blocks) (ho : other ∈ rootsFor blocks)
    (hs : root.shuffle = true) (hone : root.left = 1 ∨ root.right = 1)
    (hc : other.shuffle = false) :
    (root.words width).Disjoint (other.words width) := by
  intro word hword hother
  have hwp : 0 < width := by omega
  have hfull := (canonicalFullWords_iff_root hwp hn word).mpr ⟨root, hr, hword⟩
  obtain ⟨⟨hi,hj,_⟩, hsum⟩ := (mem_rootsFor blocks root).mp hr
  obtain ⟨⟨hcut,hend,_⟩, htotal⟩ := (mem_rootsFor blocks other).mp ho
  obtain ⟨hsep, hp, hq⟩ := concatRoot_slices hwp ho hc hother
  obtain ⟨left, hl, right, hright, he⟩ := (mem_rootWords hwp hi hj root.shuffle word).mp hword
  have hforbid (first : Bool) (long : List ℕ) (label : ℕ)
      (hlen : long.length = (blocks-1)*width) (hfresh : label ∉ long)
      (hout : word = canonical (if first then faro (List.replicate width label) long
        else faro long (List.replicate width label))) : False := by
    rw [hout] at hfull hsep hp hq
    exact singletonShuffle_no_generated_cut hw (by omega) hb hcut (by omega)
      first hlen hfresh hfull hsep ⟨hp,hq⟩
  have hraw : word = canonical (faro left (right.map (· + root.left))) := by
    simpa [canonicalRootOutput, hs, canonicalSequential_eq, faroSequential_eq] using he
  rcases hone with hfirst | hlast
  · have hlone : left ∈ canonicalFullWords 1 width := hfirst ▸ hl
    rcases canonicalFullWords_decompose hwp hlone with ⟨_, hleft⟩ | ⟨i,j,hi,hj,he,_⟩
    · refine hforbid true (right.map (· + root.left)) 0 ?_ ?_ ?_
      · rw [List.length_map, fullLabelWords_length hwp hright.1, show blocks-1 = root.right by omega]
      · intro hm
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
        omega
      · simpa [hleft] using hraw
    · omega
  · have hrone : right ∈ canonicalFullWords 1 width := hlast ▸ hright
    rcases canonicalFullWords_decompose hwp hrone with ⟨_, hright'⟩ | ⟨i,j,hi,hj,he,_⟩
    · refine hforbid false left root.left ?_ ?_ ?_
      · rw [fullLabelWords_length hwp hl.1, show blocks-1 = root.left by omega]
      · exact fun hm => (Nat.lt_irrefl _) (generated_label_lt hwp hl.1.1 hm)
      · simpa [hright'] using hraw
    · omega

private def singletonVsConcat (width : ℕ) (root other : RootChoice) : Bool :=
  decide ((width = 6 ∨ width = 7) ∧ root.left + root.right ≤ 9 ∧
    ((root.shuffle = true ∧ (root.left = 1 ∨ root.right = 1) ∧ other.shuffle = false) ∨
     (other.shuffle = true ∧ (other.left = 1 ∨ other.right = 1) ∧ root.shuffle = false)))

def rootPairCompatible (width : ℕ) (root other : RootChoice) : Bool :=
  rootMasksCompatible width root other && !singletonVsConcat width root other

theorem rootPairCompatible_of_mem {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks)
    {root other : RootChoice} (hr : root ∈ rootsFor blocks) (ho : other ∈ rootsFor blocks)
    {word : List ℕ} (hleft : word ∈ root.words width) (hright : word ∈ other.words width) :
    rootPairCompatible width root other = true := by
  have hmask := rootMasksCompatible_of_mem hw hn hr ho hleft hright
  simp only [rootPairCompatible, hmask, Bool.true_and, Bool.not_eq_true', singletonVsConcat,
    decide_eq_false_iff_not]
  rintro ⟨hw, hb, hcase⟩
  rw [((mem_rootsFor blocks root).mp hr).2] at hb
  rcases hcase with ⟨hs, hone, hc⟩ | ⟨hs, hone, hc⟩
  · exact singletonRoot_disjoint_concat hw hn hb hr ho hs hone hc hleft hright
  · exact singletonRoot_disjoint_concat hw hn hb ho hr hs hone hc hright hleft

/-- Filter the later roots once for each source root before testing its words. -/
def assignedRootCountsPruned (width : ℕ) : List RootChoice → List ℕ
  | [] => []
  | root :: rest =>
    let later := rest.filter (rootPairCompatible width root)
    (root.words width).countP (fun word => !(later.any fun other => other.accepts width word)) ::
      assignedRootCountsPruned width rest

theorem assignedRootCountsPruned_eq {width blocks : ℕ} (hw : 0 < width) (hn : 1 < blocks)
    (roots : List RootChoice) (hsubset : ∀ root ∈ roots, root ∈ rootsFor blocks) :
    assignedRootCountsPruned width roots = assignedRootCounts width roots := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    have hroot := hsubset root (List.mem_cons_self ..)
    have hrest (other : RootChoice) (ho : other ∈ rest) := hsubset other (List.mem_cons_of_mem _ ho)
    simp only [assignedRootCountsPruned, assignedRootCounts, ih hrest]
    congr 1
    apply List.countP_congr
    intro word hword
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    apply not_congr
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨other, ⟨hm, _⟩, htest⟩
      exact ⟨other, hm, htest⟩
    · rintro ⟨other, hm, htest⟩
      have hold := hrest other hm
      have hother := (RootChoice.accepts_iff hw ((mem_rootsFor blocks other).mp hold).1 word).mp htest
      exact ⟨other, ⟨hm, rootPairCompatible_of_mem hw hn hroot hold hword hother⟩, htest⟩

theorem patternCount_eq_sum_prunedRootCounts {width blocks : ℕ} (hw : 0 < width)
    (hn : 1 < blocks) :
    patternCount blocks width = (assignedRootCountsPruned width (rootsFor blocks)).sum := by
  rw [assignedRootCountsPruned_eq hw hn _ (fun _ h => h)]
  exact patternCount_eq_sum_rootCounts hw hn

/-- Counts of later roots before and after pruning. -/
def prunedRootTestCounts (width : ℕ) : List RootChoice → List (ℕ × ℕ)
  | [] => []
  | root :: rest => (rest.length, (rest.filter (rootPairCompatible width root)).length) ::
      prunedRootTestCounts width rest

theorem nineBlock_prunedRootTestCounts (width : ℕ) (hw : width = 6 ∨ width = 7) :
    ((prunedRootTestCounts width (rootsFor 9)).map Prod.fst).sum = 66 ∧
      ((prunedRootTestCounts width (rootsFor 9)).map Prod.snd).sum = 38 := by
  rcases hw with rfl | rfl <;> decide +kernel

end A394819
