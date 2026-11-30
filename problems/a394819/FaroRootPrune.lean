import FaroRootUnion

namespace A394819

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

/-- Filter the later roots once for each source root before testing its words. -/
def assignedRootCountsPruned (width : ℕ) : List RootChoice → List ℕ
  | [] => []
  | root :: rest =>
    let later := rest.filter (rootMasksCompatible width root)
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
      exact ⟨other, ⟨hm, rootMasksCompatible_of_mem hw hn hroot hold hword hother⟩, htest⟩

theorem patternCount_eq_sum_prunedRootCounts {width blocks : ℕ} (hw : 0 < width)
    (hn : 1 < blocks) :
    patternCount blocks width = (assignedRootCountsPruned width (rootsFor blocks)).sum := by
  rw [assignedRootCountsPruned_eq hw hn _ (fun _ h => h)]
  exact patternCount_eq_sum_rootCounts hw hn

/-- Counts of later roots before and after pruning. -/
def prunedRootTestCounts (width : ℕ) : List RootChoice → List (ℕ × ℕ)
  | [] => []
  | root :: rest => (rest.length, (rest.filter (rootMasksCompatible width root)).length) ::
      prunedRootTestCounts width rest

theorem nineBlock_prunedRootTestCounts (width : ℕ) (hw : width = 6 ∨ width = 7) :
    ((prunedRootTestCounts width (rootsFor 9)).map Prod.fst).sum = 66 ∧
      ((prunedRootTestCounts width (rootsFor 9)).map Prod.snd).sum = 40 := by
  rcases hw with rfl | rfl <;> decide +kernel

end A394819
