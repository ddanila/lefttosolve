import SymbolicDagData

namespace OMA.S_oeis_a383586

def affineMemoRefCheckLookup (width fuel : ℕ) (target : BitVec width) (lookup : ℕ → Option AffineMemoNode)
    (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount) : ℕ → Bool
  | 0 => affineMemoExcludedCheck width target bounds
  | 1 => decide (fuel = 0) && affineAvoidCheck width target 0 bounds amounts
  | index + 2 =>
    match lookup index with
    | none => false
    | some child => affineMemoLinkCheck child fuel bounds amounts

theorem affineMemoRefCheckLookup_sound (width fuel : ℕ) (target : BitVec width) (lookup : ℕ → Option AffineMemoNode)
    (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount) (ref : ℕ)
    (checked : affineMemoRefCheckLookup width fuel target lookup bounds amounts ref = true)
    (known : ∀ (index : ℕ) (child : AffineMemoNode), lookup index = some child → child.fuel = fuel →
      affineSafeOn width child.fuel target child.bounds child.amounts) :
    affineSafeOn width fuel target bounds amounts := by
  rcases ref with _ | _ | ref
  · exact affineMemoExcludedCheck_sound width fuel target bounds amounts checked
  · simp only [affineMemoRefCheckLookup, Bool.and_eq_true, decide_eq_true_eq] at checked
    rw [checked.1]
    exact affineSafeOn_checked width 0 target bounds amounts checked.2
  · cases h : lookup ref with
    | none => simp [affineMemoRefCheckLookup, h] at checked
    | some child =>
      have linked : affineMemoLinkCheck child fuel bounds amounts = true := by
        simpa only [affineMemoRefCheckLookup, h] using checked
      have depth : child.fuel = fuel := (of_decide_eq_true linked).1
      exact affineMemoLinkCheck_sound width fuel target child bounds amounts linked (known ref child h depth)

def affineMemoNodeCheckLookup (width : ℕ) (target : BitVec width) (lookup : ℕ → Option AffineMemoNode)
    (node : AffineMemoNode) : Bool :=
  affineAvoidCheck width target 0 node.bounds node.amounts &&
    (List.finRange 4).all fun i =>
      (List.finRange 4).all fun j =>
        i == j || affineMemoRefCheckLookup width (node.fuel - 1) target lookup
          (affineStepBounds node.bounds node.amounts i j)
          (affineStepAmounts node.amounts i j) (node.refs i j)

theorem affineMemoNodeCheckLookup_sound (width : ℕ) (target : BitVec width) (lookup : ℕ → Option AffineMemoNode)
    (checked : ∀ (index : ℕ) (node : AffineMemoNode), lookup index = some node → affineMemoNodeCheckLookup width target lookup node = true)
    (index : ℕ) (node : AffineMemoNode) (member : lookup index = some node) :
    affineSafeOn width node.fuel target node.bounds node.amounts := by
  generalize depth : node.fuel = fuel
  induction fuel generalizing index node with
  | zero =>
    have localCheck := checked index node member
    simp only [affineMemoNodeCheckLookup, Bool.and_eq_true] at localCheck
    exact affineSafeOn_checked width 0 target node.bounds node.amounts localCheck.1
  | succ fuel ih =>
    have localCheck := checked index node member
    simp only [affineMemoNodeCheckLookup, Bool.and_eq_true, depth, Nat.add_sub_cancel] at localCheck
    apply affineSafeOn_of_steps width fuel target node.bounds node.amounts
    · exact affineSafeOn_checked width 0 target node.bounds node.amounts localCheck.1
    · intro i j distinct
      have next := List.all_eq_true.mp (List.all_eq_true.mp localCheck.2 i (List.mem_finRange i))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, distinct, false_or] at next
      exact affineMemoRefCheckLookup_sound width fuel target lookup _ _ _ next
        (fun childIndex child childMember childDepth => by
          have safe := ih childIndex child childMember childDepth
          simpa only [childDepth] using safe)

end OMA.S_oeis_a383586
