import SymbolicNodeLinks

namespace OMA.S_oeis_a383586

def affineMemoRefCheck (width fuel : ℕ) (target : BitVec width) (nodes : Array AffineMemoNode)
    (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount) : ℕ → Bool
  | 0 => affineMemoExcludedCheck width target bounds
  | 1 => decide (fuel = 0) && affineAvoidCheck width target 0 bounds amounts
  | index + 2 =>
    match nodes[index]? with
    | none => false
    | some child => affineMemoLinkCheck child fuel bounds amounts

theorem affineMemoRefCheck_sound (width fuel : ℕ) (target : BitVec width) (nodes : Array AffineMemoNode)
    (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount) (ref : ℕ)
    (checked : affineMemoRefCheck width fuel target nodes bounds amounts ref = true)
    (known : ∀ (index : ℕ) (child : AffineMemoNode), nodes[index]? = some child → child.fuel = fuel →
      affineSafeOn width child.fuel target child.bounds child.amounts) :
    affineSafeOn width fuel target bounds amounts := by
  rcases ref with _ | _ | ref
  · exact affineMemoExcludedCheck_sound width fuel target bounds amounts checked
  · simp only [affineMemoRefCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
    rw [checked.1]
    exact affineSafeOn_checked width 0 target bounds amounts checked.2
  · cases h : nodes[ref]? with
    | none => simp [affineMemoRefCheck, h] at checked
    | some child =>
      have linked : affineMemoLinkCheck child fuel bounds amounts = true := by
        simpa only [affineMemoRefCheck, h] using checked
      have depth : child.fuel = fuel := (of_decide_eq_true linked).1
      exact affineMemoLinkCheck_sound width fuel target child bounds amounts linked (known ref child h depth)

def affineMemoNodeCheck (width : ℕ) (target : BitVec width) (nodes : Array AffineMemoNode)
    (node : AffineMemoNode) : Bool :=
  affineAvoidCheck width target 0 node.bounds node.amounts &&
    (List.finRange 4).all fun i =>
      (List.finRange 4).all fun j =>
        i == j || affineMemoRefCheck width (node.fuel - 1) target nodes
          (affineStepBounds node.bounds node.amounts i j)
          (affineStepAmounts node.amounts i j) (node.refs i j)

theorem affineMemoNodeCheck_sound (width : ℕ) (target : BitVec width) (nodes : Array AffineMemoNode)
    (checked : ∀ (index : ℕ) (node : AffineMemoNode), nodes[index]? = some node → affineMemoNodeCheck width target nodes node = true)
    (index : ℕ) (node : AffineMemoNode) (member : nodes[index]? = some node) :
    affineSafeOn width node.fuel target node.bounds node.amounts := by
  generalize depth : node.fuel = fuel
  induction fuel generalizing index node with
  | zero =>
    have localCheck := checked index node member
    simp only [affineMemoNodeCheck, Bool.and_eq_true] at localCheck
    exact affineSafeOn_checked width 0 target node.bounds node.amounts localCheck.1
  | succ fuel ih =>
    have localCheck := checked index node member
    simp only [affineMemoNodeCheck, Bool.and_eq_true, depth, Nat.add_sub_cancel] at localCheck
    apply affineSafeOn_of_steps width fuel target node.bounds node.amounts
    · exact affineSafeOn_checked width 0 target node.bounds node.amounts localCheck.1
    · intro i j distinct
      have next := List.all_eq_true.mp (List.all_eq_true.mp localCheck.2 i (List.mem_finRange i))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, distinct, false_or] at next
      exact affineMemoRefCheck_sound width fuel target nodes _ _ _ next
        (fun childIndex child childMember childDepth => by
          have safe := ih childIndex child childMember childDepth
          simpa only [childDepth] using safe)

end OMA.S_oeis_a383586
