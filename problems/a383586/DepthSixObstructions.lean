namespace OMA.S_oeis_a383586

def depthSixVerifiedTotals : List ℕ := [551, 564, 573, 576, 594, 608]

private theorem depthSixObstructionOfCheck (n : ℕ) (state : State) (sum : total state = n)
    (rejected : canEmptyCheckFast 6 state = false) : ¬ diameterAtMost n 6 := by
  intro upper
  have reached := (canEmptyCheckFast_spec 6 state).mpr (upper state sum)
  rw [rejected] at reached
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthSixVerifiedTotals_obstruct (n : ℕ) (member : n ∈ depthSixVerifiedTotals) :
    ¬ diameterAtMost n 6 := by
  simp only [depthSixVerifiedTotals, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact depthSixObstructionOfCheck 551 ![93, 103, 127, 228]
      (by decide) (by decide +kernel)
  · exact depthSixObstructionOfCheck 564 ![87, 137, 167, 173]
      (by decide) (by decide +kernel)
  · exact depthSixObstructionOfCheck 573 ![94, 103, 164, 212]
      (by decide) (by decide +kernel)
  · exact depthSixObstructionOfCheck 576 ![89, 97, 111, 279]
      (by decide) (by decide +kernel)
  · exact depthSix594_direct
  · exact depthSixObstructionOfCheck 608 ![87, 103, 202, 216]
      (by decide) (by decide +kernel)

theorem depthSixVerifiedMultiples_obstruct (S : ℕ) (positive : 0 < S)
    (divisor : ∃ n ∈ depthSixVerifiedTotals, n ∣ S) : ¬ diameterAtMost S 6 := by
  obtain ⟨n, member, factor, rfl⟩ := divisor
  have factorPositive : 0 < factor := by
    by_contra h
    have hz : factor = 0 := by omega
    simp [hz] at positive
  simpa only [Nat.mul_comm] using
    not_diameterAtMost_scale n 6 factor factorPositive (depthSixVerifiedTotals_obstruct n member)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem restrictAffineNonneg_spec (bounds : ℤ × ℤ) (f : AffineAmount) (x : ℤ) :
    (restrictAffineNonneg bounds f).1 ≤ x ∧ x ≤ (restrictAffineNonneg bounds f).2 ↔
      bounds.1 ≤ x ∧ x ≤ bounds.2 ∧ 0 ≤ affineAmountAt x f := by
  by_cases positive : 0 < f.1
  · have floor : -x ≤ f.2 / f.1 ↔ -x * f.1 ≤ f.2 :=
      Int.le_ediv_iff_mul_le positive
    simp only [restrictAffineNonneg, if_pos positive, max_le_iff, affineAmountAt]
    rw [show -(f.2 / f.1) ≤ x ↔ -x ≤ f.2 / f.1 by omega, floor]
    simp only [neg_mul, mul_comm x f.1]
    omega
  · by_cases negative : f.1 < 0
    · have floor : x ≤ f.2 / (-f.1) ↔ x * (-f.1) ≤ f.2 :=
        Int.le_ediv_iff_mul_le (by omega)
      simp only [restrictAffineNonneg, if_neg positive, if_pos negative, le_min_iff,
        floor, affineAmountAt, mul_neg, mul_comm x f.1]
      omega
    · have flat : f.1 = 0 := by omega
      rw [restrictAffineNonneg, if_neg positive, if_neg negative]
      by_cases bad : f.2 < 0
      · simp only [if_pos bad, affineAmountAt, flat, zero_mul, zero_add]
        omega
      · simp only [if_neg bad, affineAmountAt, flat, zero_mul, zero_add]
        omega

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def intervalBits (width : ℕ) (bounds : ℤ × ℤ) : BitVec width :=
  intervalMask width bounds.1.toNat (min bounds.2.toNat (width - 1))

private theorem intervalBits_complete (width n : ℕ) (bounds : ℤ × ℤ)
    (index : n < width) (lower : bounds.1 ≤ (n : ℤ)) (upper : (n : ℤ) ≤ bounds.2) :
    (intervalBits width bounds).getLsbD n = true := by
  have low : bounds.1.toNat ≤ n := Int.toNat_le.mpr lower
  have top : n ≤ bounds.2.toNat := by omega
  apply (intervalMask_bit _ _ _ _).mpr
  omega

private def maskUnion (width : ℕ) (masks : List (BitVec width)) : BitVec width :=
  masks.foldr (· ||| ·) 0

private theorem maskUnion_hit (width n : ℕ) (masks : List (BitVec width))
    (mask : BitVec width) (member : mask ∈ masks) (hit : mask.getLsbD n = true) :
    (maskUnion width masks).getLsbD n = true := by
  induction masks with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp [maskUnion, hit]
    · simp only [maskUnion, List.foldr_cons, BitVec.getLsbD_or, Bool.or_eq_true]
      exact Or.inr (ih later)

private def affineZeroBits (width : ℕ) (bounds : ℤ × ℤ) (f : AffineAmount) : BitVec width :=
  intervalBits width (restrictAffineNonneg (restrictAffineNonneg bounds f) (-f.1, -f.2))

private theorem affineZeroBits_complete (width n : ℕ) (bounds : ℤ × ℤ) (f : AffineAmount)
    (index : n < width) (lower : bounds.1 ≤ (n : ℤ)) (upper : (n : ℤ) ≤ bounds.2)
    (zero : affineAmountAt n f = 0) : (affineZeroBits width bounds f).getLsbD n = true := by
  have first := (restrictAffineNonneg_spec bounds f n).mpr ⟨lower, upper, zero.ge⟩
  have second := (restrictAffineNonneg_spec _ (-f.1, -f.2) n).mpr
    ⟨first.1, first.2, by simp only [affineAmountAt, neg_mul] at zero ⊢; omega⟩
  exact intervalBits_complete width n _ index second.1 second.2

private def affineStateZeroBits (width : ℕ) (bounds : ℤ × ℤ)
    (a : Fin 4 → AffineAmount) : BitVec width :=
  maskUnion width ((List.finRange 4).map fun i => affineZeroBits width bounds (a i))

def affineReachBits (width : ℕ) : ℕ → (ℤ × ℤ) → (Fin 4 → AffineAmount) → BitVec width
  | 0, bounds, a => affineStateZeroBits width bounds a
  | d + 1, bounds, a =>
    if bounds.2 < bounds.1 then 0
    else
      affineStateZeroBits width bounds a |||
        maskUnion width ((List.finRange 4).flatMap fun i =>
          (List.finRange 4).map fun j =>
            if i = j then 0
            else
              let gap := ((a j).1 - (a i).1, (a j).2 - (a i).2)
              let doubled := (2 * (a i).1, 2 * (a i).2)
              affineReachBits width d (restrictAffineNonneg bounds gap)
                (Function.update (Function.update a i doubled) j gap))

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private theorem affineStateZeroBits_complete (width n : ℕ) (bounds : ℤ × ℤ)
    (a : Fin 4 → AffineAmount) (state : State) (index : n < width)
    (lower : bounds.1 ≤ (n : ℤ)) (upper : (n : ℤ) ≤ bounds.2)
    (rep : ∀ i, affineAmountAt n (a i) = (state i : ℤ)) (zero : hasZero state) :
    (affineStateZeroBits width bounds a).getLsbD n = true := by
  obtain ⟨i, hz⟩ := zero
  apply maskUnion_hit _ _ _ (affineZeroBits width bounds (a i))
  · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · exact affineZeroBits_complete width n bounds (a i) index lower upper
      (by simp [rep, hz])

theorem affineReachBits_complete (width d n : ℕ) (bounds : ℤ × ℤ)
    (a : Fin 4 → AffineAmount) (state : State) (index : n < width)
    (lower : bounds.1 ≤ (n : ℤ)) (upper : (n : ℤ) ≤ bounds.2)
    (rep : ∀ i, affineAmountAt n (a i) = (state i : ℤ))
    (reached : canEmptyWithin d state) :
    (affineReachBits width d bounds a).getLsbD n = true := by
  induction d generalizing bounds a state with
  | zero => exact affineStateZeroBits_complete width n bounds a state index lower upper rep reached
  | succ d ih =>
    rw [affineReachBits, if_neg (by omega), BitVec.getLsbD_or, Bool.or_eq_true]
    rcases reached with zero | ⟨_, ⟨i, j, distinct, ordered, rfl⟩, reached⟩
    · exact Or.inl (affineStateZeroBits_complete width n bounds a state index lower upper rep zero)
    · apply Or.inr
      let gap : AffineAmount := ((a j).1 - (a i).1, (a j).2 - (a i).2)
      let doubled : AffineAmount := (2 * (a i).1, 2 * (a i).2)
      let rest := affineReachBits width d (restrictAffineNonneg bounds gap)
        (Function.update (Function.update a i doubled) j gap)
      apply maskUnion_hit _ _ _ rest
      · apply List.mem_flatMap.mpr
        refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
        simp [distinct, rest, gap, doubled]
      have gapEval : affineAmountAt n gap = (state j : ℤ) - state i := by
        rw [← rep i, ← rep j]
        simp only [gap, affineAmountAt]
        ring
      have doubleEval : affineAmountAt n doubled = 2 * (state i : ℤ) := by
        rw [← rep i]
        simp only [doubled, affineAmountAt]
        ring
      have restricted := (restrictAffineNonneg_spec bounds gap n).mpr
        ⟨lower, upper, by rw [gapEval]; exact sub_nonneg.mpr (by exact_mod_cast ordered)⟩
      apply ih _ _ _ restricted.1 restricted.2 _ reached
      intro k
      by_cases last : k = j
      · subst k
        simp [gapEval, Int.ofNat_sub ordered]
      · by_cases first : k = i
        · subst k
          simp [last, doubleEval]
        · simp [first, last, rep]

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def fixedPrefixAffineAmounts (a b c : ℕ) : Fin 4 → AffineAmount :=
  ![(0, a), (0, b), (0, c), (1, -(a : ℤ) - b - c)]

theorem affineFamilyObstruction (width fuel S a b c : ℕ) (bounds : ℤ × ℤ)
    (index : S < width) (lower : bounds.1 ≤ (S : ℤ)) (upper : (S : ℤ) ≤ bounds.2)
    (sumBound : a + b + c ≤ S)
    (missing : (affineReachBits width fuel bounds (fixedPrefixAffineAmounts a b c)).getLsbD S = false) :
    ¬ diameterAtMost S fuel := by
  intro diameter
  let state : State := ![a, b, c, S - a - b - c]
  have sum : total state = S := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt S (fixedPrefixAffineAmounts a b c i) = (state i : ℤ) := by
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
    ring
  have hit := affineReachBits_complete width fuel S bounds _ state index lower upper rep (diameter _ sum)
  rw [missing] at hit
  contradiction

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private theorem maskUnion_member (width n : ℕ) (masks : List (BitVec width))
    (hit : (maskUnion width masks).getLsbD n = true) :
    ∃ mask ∈ masks, mask.getLsbD n = true := by
  induction masks with
  | nil => simp [maskUnion] at hit
  | cons head tail ih =>
    simp only [maskUnion, List.foldr_cons, BitVec.getLsbD_or, Bool.or_eq_true] at hit
    rcases hit with h | h
    · exact ⟨head, List.mem_cons_self, h⟩
    · obtain ⟨mask, member, set⟩ := ih h
      exact ⟨mask, List.mem_cons_of_mem _ member, set⟩

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def affineBranchBits (width fuel : ℕ) (bounds : ℤ × ℤ)
    (a : Fin 4 → AffineAmount) (i j : Fin 4) : BitVec width :=
  if i = j then 0
  else
    let gap := ((a j).1 - (a i).1, (a j).2 - (a i).2)
    let doubled := (2 * (a i).1, 2 * (a i).2)
    affineReachBits width fuel (restrictAffineNonneg bounds gap)
      (Function.update (Function.update a i doubled) j gap)

theorem affineReachBits_succ_disjoint (width fuel : ℕ) (bounds : ℤ × ℤ)
    (a : Fin 4 → AffineAmount) (target : BitVec width)
    (terminal : affineStateZeroBits width bounds a &&& target = 0)
    (branches : ∀ i j : Fin 4, affineBranchBits width fuel bounds a i j &&& target = 0) :
    affineReachBits width (fuel + 1) bounds a &&& target = 0 := by
  by_cases empty : bounds.2 < bounds.1
  · simp [affineReachBits, empty]
  let masks := (List.finRange 4).flatMap fun i =>
    (List.finRange 4).map (affineBranchBits width fuel bounds a i)
  have recursion : affineReachBits width (fuel + 1) bounds a =
      affineStateZeroBits width bounds a ||| maskUnion width masks := by
    rw [affineReachBits, if_neg empty]
    rfl
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro n _
  rw [recursion, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases bit : target.getLsbD n with
  | false => simp
  | true =>
    have zero := congrArg (fun x : BitVec width => x.getLsbD n) terminal
    have hz : (affineStateZeroBits width bounds a).getLsbD n = false := by
      simpa [bit] using zero
    have hnext : (maskUnion width masks).getLsbD n = false := by
      cases hit : (maskUnion width masks).getLsbD n with
      | false => rfl
      | true =>
        obtain ⟨mask, member, set⟩ := maskUnion_member _ _ _ hit
        obtain ⟨i, _, mi⟩ := List.mem_flatMap.mp member
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp mi
        have miss := congrArg (fun x : BitVec width => x.getLsbD n) (branches i j)
        simp [bit, set] at miss
    simp [hz, hnext]

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depthSixFirstFamilyTotals : BitVec 3466 := 0xa20208828828208a20a08a28028028a20a08a20828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28828a28a28a28228a28a28a28a28a28a28a20a28a28a28a28228a20a28a28a08a08a20a28a28228828228a28a2aaa8a8aaaaaaa2aaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaa2aaaaaaaaaa8aaaaa2aaaa2aaaaaaaaa288aaaa8aaa2a22a08ace68f9da9ba82a327784dbb0f2dddc76f3478b0a70dbb10b0a1a6e59a197b6a1a816cf2196f080327e38134a4e000080c0103020028000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def depthSixPrefix : Fin 4 → AffineAmount := fixedPrefixAffineAmounts 27 46 53

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyTerminal :
    affineStateZeroBits 3466 (473, 3465) depthSixPrefix &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch00 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 0 0 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch01 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 0 1 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch02 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 0 2 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch03 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 0 3 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch10 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 1 0 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch11 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 1 1 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch12 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 1 2 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch13 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 1 3 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch20 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 2 0 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch21 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 2 1 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch22 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 2 2 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch23 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 2 3 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch30 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 3 0 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch31 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 3 1 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch32 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 3 2 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem familyBranch33 :
    affineBranchBits 3466 5 (473, 3465) depthSixPrefix 3 3 &&& depthSixFirstFamilyTotals = 0 := by decide +kernel

private theorem depthSixFirstFamilyMissing :
    affineReachBits 3466 6 (473, 3465) depthSixPrefix &&& depthSixFirstFamilyTotals = 0 := by
  apply affineReachBits_succ_disjoint
  · exact familyTerminal
  · intro i j
    fin_cases i <;> fin_cases j
    · exact familyBranch00
    · exact familyBranch01
    · exact familyBranch02
    · exact familyBranch03
    · exact familyBranch10
    · exact familyBranch11
    · exact familyBranch12
    · exact familyBranch13
    · exact familyBranch20
    · exact familyBranch21
    · exact familyBranch22
    · exact familyBranch23
    · exact familyBranch30
    · exact familyBranch31
    · exact familyBranch32
    · exact familyBranch33

theorem depthSixFirstFamily (S : ℕ) (lower : 473 ≤ S) (upper : S ≤ 3465)
    (member : depthSixFirstFamilyTotals.getLsbD S = true) : ¬ diameterAtMost S 6 := by
  apply affineFamilyObstruction 3466 6 S 27 46 53 (473, 3465)
    (by omega) (by change (473 : ℤ) ≤ (S : ℤ); exact_mod_cast lower)
    (by change (S : ℤ) ≤ 3465; exact_mod_cast upper) (by omega)
  have noHit := congrArg (fun mask : BitVec 3466 => mask.getLsbD S) depthSixFirstFamilyMissing
  simpa [member, depthSixPrefix] using noHit

end OMA.S_oeis_a383586
