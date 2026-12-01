import BoundaryCoreSlim

namespace OMA.S_oeis_a383586

private def restrictAffineNonneg (bounds : ℤ × ℤ) (f : AffineAmount) : ℤ × ℤ :=
  if 0 < f.1 then (max bounds.1 (-(f.2 / f.1)), bounds.2)
  else if f.1 < 0 then (bounds.1, min bounds.2 (f.2 / (-f.1)))
  else if f.2 < 0 then (1, 0)
  else bounds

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

structure AffineFamilyCertificate (width : ℕ) where
  first : ℕ
  second : ℕ
  third : ℕ
  assigned : BitVec width

def affineFamilyDomain (width : ℕ) (family : AffineFamilyCertificate width) : BitVec width :=
  family.assigned &&&
    intervalMask width (family.first + family.second + family.third) (width - 1)

def affineFamilyCheck (width fuel lo hi : ℕ) (family : AffineFamilyCertificate width) : Prop :=
  affineReachBits width fuel (lo, hi)
    (fixedPrefixAffineAmounts family.first family.second family.third) &&&
      affineFamilyDomain width family = 0

theorem affineFamilyCheck_sound (width fuel lo hi S : ℕ)
    (family : AffineFamilyCertificate width) (lower : lo ≤ S) (upper : S ≤ hi)
    (checked : affineFamilyCheck width fuel lo hi family)
    (covered : (affineFamilyDomain width family).getLsbD S = true) :
    ¬ diameterAtMost S fuel := by
  have inside := covered
  simp only [affineFamilyDomain, BitVec.getLsbD_and, Bool.and_eq_true] at inside
  obtain ⟨_, widthBound, sumBound, below⟩ := (intervalMask_bit _ _ _ _).mp inside.2
  apply affineFamilyObstruction width fuel S family.first family.second family.third (lo, hi)
    (by omega) (by change (lo : ℤ) ≤ (S : ℤ); exact_mod_cast lower)
    (by change (S : ℤ) ≤ (hi : ℤ); exact_mod_cast upper) sumBound
  have noHit := congrArg (fun mask : BitVec width => mask.getLsbD S) checked
  simpa [covered] using noHit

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

theorem affineFamilyCover_sound (width fuel lo hi S : ℕ)
    (families : List (AffineFamilyCertificate width)) (lower : lo ≤ S) (upper : S ≤ hi)
    (checked : ∀ family ∈ families, affineFamilyCheck width fuel lo hi family)
    (covered : (maskUnion width (families.map (affineFamilyDomain width))).getLsbD S = true) :
    ¬ diameterAtMost S fuel := by
  obtain ⟨mask, member, bit⟩ := maskUnion_member _ _ _ covered
  obtain ⟨family, included, rfl⟩ := List.mem_map.mp member
  exact affineFamilyCheck_sound width fuel lo hi S family lower upper (checked family included) bit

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

def affineAvoidCheck (width : ℕ) (target : BitVec width) :
    ℕ → (ℤ × ℤ) → (Fin 4 → AffineAmount) → Bool
  | 0, bounds, a => decide (affineStateZeroBits width bounds a &&& target = 0)
  | fuel + 1, bounds, a =>
    if intervalBits width bounds &&& target = 0 then true
    else
      decide (affineStateZeroBits width bounds a &&& target = 0) &&
        (List.finRange 4).all fun i =>
          (List.finRange 4).all fun j =>
            i == j ||
              let gap := ((a j).1 - (a i).1, (a j).2 - (a i).2)
              let doubled := (2 * (a i).1, 2 * (a i).2)
              affineAvoidCheck width target fuel (restrictAffineNonneg bounds gap)
                (Function.update (Function.update a i doubled) j gap)

private theorem checkedBitAbsent (width n : ℕ) (target mask : BitVec width)
    (disjoint : mask &&& target = 0) (selected : target.getLsbD n = true) :
    mask.getLsbD n = false := by
  have bit := congrArg (fun x : BitVec width => x.getLsbD n) disjoint
  simpa [selected] using bit

private theorem affineAvoid_noZero (width n : ℕ) (target : BitVec width)
    (bounds : ℤ × ℤ) (a : Fin 4 → AffineAmount) (state : State) (index : n < width)
    (selected : target.getLsbD n = true) (lo : bounds.1 ≤ (n : ℤ)) (hi : (n : ℤ) ≤ bounds.2)
    (rep : ∀ i, affineAmountAt n (a i) = (state i : ℤ))
    (test : affineStateZeroBits width bounds a &&& target = 0) : ¬ hasZero state := by
  intro zero
  have bit := affineStateZeroBits_complete width n bounds a state index lo hi rep zero
  rw [checkedBitAbsent width n target _ test selected] at bit
  contradiction

theorem affineAvoidCheck_sound (width fuel n : ℕ) (target : BitVec width)
    (bounds : ℤ × ℤ) (a : Fin 4 → AffineAmount) (state : State) (index : n < width)
    (selected : target.getLsbD n = true)
    (lo : bounds.1 ≤ (n : ℤ)) (hi : (n : ℤ) ≤ bounds.2)
    (rep : ∀ i, affineAmountAt n (a i) = (state i : ℤ))
    (checked : affineAvoidCheck width target fuel bounds a = true) : ¬ canEmptyWithin fuel state := by
  induction fuel generalizing bounds a state with
  | zero =>
    exact affineAvoid_noZero width n target bounds a state index selected lo hi rep (of_decide_eq_true checked)
  | succ fuel ih =>
    intro reach
    by_cases excluded : intervalBits width bounds &&& target = 0
    · have bit := intervalBits_complete width n bounds index lo hi
      rw [checkedBitAbsent width n target _ excluded selected] at bit
      contradiction
    rw [affineAvoidCheck, if_neg excluded, Bool.and_eq_true] at checked
    rcases reach with zero | ⟨_, ⟨i, j, distinct, ordered, rfl⟩, reached⟩
    · exact affineAvoid_noZero width n target bounds a state index selected lo hi rep (of_decide_eq_true checked.1) zero
    · let gap : AffineAmount := ((a j).1 - (a i).1, (a j).2 - (a i).2)
      let doubled : AffineAmount := (2 * (a i).1, 2 * (a i).2)
      have branch := List.all_eq_true.mp (List.all_eq_true.mp checked.2 i (List.mem_finRange i))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, distinct, false_or] at branch
      have gapEval : affineAmountAt n gap = (state j : ℤ) - state i := by
        rw [← rep i, ← rep j]
        simp only [gap, affineAmountAt]
        ring
      have doubleEval : affineAmountAt n doubled = 2 * (state i : ℤ) := by
        rw [← rep i]
        simp only [doubled, affineAmountAt]
        ring
      have restricted := (restrictAffineNonneg_spec bounds gap n).mpr
        ⟨lo, hi, by rw [gapEval]; exact sub_nonneg.mpr (by exact_mod_cast ordered)⟩
      refine ih _ (Function.update (Function.update a i doubled) j gap) _
        restricted.1 restricted.2 ?_ branch reached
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

theorem affineFamilyAvoid_sound (width fuel lo hi S : ℕ)
    (family : AffineFamilyCertificate width) (lower : lo ≤ S) (upper : S ≤ hi)
    (checked : affineAvoidCheck width (affineFamilyDomain width family) fuel (lo, hi)
      (fixedPrefixAffineAmounts family.first family.second family.third) = true)
    (covered : (affineFamilyDomain width family).getLsbD S = true) :
    ¬ diameterAtMost S fuel := by
  intro diameter
  have inside := covered
  simp only [affineFamilyDomain, BitVec.getLsbD_and, Bool.and_eq_true] at inside
  obtain ⟨_, widthBound, sumBound, below⟩ := (intervalMask_bit _ _ _ _).mp inside.2
  let a := family.first
  let b := family.second
  let c := family.third
  let state : State := ![a, b, c, S - a - b - c]
  have sum : total state = S := by
    change a + b + c ≤ S at sumBound
    simp [state, total, Fin.sum_univ_four]
    omega
  have rep (i : Fin 4) : affineAmountAt S (fixedPrefixAffineAmounts a b c i) = (state i : ℤ) := by
    change a + b + c ≤ S at sumBound
    fin_cases i <;> simp [fixedPrefixAffineAmounts, affineAmountAt, state]
    rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
    ring
  exact affineAvoidCheck_sound width fuel S _ (lo, hi) _ state
    (by omega) covered
    (by change (lo : ℤ) ≤ (S : ℤ); exact_mod_cast lower)
    (by change (S : ℤ) ≤ (hi : ℤ); exact_mod_cast upper)
    rep checked (diameter _ sum)

end OMA.S_oeis_a383586
