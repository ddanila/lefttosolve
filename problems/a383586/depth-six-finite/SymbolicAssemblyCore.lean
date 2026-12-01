import SymbolicCatalog

namespace OMA.S_oeis_a383586

def hasEarlierFactor (lower S : ℕ) : Bool :=
  (List.range' 2 (S / (lower + 1) - 1)).any fun k => S % k == 0

theorem obstructionFromPrimitiveInterval (lower upper d : ℕ)
    (primitive : ∀ S : ℕ, lower < S → S ≤ upper →
      hasEarlierFactor lower S = false → ¬ diameterAtMost S d)
    (S : ℕ) (lo : lower < S) (hi : S ≤ upper) : ¬ diameterAtMost S d := by
  induction S using Nat.strong_induction_on with
  | h S ih =>
    cases h : hasEarlierFactor lower S with
    | false => exact primitive S lo hi h
    | true =>
      unfold hasEarlierFactor at h
      obtain ⟨k, hk, divides⟩ := List.any_eq_true.mp h
      obtain ⟨klo, khi⟩ := List.mem_range'_1.mp hk
      have positive : 0 < k := by omega
      have bound : k ≤ S / (lower + 1) := by omega
      have step : k * (lower + 1) ≤ S := by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < lower + 1)).mp bound
      have quotient : lower + 1 ≤ S / k := by
        apply (Nat.le_div_iff_mul_le positive).mpr
        simpa [Nat.mul_comm] using step
      have smaller : S / k < S := Nat.div_lt_self (by omega) (by omega)
      have covered := ih (S / k) smaller (by omega) (by omega)
      have scaled := not_diameterAtMost_scale (S / k) d k positive covered
      have divisible : k ∣ S := Nat.dvd_of_mod_eq_zero (by simpa using divides)
      rwa [Nat.mul_comm, Nat.div_mul_cancel divisible] at scaled

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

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

private def depthSixRequired : BitVec 3466 :=
  maskUnion 3466 ((List.range' 473 2993).filterMap fun n =>
    if hasEarlierFactor 472 n then none else some (intervalMask 3466 n n))

private theorem depthSixRequired_bit (S : ℕ) (lower : 473 ≤ S) (upper : S ≤ 3465)
    (primitive : hasEarlierFactor 472 S = false) :
    depthSixRequired.getLsbD S = true := by
  apply maskUnion_hit _ _ _ (intervalMask 3466 S S)
  · apply List.mem_filterMap.mpr
    exact ⟨S, List.mem_range'_1.mpr ⟨lower, by omega⟩, by simp [primitive]⟩
  · exact (intervalMask_bit _ _ _ _).mpr ⟨le_rfl, by omega, le_rfl, le_rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSixFamilyCoverage :
    let coverage := maskUnion 3466 (depthSixFamilies.map (affineFamilyDomain 3466))
    coverage &&& depthSixRequired = depthSixRequired := by decide +kernel

def depthSixFamilyValid (family : AffineFamilyCertificate 3466) : Prop :=
  ∀ S : ℕ, 473 ≤ S → S ≤ 3465 →
    (affineFamilyDomain 3466 family).getLsbD S = true → ¬ diameterAtMost S 6

theorem depthSixFiniteObstructionsOfValid
    (checked : ∀ family ∈ depthSixFamilies, depthSixFamilyValid family)
    (S : ℕ) (lower : 473 ≤ S) (upper : S ≤ 3465) :
    ¬ diameterAtMost S 6 := by
  apply obstructionFromPrimitiveInterval 472 3465 6 _ S (by omega) upper
  intro n lo hi primitive
  have required := depthSixRequired_bit n (by omega) hi primitive
  have bit := congrArg (fun mask : BitVec 3466 => mask.getLsbD n) depthSixFamilyCoverage
  have covered : (maskUnion 3466 (depthSixFamilies.map (affineFamilyDomain 3466))).getLsbD n =
      true := by
    simpa [required] using bit
  obtain ⟨mask, member, hit⟩ := maskUnion_member _ _ _ covered
  obtain ⟨family, included, rfl⟩ := List.mem_map.mp member
  exact checked family included n (by omega) hi hit

end OMA.S_oeis_a383586
