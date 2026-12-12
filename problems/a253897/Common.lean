import Certificate
import OMAStatements.S_oeis_a252984

/-! Local comparison. Certificate is the unchanged H1 proof for A253897.
Only the definitions of the two OEIS entries are used. -/

namespace CommonRestart
open OMA.S_oeis_a253897 OMA.R_oeis_a253897_R1 GreedyRestart
open OMA.S_oeis_a252984 (tab a)

theorem orbit4 (k n : ℕ) :
    tab (k+n) = (fun l => l ++ [next l])^[n] (tab k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,tab,Function.iterate_succ_apply',ih]
    rfl

set_option maxHeartbeats 2000000 in
theorem restart4 : (tab 49).Perm (List.range' 1 50) := by
  let xs : List ℕ :=
    [12,8,24,6,10,16,20,25,3,7,5,22,13,1,19,14,11,27,9,17,2,29,15,21,23,
     28,34,30,31,18,35,33,26,32,37,36,38,39,45,42,43,40,49,41,48,46,44,47,50]
  have h : check [4] xs = true := by decide +kernel
  rw [show 49 = 0 + xs.length by rfl, orbit4]
  exact sound [4] xs h

theorem common (n : ℕ) : (initialTerms (49+n)).Perm (tab (49+n)) := by
  rw [orbit,orbit4]
  exact sameOrbit (List.Perm.trans OMA.solution restart4.symm) n

section
variable {t : ℕ → List ℕ} {s : ℕ} (zero : t 0 = [s])
    (step : ∀ i, t (i+1) = t i ++ [next (t i)])
include zero step

theorem length (n : ℕ) : (t n).length = n+1 := by
  induction n with
  | zero => simp [zero]
  | succ n ih => simp [step,ih]

theorem term (n : ℕ) : (t (n+1)).getD (n+1) 0 = next (t n) := by
  rw [step,List.getD_append_right _ _ _ _ (length zero step n).le,length zero step n]
  simp

theorem memPrefix (n x : ℕ) :
    x ∈ t n ↔ ∃ i ≤ n, (t i).getD i 0 = x := by
  induction n with
  | zero => simp [zero,eq_comm]
  | succ n ih =>
    rw [step,List.mem_append,List.mem_singleton,ih,← term zero step n]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨_,le_rfl,e.symm⟩
    · rintro ⟨i,hi,rfl⟩
      rcases hi.eq_or_lt with rfl|lt
      · exact Or.inr rfl
      · exact Or.inl ⟨_,Nat.le_of_lt_succ lt,rfl⟩

theorem occurs (x : ℕ) :
    (∃ i, (t i).getD i 0 = x) ↔ ∃ n, x ∈ t (49+n) := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,(memPrefix zero step _ _).mpr ⟨i,by omega,e⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨i,_,e⟩ := (memPrefix zero step _ _).mp h
    exact ⟨i,e⟩

theorem bounds (hs : 3 ≤ s) (n : ℕ) : 0 < (t n).sum ∧ 3 ≤ (t n).prod := by
  induction n with
  | zero => simp [zero]; omega
  | succ n ih =>
    rw [step,List.prod_append,List.prod_singleton,List.sum_append]
    exact ⟨Nat.add_pos_left ih.1 _,ih.2.trans (Nat.le_mul_of_pos_right _ (fresh ih.1 ih.2).1)⟩
end

lemma start3 : initialTerms 0 = [3] := rfl
lemma start4 : tab 0 = [4] := rfl
lemma step3 (n : ℕ) : initialTerms (n+1) = initialTerms n ++ [next (initialTerms n)] := by
  rw [initialTerms]
lemma step4 (n : ℕ) : tab (n+1) = tab n ++ [next (tab n)] := by
  rw [tab]
  rfl

theorem tail (n : ℕ) : value (50+n) = a (50+n) := by
  rw [show 50+n = 49+n+1 by omega,value,a,term start3 step3,term start4 step4]
  exact sameNext (common n)

theorem rangeEq (x : ℕ) : (∃ i, value i = x) ↔ ∃ i, a i = x := by
  unfold value a
  rw [occurs start3 step3,occurs start4 step4]
  exact exists_congr fun n => (common n).mem_iff

theorem injective4 : Function.Injective a := by
  have ne : ∀ i j : ℕ, i < j → a i ≠ a j := by
    intro i j lt e
    cases j with
    | zero => omega
    | succ j =>
      have h := (memPrefix start4 step4 j _).mpr ⟨i,Nat.le_of_lt_succ lt,e⟩
      unfold a at h
      rw [term start4 step4] at h
      obtain ⟨hs,hp⟩ := bounds start4 step4 (by decide) j
      exact (fresh hs hp).2.1 h
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => ne _ _ h e.symm) (le_of_not_gt fun h => ne _ _ h e)

theorem equivalent :
    (type_of% @OMA.S_oeis_a253897.main) ↔ (type_of% @OMA.S_oeis_a252984.main) := by
  constructor
  · intro h
    refine ⟨injective4,fun x hx => (rangeEq x).mp ?_⟩
    change x ∈ Set.range value
    rw [h.2]
    exact hx
  · intro h
    refine ⟨injective,Set.ext fun x => ?_⟩
    change (∃ i, value i = x) ↔ 0 < x
    refine ⟨?_,fun hx => (rangeEq x).mpr (h.2 x hx)⟩
    rintro ⟨i,rfl⟩
    cases i with
    | zero => decide +kernel
    | succ i =>
      unfold value
      rw [term start3 step3]
      obtain ⟨hs,hp⟩ := bounds start3 step3 le_rfl i
      exact (fresh hs hp).1

#print axioms equivalent
#print axioms tail
end CommonRestart
