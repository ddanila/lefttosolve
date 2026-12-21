import Transition

/-! A rank on ordered pairs suffices even for nonperiodic infinite words.
Indices of live words run backwards. Ranks increase in chronological order. -/
namespace Cycles263
open Overlap263 Transition263 Filter Finset Joint263

def Ranked (K : ℕ) (rank : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → a ≤ K → 0 < b → b ≤ K → 0 < c → c ≤ K →
    Allowed a b c → a = b ∧ b = c ∨ rank a b < rank b c

theorem stabilize (x : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
    (step : ∀ i, x (i+2) = x (i+1) ∧ x (i+1) = x i ∨
      rank (x (i+2)) (x (i+1)) < rank (x (i+1)) (x i)) :
    ∃ m, ∀ j, x (m+j) = x m := by
  classical
  let f (i : ℕ) := rank (x (i+1)) (x i)
  have ex : ∃ k, ∃ i, f i = k := ⟨_,0,rfl⟩
  obtain ⟨m,hm⟩ := Nat.find_spec ex
  have min (i : ℕ) : f m ≤ f i := hm.le.trans (Nat.find_min' ex ⟨i,rfl⟩)
  refine ⟨m,?_⟩
  suffices ∀ j, x (m+j) = x m ∧ f (m+j) = f m from fun j => (this j).1
  intro j
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rcases step (m+j) with h | h
    · rw [← Nat.add_assoc]
      refine ⟨h.2.trans ih.1,?_⟩
      calc
        f (m+j+1) = f (m+j) := by
          change rank (x (m+j+2)) (x (m+j+1)) = rank (x (m+j+1)) (x (m+j))
          rw [h.1,h.2]
        _ = f m := ih.2
    exact ((ih.2.le.trans (min (m+j+1))).not_gt h).elim

theorem finiteExclusion {K J : ℕ} (rank : ℕ → ℕ → ℕ) (proof : Ranked K rank)
    (bound : J < (K+1)^2) (R : ℕ) : ∃ n, ∀ w, ¬ Live J R w n := by
  apply Overlap263.finiteExclusion
  intro w live
  obtain ⟨s,sp,x,hx⟩ := normalize live
  have small (i : ℕ) : x i ≤ K := by
    by_contra! h
    exact bound.not_ge ((Nat.pow_le_pow_left h 2).trans (hx i).2.1)
  obtain ⟨m,flat⟩ := stabilize x rank (fun i =>
    proof _ _ _ (hx (i+2)).1 (small _) (hx (i+1)).1 (small _) (hx i).1 (small _)
      (overlap live sp (hx (i+2)).2.2 (hx (i+1)).2.2 (hx i).2.2))
  apply (live (m+R)).2.2.2 m le_rfl
  intro j _
  rw [← (hx (m+j)).2.2,← (hx m).2.2,flat]

/-- Kernel-checkable table on bounded roots. -/
def Table (K : ℕ) (rank : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b c : Fin K,
    let i := a.val+1
    let j := b.val+1
    let k := c.val+1
    i = j ∧ j = k ∨ rank i j < rank j k ∨
      (¬ IsSquare (j^4 + 4*(i^2+j^2)*(j*k)) ∧
       ¬ IsSquare ((j:ℤ)^4 - 4*((i:ℤ)^2+j^2)*(j*k)))

theorem ofTable {K : ℕ} {rank : ℕ → ℕ → ℕ} (checked : Table K rank) : Ranked K rank := by
  intro a b c ap ak bp bk cp ck ok
  have t := checked ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ ⟨c-1,by omega⟩
  simp only [Nat.sub_add_cancel ap,Nat.sub_add_cancel bp,Nat.sub_add_cancel cp] at t
  exact t.imp_right fun h => h.resolve_right (fun no => ok.elim no.1 no.2)

/-- Generated with cycles.ranking(24). Each digit stores one pair rank. -/
def rows : List ℕ := [124663533128303475855398413298336800, 41579058568415432781817256918155264, 3803067857563443269783487776768, 83076753451627606835287506200560642, 1307264682665989254992311092257, 290768624387435357055081660414951424, 2535301200640926243731575668736, 83076749813968671520416783319173186, 162462299071399649884438571024549, 41538374868354178927998682043285568, 0, 1267650600228661748160442402816, 0, 36893488147419103232, 41538374868280982211485405523478528, 2535301238237696510059361667138, 0, 40604781497307495638055604519232, 0, 1267650600229418351798330098688, 8873554201597605810476922437632, 0, 0, 124615124604835863084736310014906368]

def score (i j : ℕ) : ℕ := rows[i-1]?.getD 0 / 32^(j-1) % 32

set_option maxHeartbeats 3000000 in
theorem checked : Table 24 score := by
  unfold Table
  decide +kernel

theorem constantRuns {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    {J : ℕ} (bound : J ≤ 624) (R : ℕ) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, u m+C ≤ u n →
      (∀ j, m ≤ j → j < n → u (j+1) ≤ u j+J) → Constant u g J R m n := by
  obtain ⟨_,ban⟩ := finiteExclusion score (ofTable checked) (J := J) (by omega) R
  exact Overlap263.constantRuns h ban

theorem alternative {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    {J L a : ℕ} (bound : J ≤ 624) (S : Finset ℕ) (good : ∀ p ∈ S, Merger263.Good p L)
    (gt : ∀ p ∈ S, J < p) (ap : 0 < a) :
    (∀ T : ℕ, ∃ j ≥ T+L+1, (∏ p ∈ S, p)^a ∣ u j ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1) ∨
    ¬ Summable (JumpMass263.mass u J) := by
  apply (JumpMass263.alternative h S good gt ap).resolve_left
  rintro ⟨w,live⟩
  obtain ⟨n,ban⟩ := finiteExclusion score (ofTable checked) (J := J) (by omega) (L+1+(∏ p ∈ S, p)^a)
  exact ban w (live n)

#print axioms stabilize
#print axioms finiteExclusion
#print axioms checked
#print axioms constantRuns
#print axioms alternative
end Cycles263
