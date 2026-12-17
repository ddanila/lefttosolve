import OMAStatements.S_oeis_a261177
import Moments

namespace Delacorte
open OMA.S_oeis_a261177

abbrev Grid (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def center (i : Fin n) : ℤ := 2 * (i.val : ℤ) - (n - 1 : ℤ)

def octant (p : Grid n) : Prop := 0 ≤ center p.1 ∧ center p.1 ≤ center p.2

def distSq (p q : Grid n) : ℤ :=
  ((p.1.val : ℤ) - q.1.val)^2 + ((p.2.val : ℤ) - q.2.val)^2

private theorem turn (i : Fin n) :
    ∃ e : Equiv.Perm (Fin n), 0 ≤ center (e i) ∧
      ∀ a b, ((e a).val - ((e b).val : ℤ))^2 = (a.val - (b.val : ℤ))^2 := by
  by_cases h : 0 ≤ center i
  · exact ⟨Equiv.refl _,h,fun _ _ => rfl⟩
  refine ⟨Fin.revPerm,?_,?_⟩
  · change 0 ≤ center i.rev
    unfold center at *
    rw [Fin.val_rev]
    omega
  · intro a b
    change ((a.rev.val : ℤ) - b.rev.val)^2 = _
    rw [Fin.val_rev,Fin.val_rev]
    rw [show ((n - (a.val + 1) : ℕ) : ℤ) - (n - (b.val + 1) : ℕ) =
      -((a.val : ℤ) - b.val) by omega, neg_sq]

theorem orient (p : Grid n) :
    ∃ e : Equiv.Perm (Grid n), octant (e p) ∧ ∀ x y, distSq (e x) (e y) = distSq x y := by
  obtain ⟨a,ha,da⟩ := turn p.1
  obtain ⟨b,hb,db⟩ := turn p.2
  rcases le_total (center (a p.1)) (center (b p.2)) with h | h
  · refine ⟨a.prodCongr b,⟨ha,h⟩,fun x y => ?_⟩
    exact congrArg₂ (· + ·) (da x.1 y.1) (db x.2 y.2)
  · refine ⟨(a.prodCongr b).trans (Equiv.prodComm _ _),⟨hb,h⟩,fun x y => ?_⟩
    exact (congrArg₂ (· + ·) (db x.2 y.2) (da x.1 y.1)).trans (add_comm _ _)

theorem score_transport (e : Equiv.Perm (Grid n))
    (iso : ∀ x y, distSq (e x) (e y) = distSq x y) (b : Grid n → ℕ) :
    val n (fun p => b (e.symm p)) = val n b := by
  unfold val
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.symm_apply_apply]
  exact congrArg (fun z : ℤ => Nat.gcd (b p) (b q) * z.toNat) (iso p q)

def labels (σ : Equiv.Perm (Grid n)) (p : Grid n) : ℕ :=
  (finProdFinEquiv (σ p)).val + 1

/-- It suffices to check fillings with a specified label in the first octant. -/
theorem octant_bound (label : Fin (n*n)) (bound : ℕ)
    (test : ∀ σ : Equiv.Perm (Grid n), ∀ p, labels σ p = label.val + 1 →
      octant p → val n (labels σ) ≤ bound) (σ : Equiv.Perm (Grid n)) :
    val n (labels σ) ≤ bound := by
  let p := σ.symm (finProdFinEquiv.symm label)
  obtain ⟨e,h,iso⟩ := orient p
  rw [← score_transport e iso]
  apply test (e.symm.trans σ) (e p) _ h
  simp [labels,p,Nat.mod_add_div]

open Finset

def divisorScore (σ : Equiv.Perm (Grid n)) : ℤ :=
  ∑ d ∈ Icc 1 (n*n), (d.totient : ℤ) *
    (moment (univ.filter fun p => d ∣ labels σ p) (fun p => center p.1) +
     moment (univ.filter fun p => d ∣ labels σ p) (fun p => center p.2))

theorem exact_score (σ : Equiv.Perm (Grid n)) :
    4 * (val n (labels σ) : ℤ) = divisorScore σ := by
  apply centered_score (n*n) univ (labels σ) _
    (fun p => p.1.val) (fun p => p.2.val) ((n : ℤ) - 1)
  intro p _
  exact mem_Icc.mpr ⟨Nat.succ_pos _,(finProdFinEquiv (σ p)).isLt⟩

/-- To rule out an improvement it suffices to exclude the next multiple
of four on normalized boards. -/
theorem record_bound (label : Fin (n*n)) (record : ℕ)
    (test : ∀ σ : Equiv.Perm (Grid n), ∀ p, labels σ p = label.val + 1 →
      octant p → divisorScore σ < 4 * ((record : ℤ) + 1))
    (σ : Equiv.Perm (Grid n)) : val n (labels σ) ≤ record := by
  apply octant_bound label record _ σ
  intro τ p hp ho
  have h := test τ p hp ho
  rw [← exact_score] at h
  omega

-- First roots in seats.py, using one-based labels.
theorem seven (test : ∀ σ : Equiv.Perm (Grid 7), ∀ p, labels σ p = 9 →
    octant p → divisorScore σ < 228772) (σ : Equiv.Perm (Grid 7)) :
    val 7 (labels σ) ≤ 57192 :=
  record_bound ⟨8,by decide⟩ 57192 test σ

theorem eight (test : ∀ σ : Equiv.Perm (Grid 8), ∀ p, labels σ p = 12 →
    octant p → divisorScore σ < 550472) (σ : Equiv.Perm (Grid 8)) :
    val 8 (labels σ) ≤ 137617 :=
  record_bound ⟨11,by decide⟩ 137617 test σ

#print axioms seven
#print axioms eight
end Delacorte
