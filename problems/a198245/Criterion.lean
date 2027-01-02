import Local

/-! Exact squarefree criterion and descent from arbitrary powers to the radical. -/
namespace Vandiver
open Finset

def Covered (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Good p ∨ ∃ q ∈ s.erase p, Edge p q

theorem necessary {n : ℕ} (hn : Odd n) (large : ∀ p ∈ n.primeFactors, 3 < p)
    (hz : quarter n = 0) : Covered n.primeFactors := by
  intro p h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
  apply (local_test hp (large p h) hn d).mp
  rw [hz, map_zero]

private theorem sufficient {n : ℕ} (hn : Odd n) (large : ∀ p ∈ n.primeFactors, 3 < p)
    (hs : ∏ p ∈ n.primeFactors, p = n) : quarter n = 0 ↔ Covered n.primeFactors := by
  refine ⟨necessary hn large, fun hc => ?_⟩
  let : NeZero n := ⟨by have := Nat.odd_iff.mp hn; omega⟩
  by_contra hne
  have hnz : (quarter n).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have sub : n.primeFactors ⊆ (quarter n).val.primeFactors := by
    intro p h
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
    have r := (local_test hp (large p h) hn d).mpr (hc p h)
    have z : ((quarter n).val : ZMod p) = 0 := by
      rw [← map_natCast (ZMod.castHom d (ZMod p)), ZMod.natCast_zmod_val, r]
    exact Nat.mem_primeFactors.mpr ⟨hp,(ZMod.natCast_eq_zero_iff _ _).mp z,hnz⟩
  have div := (Nat.prod_primeFactors_dvd_iff hnz).mpr sub
  rw [hs] at div
  exact (ZMod.val_lt _).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) div)

theorem squarefree {n : ℕ} (hn : Odd n) (large : ∀ p ∈ n.primeFactors, 3 < p)
    (hs : Squarefree n) : quarter n = 0 ↔ Covered n.primeFactors :=
  sufficient hn large (Nat.prod_primeFactors_of_squarefree hs)

theorem on_set {s : Finset ℕ} (pr : ∀ p ∈ s, Nat.Prime p ∧ 3 < p) :
    quarter (∏ p ∈ s, p) = 0 ↔ Covered s := by
  have hpr : ∀ p ∈ s, Nat.Prime p := fun p h => (pr p h).1
  have ho : Odd (∏ p ∈ s, p) :=
    Finset.prod_induction (fun p : ℕ => p) (fun x : ℕ => Odd x) (fun _ _ h g => h.mul g)
      odd_one (fun p h => (hpr p h).odd_of_ne_two (by have := (pr p h).2; omega))
  have hs : (∏ p ∈ Nat.primeFactors (∏ q ∈ s, q), p) = (∏ q ∈ s, q) := by
    rw [Nat.primeFactors_prod hpr]
  rw [sufficient ho _ hs, Nat.primeFactors_prod hpr]
  rw [Nat.primeFactors_prod hpr]
  exact fun p h => (pr p h).2

theorem radical {n : ℕ} (hn : Odd n) (large : ∀ p ∈ n.primeFactors, 3 < p)
    (hz : quarter n = 0) : quarter (∏ p ∈ n.primeFactors, p) = 0 :=
  (on_set fun p h => ⟨(Nat.mem_primeFactors.mp h).1,large p h⟩).mpr (necessary hn large hz)

#print axioms Vandiver.squarefree
#print axioms Vandiver.radical
end Vandiver
