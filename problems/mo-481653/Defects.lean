import Mathlib
import MO481653.SimplePairings

namespace MO481653

open Finset
open scoped Classical

variable {V : Type*} (d : V → ℕ)

abbrev LoopWitness := Σ x : Stub d, {i : Fin (d x.1) // i ≠ x.2}

abbrev ParallelWitness :=
  {z : LoopWitness d × LoopWitness d // z.1.1.1 ≠ z.2.1.1}

def LoopOccurs (p : Pairing (Stub d)) (w : LoopWitness d) : Prop :=
  p.val w.1 = ⟨w.1.1, w.2.val⟩

def ParallelOccurs (p : Pairing (Stub d)) (w : ParallelWitness d) : Prop :=
  p.val w.val.1.1 = w.val.2.1 ∧
  p.val ⟨w.val.1.1.1, w.val.1.2.val⟩ = ⟨w.val.2.1.1, w.val.2.2.val⟩

private theorem loop_partner_ne (w : LoopWitness d) : w.1 ≠ (⟨w.1.1, w.2.val⟩ : Stub d) := by
  rintro h
  exact w.2.property.symm (Sigma.mk.inj_iff.mp h).2.eq

theorem loopWitness_fraction {V : Type*} [Fintype V] (d : V → ℕ) {n : ℕ}
    (hn : Fintype.card (Stub d) = 2 * (n + 1)) (w : LoopWitness d) :
    (Nat.card {p : Pairing (Stub d) // LoopOccurs d p w} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ :=
  pairing_fraction_of_partner (loop_partner_ne d w) hn

theorem parallelWitness_fraction {V : Type*} [Fintype V] (d : V → ℕ) {n : ℕ}
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) (w : ParallelWitness d) :
    (Nat.card {p : Pairing (Stub d) // ParallelOccurs d p w} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  have hc := w.property
  apply pairing_fraction_of_two_partners
    (x := w.val.1.1) (y := w.val.2.1)
    (z := ⟨w.val.1.1.1, w.val.1.2.val⟩) (w := ⟨w.val.2.1.1, w.val.2.2.val⟩) _ _ _ _ _ _ hn
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh
  · exact loop_partner_ne d w.val.1
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh.symm
  · exact loop_partner_ne d w.val.2
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh

variable [Fintype V]

theorem loopWitness_card_le {D : ℕ} (h : ∀ v, d v ≤ D) :
    Fintype.card (LoopWitness d) ≤ Fintype.card (Stub d) * D := by
  rw [Fintype.card_sigma, ← Finset.card_univ, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro x _
  refine (Fintype.card_le_of_injective _ Subtype.val_injective).trans ?_
  simpa only [Fintype.card_fin] using h x.1

theorem parallelWitness_card_le {D : ℕ} (h : ∀ v, d v ≤ D) :
    Fintype.card (ParallelWitness d) ≤ (Fintype.card (Stub d) * D) ^ 2 := by
  calc
    _ ≤ Fintype.card (LoopWitness d × LoopWitness d) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    _ ≤ _ := by
      rw [Fintype.card_prod, ← sq]
      gcongr
      exact loopWitness_card_le d h

noncomputable local instance pairingFintype'' {α : Type*} [Fintype α] : Fintype (Pairing α) := by
  unfold Pairing
  infer_instance

private noncomputable def averageWitnesses {α W : Type*} [Fintype α] [Fintype W] (R : α → W → Prop) : ℝ :=
  (∑ p : α, ((univ.filter (R p)).card : ℝ)) / (Nat.card α : ℝ)

private theorem averageWitnesses_eq_sum {α W : Type*} [Fintype α] [Fintype W] (R : α → W → Prop) :
    averageWitnesses R =
      ∑ w : W, (Nat.card {p : α // R p w} : ℝ) / (Nat.card α : ℝ) := by
  unfold averageWitnesses
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, sum_div]

theorem averageLoops_le {D n : ℕ} (h : ∀ v, d v ≤ D)
    (hn : Fintype.card (Stub d) = 2 * (n + 1)) :
    averageWitnesses (LoopOccurs d) ≤ 2 * (D : ℝ) := by
  rw [averageWitnesses_eq_sum]
  simp_rw [loopWitness_fraction d hn]
  rw [sum_const, nsmul_eq_mul, card_univ]
  have hc := loopWitness_card_le d h
  rw [hn] at hc
  have hc' : (Fintype.card (LoopWitness d) : ℝ) ≤ (2 * ((n : ℝ) + 1)) * D := by
    exact_mod_cast hc
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem averageParallel_le {D n : ℕ} (h : ∀ v, d v ≤ D)
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) :
    averageWitnesses (ParallelOccurs d) ≤ 6 * (D : ℝ) ^ 2 := by
  rw [averageWitnesses_eq_sum]
  simp_rw [parallelWitness_fraction d hn]
  rw [sum_const, nsmul_eq_mul, card_univ]
  have hc := parallelWitness_card_le d h
  rw [hn] at hc
  have hc' : (Fintype.card (ParallelWitness d) : ℝ) ≤ ((2 * ((n : ℝ) + 2)) * D) ^ 2 := by
    exact_mod_cast hc
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  have hpoly : (2 * ((n : ℝ) + 2)) ^ 2 ≤ 6 * ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1)) := by
    nlinarith [show (0 : ℝ) ≤ n by positivity, sq_nonneg (n : ℝ)]
  calc
    _ ≤ _ := hc'
    _ = (2 * ((n : ℝ) + 2)) ^ 2 * (D : ℝ) ^ 2 := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (D : ℝ))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

noncomputable def defectWitnessCount (d : V → ℕ) (p : Pairing (Stub d)) : ℕ :=
  (univ.filter (LoopOccurs d p)).card + (univ.filter (ParallelOccurs d p)).card

theorem defectWitnessCount_eq_zero_iff (p : Pairing (Stub d)) :
    defectWitnessCount d p = 0 ↔ SimplePairing p := by
  unfold defectWitnessCount
  rw [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hl, hp⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨v, i⟩ h
      obtain ⟨u, j, hj⟩ : ∃ (u : V) (j : Fin (d u)), p.val ⟨v, i⟩ = ⟨u, j⟩ :=
        ⟨_, _, (Sigma.eta _).symm⟩
      rw [hj] at h
      change u = v at h
      subst u
      have hji : j ≠ i := fun he => p.property.2 ⟨v, i⟩ (hj.trans (by rw [he]))
      exact hl (x := ⟨⟨v, i⟩, j, hji⟩) hj
    · intro v i j hij
      by_contra hne
      obtain ⟨a, k, hk⟩ : ∃ (a : V) (k : Fin (d a)), p.val ⟨v, i⟩ = ⟨a, k⟩ :=
        ⟨_, _, (Sigma.eta _).symm⟩
      obtain ⟨b, l, hl'⟩ : ∃ (b : V) (l : Fin (d b)), p.val ⟨v, j⟩ = ⟨b, l⟩ :=
        ⟨_, _, (Sigma.eta _).symm⟩
      dsimp only at hij
      rw [hk, hl'] at hij
      change a = b at hij
      subst b
      have hkl : l ≠ k := fun he => hne
        ((Sigma.mk.inj_iff.mp (p.val.injective (hk.trans (by rw [he] at hl'; exact hl'.symm)))).2.eq)
      have hva : v ≠ a := by
        intro he
        subst a
        have hki : k ≠ i := fun hki => p.property.2 ⟨v, i⟩ (hk.trans (by rw [hki]))
        exact hl (x := ⟨⟨v, i⟩, k, hki⟩) hk
      exact hp (x := ⟨⟨⟨⟨v, i⟩, j, fun h => hne h.symm⟩, ⟨⟨a, k⟩, l, hkl⟩⟩, hva⟩) ⟨hk, hl'⟩
  · rintro ⟨hl, hp⟩
    constructor
    · intro w hw
      change p.val w.1 = (⟨w.1.1, w.2.val⟩ : Stub d) at hw
      have hh := congrArg (fun z : Stub d => z.1) hw
      exact hl w.1 hh
    · rintro ⟨⟨⟨⟨v, i⟩, j, hj⟩, ⟨⟨u, k⟩, l, _⟩⟩, _⟩ ⟨h₁, h₂⟩
      have he : (p.val ⟨v, i⟩).1 = (p.val ⟨v, j⟩).1 := by rw [h₁, h₂]
      exact hj (hp v he).symm

theorem averageDefectWitnessCount_le {D n : ℕ} (h : ∀ v, d v ≤ D)
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) :
    (∑ p : Pairing (Stub d), (defectWitnessCount d p : ℝ)) / (Nat.card (Pairing (Stub d)) : ℝ) ≤
      2 * (D : ℝ) + 6 * (D : ℝ) ^ 2 := by
  have h₁ := averageLoops_le d h (n := n + 1) (by simpa [Nat.add_assoc] using hn)
  have h₂ := averageParallel_le d h hn
  simpa only [defectWitnessCount, Nat.cast_add, Finset.sum_add_distrib, add_div, averageWitnesses]
    using add_le_add h₁ h₂

private theorem bounded_fraction_of_average_le {P : Type*} [Fintype P]
    (f : P → ℕ) {K : ℕ} (hP : 0 < (Nat.card P : ℝ))
    (havg : (∑ p : P, (f p : ℝ)) / (Nat.card P : ℝ) ≤ K) :
    (1 / 2 : ℝ) ≤ (Nat.card {p : P // f p ≤ 2 * K} : ℝ) / (Nat.card P : ℝ) := by
  classical
  have hsum : (∑ p : P, (f p : ℝ)) ≤ K * (Nat.card P : ℝ) :=
    (div_le_iff₀ hP).mp havg
  let s : Finset P := univ.filter (fun p => 2 * K < f p)
  have hlow : (∑ p ∈ s, (f p : ℝ)) ≤ ∑ p : P, (f p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hhigh : (s.card : ℝ) * (2 * (K : ℝ) + 1) ≤ ∑ p ∈ s, (f p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact_mod_cast (show 2 * K + 1 ≤ f p by omega)
  have hcompl : Nat.card {p : P // f p ≤ 2 * K} + s.card = Nat.card P := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype (fun p => f p ≤ 2 * K)]
    have he : sᶜ = univ.filter (fun p : P => f p ≤ 2 * K) := by
      ext p
      simp [s]
    rw [← he]
    simp
  have hc : (Nat.card {p : P // f p ≤ 2 * K} : ℝ) + s.card = (Nat.card P : ℝ) := by
    exact_mod_cast hcompl
  apply (le_div_iff₀ hP).mpr
  have hh := (hhigh.trans (hlow.trans hsum))
  have hs : (s.card : ℝ) ≤ (Nat.card P : ℝ) / 2 := by
    by_contra! hbad
    have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
    have hlt := mul_lt_mul_of_pos_right hbad hpos
    nlinarith
  linarith

theorem boundedDefectWitness_fraction {n : ℕ} (h : ∀ v, d v ≤ 6)
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) :
    (1 / 2 : ℝ) ≤
      (Nat.card {p : Pairing (Stub d) // defectWitnessCount d p ≤ 456} : ℝ) /
        (Nat.card (Pairing (Stub d)) : ℝ) := by
  have hP : (0 : ℝ) < Nat.card (Pairing (Stub d)) := by
    rw [pairing_card_real hn]
    positivity
  apply bounded_fraction_of_average_le (defectWitnessCount d) (K := 228) hP
  convert averageDefectWitnessCount_le d h hn using 1
  norm_num

theorem profile_boundedDefectWitness_fraction {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℝ) ≤
      (Nat.card {p : Pairing (Stub (profileStubDegree m)) //
        defectWitnessCount (profileStubDegree m) p ≤ 456} : ℝ) /
        (Nat.card (Pairing (Stub (profileStubDegree m))) : ℝ) := by
  have hd (x : Fin (2 * m)) : profileStubDegree m x ≤ 6 := by
    unfold profileStubDegree
    split <;> decide
  apply boundedDefectWitness_fraction (profileStubDegree m) hd (n := 5 * m - 2)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ x : Fin (2 * m), if x.val < m then 6 else 4) = _
  have hsum : (∑ x : Fin (2 * m), if x.val < m then 6 else 4) = 10 * m := by
    rw [two_mul, Fin.sum_univ_add]
    have hi (i : Fin m) : ¬ m + i.val < m := by omega
    simp [Fin.castAdd, Fin.natAdd, hi]
    omega
  rw [hsum]
  omega

end MO481653
