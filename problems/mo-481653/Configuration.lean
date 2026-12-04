import Mathlib
import MO481653.Pairings
import MO481653.CutBounds

namespace MO481653

open Finset Filter
open scoped Classical Topology

abbrev Stub {V : Type*} (d : V → ℕ) := Σ v, Fin (d v)

def PreservesCut {V : Type*} {d : V → ℕ} (p : Pairing (Stub d)) (S : Finset V) : Prop :=
  ∀ x, (p.val x).1 ∈ S ↔ x.1 ∈ S

private def stubCutEquiv {V : Type*} (d : V → ℕ) (Q : V → Prop) :
    {x : Stub d // Q x.1} ≃ (Σ v : {v // Q v}, Fin (d v.val)) where
  toFun x := ⟨⟨x.val.1, x.property⟩, x.val.2⟩
  invFun x := ⟨⟨x.1.val, x.2⟩, x.1.property⟩
  left_inv := by rintro ⟨⟨v, i⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨v, h⟩, i⟩; rfl

theorem stubCut_card {V : Type*} [Fintype V] (d : V → ℕ) (S : Finset V) :
    Fintype.card {x : Stub d // x.1 ∈ S} = ∑ v ∈ S, d v := by
  rw [Fintype.card_congr (stubCutEquiv d (· ∈ S)), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) d).symm

theorem preservesCut_fraction_le {V : Type*} [Fintype V] (d : V → ℕ)
    (he : ∀ v, Even (d v)) (hd : ∀ v, 4 ≤ d v) (S : Finset V) :
    (Nat.card {p : Pairing (Stub d) // PreservesCut p S} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) ≤
      ((Fintype.card V).choose S.card : ℝ)⁻¹ ^ 2 := by
  choose e heq using he
  let a := ∑ v ∈ S, e v
  let b := ∑ v ∈ Sᶜ, e v
  have ha : Nat.card {x : Stub d // x.1 ∈ S} = 2 * a := by
    rw [Nat.card_eq_fintype_card, stubCut_card]
    simp_rw [heq, ← two_mul]
    exact (mul_sum S e 2).symm
  have hb : Nat.card {x : Stub d // ¬ x.1 ∈ S} = 2 * b := by
    rw [Nat.card_eq_fintype_card]
    have h := stubCut_card d (Sᶜ)
    simp only [mem_compl] at h
    rw [h]
    simp_rw [heq, ← two_mul]
    exact (mul_sum Sᶜ e 2).symm
  have ha' : 2 * S.card ≤ a := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    have hv := hd v
    rw [heq] at hv
    omega
  have hb' : 2 * Sᶜ.card ≤ b := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    have hv := hd v
    rw [heq] at hv
    omega
  have hcard : S.card + Sᶜ.card = Fintype.card V := by simp
  change (Nat.card {p : Pairing (Stub d) // ∀ x, (p.val x).1 ∈ S ↔ x.1 ∈ S} : ℝ) / _ ≤ _
  rw [cutPairing_ratio (fun x : Stub d => x.1 ∈ S) ha hb, inv_pow, ← hcard]
  exact cut_ratio_le ha' hb'

noncomputable local instance pairingFintype {α : Type*} [Fintype α] : Fintype (Pairing α) := by
  unfold Pairing
  infer_instance

def pairingGraph {V : Type*} {d : V → ℕ} (p : Pairing (Stub d)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x, x.1 = u ∧ (p.val x).1 = v
  symm := ⟨by
    rintro u v ⟨hne, x, hx, hp⟩
    exact ⟨hne.symm, p.val x, hp, by rw [p.property.1 x, hx]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem exists_small_preserved_cut {V : Type*} [Fintype V] {d : V → ℕ}
    (p : Pairing (Stub d)) (h : ¬ (pairingGraph p).Preconnected) :
    ∃ S : Finset V, S.card ∈ Icc 1 (Fintype.card V / 2) ∧ PreservesCut p S := by
  change ¬∀ u v, (pairingGraph p).Reachable u v at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  let G := pairingGraph p
  let S : Finset V := univ.filter (G.Reachable u)
  have hu : u ∈ S := by simp [S]
  have hv : v ∈ Sᶜ := by simpa [S, G] using huv
  have hc : S.card + Sᶜ.card = Fintype.card V := by simp
  have hs : PreservesCut p S := by
    intro x
    simp only [S, mem_filter, mem_univ, true_and]
    by_cases hx : x.1 = (p.val x).1
    · rw [hx]
    · have ha : G.Adj x.1 (p.val x).1 := ⟨hx, x, rfl, rfl⟩
      exact ⟨fun h => h.trans ha.symm.reachable, fun h => h.trans ha.reachable⟩
  by_cases hn : S.card ≤ Fintype.card V / 2
  · exact ⟨S, mem_Icc.mpr ⟨card_pos.mpr ⟨u, hu⟩, hn⟩, hs⟩
  · refine ⟨Sᶜ, mem_Icc.mpr ⟨card_pos.mpr ⟨v, hv⟩, by omega⟩, ?_⟩
    intro x
    simpa only [mem_compl] using not_congr (hs x)

private abbrev CutSize (V : Type*) [Fintype V] := ↥(Icc 1 (Fintype.card V / 2))

private abbrev CutOfSize (V : Type*) [Fintype V] (k : CutSize V) :=
  ↥(powersetCard k.val (univ : Finset V))

theorem disconnectedPairing_fraction_le {V : Type*} [Fintype V] (d : V → ℕ)
    (he : ∀ v, Even (d v)) (hd : ∀ v, 4 ≤ d v) :
    (Nat.card {p : Pairing (Stub d) // ¬ (pairingGraph p).Preconnected} : ℝ) /
        (Nat.card (Pairing (Stub d)) : ℝ) ≤ cutUnionBound (Fintype.card V) := by
  let P := Pairing (Stub d)
  let Bad := {p : P // ¬ (pairingGraph p).Preconnected}
  let Cases := Σ k : CutSize V, Σ S : CutOfSize V k, {p : P // PreservesCut p S.val}
  have hw (p : Bad) : ∃ S : Finset V, S.card ∈ Icc 1 (Fintype.card V / 2) ∧
      PreservesCut p.val S := exists_small_preserved_cut p.val p.property
  choose S hS hpres using hw
  let f (p : Bad) : Cases :=
    ⟨⟨(S p).card, hS p⟩, ⟨S p, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, ⟨p.val, hpres p⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun z : Cases => z.2.2.val) hpq)
  have hc : Nat.card Bad ≤ Nat.card Cases := Nat.card_le_card_of_injective f hf
  have hcount : (Nat.card Cases : ℝ) =
      ∑ k : CutSize V, ∑ S : CutOfSize V k, (Nat.card {p : P // PreservesCut p S.val} : ℝ) := by
    simp only [Cases, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  have hP : (0 : ℝ) ≤ Nat.card P := by positivity
  change (Nat.card Bad : ℝ) / (Nat.card P : ℝ) ≤ _
  calc
    _ ≤ (Nat.card Cases : ℝ) / (Nat.card P : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) hP
    _ = ∑ k : CutSize V, ∑ S : CutOfSize V k,
        (Nat.card {p : P // PreservesCut p S.val} : ℝ) / (Nat.card P : ℝ) := by
      rw [hcount]
      simp_rw [sum_div]
    _ ≤ ∑ k : CutSize V, ∑ _S : CutOfSize V k,
        ((Fintype.card V).choose k.val : ℝ)⁻¹ ^ 2 := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro S _
      have hSk := (mem_powersetCard.mp S.property).2
      simpa only [hSk] using preservesCut_fraction_le d he hd S.val
    _ = ∑ k : CutSize V, ((Fintype.card V).choose k.val : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro k _
      have hk : 0 < ((Fintype.card V).choose k.val : ℝ) := by
        exact_mod_cast Nat.choose_pos ((mem_Icc.mp k.property).2.trans (Nat.div_le_self _ _))
      rw [sum_const, nsmul_eq_mul]
      simp only [CutOfSize, Fintype.card_coe, card_powersetCard, card_univ]
      field_simp
    _ = _ := by
      unfold cutUnionBound
      exact sum_coe_sort (Icc 1 (Fintype.card V / 2))
        (fun k : ℕ => ((Fintype.card V).choose k : ℝ)⁻¹)


def profileStubDegree (m : ℕ) (v : Fin (2 * m)) : ℕ :=
  if v.val < m then 6 else 4

noncomputable def disconnectedProfilePairingFraction (m : ℕ) : ℝ :=
  (Nat.card {p : Pairing (Stub (profileStubDegree m)) // ¬ (pairingGraph p).Preconnected} : ℝ) /
    (Nat.card (Pairing (Stub (profileStubDegree m))) : ℝ)

theorem disconnectedProfilePairingFraction_tendsto :
    Tendsto disconnectedProfilePairingFraction atTop (𝓝 0) := by
  have hscale : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m; omega) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cutUnionBound_tendsto.comp hscale) (fun _ => by unfold disconnectedProfilePairingFraction; positivity) ?_
  intro m
  have he (v : Fin (2 * m)) : Even (profileStubDegree m v) := by
    unfold profileStubDegree
    split <;> decide
  have hd (v : Fin (2 * m)) : 4 ≤ profileStubDegree m v := by
    unfold profileStubDegree
    split <;> decide
  simpa only [Function.comp_apply, Fintype.card_fin, disconnectedProfilePairingFraction] using
    disconnectedPairing_fraction_le (profileStubDegree m) he hd

end MO481653
