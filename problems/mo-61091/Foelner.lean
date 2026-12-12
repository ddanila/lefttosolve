import OMAStatements.S_mo_61091

open OMA.S_mo_61091
open scoped NNReal

namespace MO61091

/-- Finite right translates of a common test set fit in a set with
arbitrarily small relative enlargement. -/
def RightFoelner (G : Type) [Group G] : Prop :=
  ∀ A : Finset G, ∀ δ : ℝ≥0, 0 < δ →
    ∃ S T : Finset G, S.Nonempty ∧
      (∀ s ∈ S, ∀ x ∈ A, s * x ∈ T) ∧
      (T.card : ENNReal) ≤ (S.card : ENNReal) * (1 + δ)

theorem l1_le_t1_of_rightFoelner {G : Type} [Group G] (hG : RightFoelner G)
    (f : G → ℂ) : (∑' x : G, (‖f x‖₊ : ENNReal)) ≤ t1Norm G f := by
  classical
  unfold t1Norm
  apply le_sInf
  rintro _ ⟨a, b, hab, rfl⟩
  let R : ENNReal := ⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)
  let C : ENNReal := ⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)
  change _ ≤ R + C
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hcost
  have hC : C < ⊤ := (le_add_self : C ≤ R + C).trans_lt hcost
  let δ : ℝ≥0 := ε / (C.toNNReal + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : (↑δ : ENNReal) * C ≤ ε := by
    rw [← ENNReal.coe_toNNReal hC.ne, ← ENNReal.coe_mul]
    apply ENNReal.coe_le_coe.mpr
    dsimp [δ]
    calc
      _ ≤ (ε / (C.toNNReal + 1)) * (C.toNNReal + 1) := by gcongr; exact le_self_add
      _ = ε := div_mul_cancel₀ _ (by positivity)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro A
  obtain ⟨S, T, hS, hST, hcard⟩ := hG A δ hδ
  let W : ENNReal := ∑ x ∈ A, (‖f x‖₊ : ENNReal)
  have hmajor (s : G) (hs : s ∈ S) : W ≤
      ∑ t ∈ T, ((‖a s t‖₊ : ENNReal) + (‖b s t‖₊ : ENNReal)) := by
    let e := (Equiv.mulLeft s).toEmbedding
    have hmap : A.map e ⊆ T := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ht
      exact hST s hs x hx
    apply le_trans _ (Finset.sum_le_sum_of_subset hmap)
    rw [Finset.sum_map]
    apply Finset.sum_le_sum
    intro x _
    change (‖f x‖₊ : ENNReal) ≤ (‖a s (s * x)‖₊ : ENNReal) + (‖b s (s * x)‖₊ : ENNReal)
    rw [← ENNReal.coe_add]
    have heq : f x = a s (s * x) + b s (s * x) := by simpa using hab s (s * x)
    rw [heq]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  have hrow (s : G) : (∑ t ∈ T, (‖a s t‖₊ : ENNReal)) ≤ R :=
    (ENNReal.sum_le_tsum T).trans (le_iSup (fun s : G => ∑' t : G, (‖a s t‖₊ : ENNReal)) s)
  have hcol (t : G) : (∑ s ∈ S, (‖b s t‖₊ : ENNReal)) ≤ C :=
    (ENNReal.sum_le_tsum S).trans (le_iSup (fun t : G => ∑' s : G, (‖b s t‖₊ : ENNReal)) t)
  have hrect : (S.card : ENNReal) * W ≤ (S.card : ENNReal) * R + (T.card : ENNReal) * C := by
    have hleft := Finset.sum_le_sum hmajor
    simp only [Finset.sum_add_distrib] at hleft
    rw [Finset.sum_comm (s := S) (t := T) (f := fun s t => (‖b s t‖₊ : ENNReal))] at hleft
    have hright := add_le_add (Finset.sum_le_sum fun s (_ : s ∈ S) => hrow s)
      (Finset.sum_le_sum fun t (_ : t ∈ T) => hcol t)
    simpa only [Finset.sum_const, nsmul_eq_mul] using hleft.trans hright
  have hS0 : (S.card : ENNReal) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  apply (ENNReal.mul_le_mul_iff_right hS0 (ENNReal.natCast_ne_top _)).mp
  calc
    _ ≤ (S.card : ENNReal) * R + (T.card : ENNReal) * C := hrect
    _ ≤ (S.card : ENNReal) * R + ((S.card : ENNReal) * (1 + δ)) * C := by gcongr
    _ = (S.card : ENNReal) * (R + C + (↑δ : ENNReal) * C) := by
      simp only [mul_add, add_mul, one_mul, mul_assoc, add_assoc]
    _ ≤ _ := by gcongr

theorem square_sum_finite_of_rightFoelner {G : Type} [Group G] (hG : RightFoelner G)
    (f : G → ℂ) (hf : t1Norm G f < ⊤) :
    (∑' x : G, (‖f x‖₊ : ENNReal) ^ 2) < ⊤ := by
  let v : G → ENNReal := fun x => ‖f x‖₊
  let L : ENNReal := ∑' x, v x
  have hL : L < ⊤ := (l1_le_t1_of_rightFoelner hG f).trans_lt hf
  change (∑' x, v x ^ 2) < ⊤
  calc
    _ ≤ ∑' x, L * v x := ENNReal.tsum_le_tsum fun x => by
      rw [pow_two]
      gcongr
      exact ENNReal.le_tsum x
    _ = L * L := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top hL hL

end MO61091
