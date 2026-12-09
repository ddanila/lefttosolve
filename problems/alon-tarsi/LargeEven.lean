import Mathlib

open scoped BigOperators

namespace OMA.AlonTarsi

/-- An outcome with positive weight meets both the average size bound and
every constraint whose minimum already equals its average bound. -/
theorem select_tight_weighted_outcome {I C : Type*} [Fintype I]
    (weight cost : I → ℚ) (load : C → I → ℚ) (budget : ℚ)
    (positive : ∀ i, 0 < weight i) (normal : ∑ i, weight i = 1)
    (size : ∑ i, weight i * cost i ≤ budget)
    (lower : ∀ c i, 1 ≤ load c i)
    (upper : ∀ c, ∑ i, weight i * load c i ≤ 1) :
    ∃ i, cost i ≤ budget ∧ ∀ c, load c i = 1 := by
  classical
  have tight (c : C) (i : I) : load c i = 1 := by
    have nonneg (j : I) : 0 ≤ weight j * (load c j - 1) :=
      mul_nonneg (positive j).le (sub_nonneg.mpr (lower c j))
    have ht : ∑ j, weight j * (load c j - 1) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun j _ => nonneg j)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, normal]
      exact sub_nonpos.mpr (upper c)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).mp ht i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (positive i).ne')
  suffices h : ∃ i, cost i ≤ budget by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi, fun c => tight c i⟩
  by_contra! h
  have nonempty : (Finset.univ : Finset I).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at normal
    norm_num at normal
  have hlt : ∑ i, weight i * budget < ∑ i, weight i * cost i :=
    Finset.sum_lt_sum_of_nonempty nonempty
      (fun i _ => mul_lt_mul_of_pos_left (h i) (positive i))
  rw [← Finset.sum_mul, normal, one_mul] at hlt
  exact (not_lt_of_ge size) hlt

/-- A fractional family with edge loads at most one third has a member of
size at most one third of the ground set meeting each given triple once,
provided every family member meets every triple. -/
theorem select_sparse_triple_transversal {I E C : Type*} [Fintype I] [DecidableEq E]
    (weight : I → ℚ) (ground : Finset E) (join : I → Finset E)
    (cut : C → Finset E)
    (positive : ∀ i, 0 < weight i) (normal : ∑ i, weight i = 1)
    (sub : ∀ i, join i ⊆ ground)
    (capacity : ∀ e ∈ ground, ∑ i, (if e ∈ join i then weight i else 0) ≤ 1 / 3)
    (cutSub : ∀ c, cut c ⊆ ground) (triple : ∀ c, (cut c).card = 3)
    (meets : ∀ c i, (cut c ∩ join i).Nonempty) :
    ∃ i, 3 * (join i).card ≤ ground.card ∧ ∀ c, (cut c ∩ join i).card = 1 := by
  classical
  have bound (X : Finset E) (hX : X ⊆ ground) :
      ∑ i, weight i * ((X ∩ join i).card : ℚ) ≤ (X.card : ℚ) / 3 := by
    calc
      _ = ∑ i, ∑ e ∈ X, if e ∈ join i then weight i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ e ∈ X, ∑ i, if e ∈ join i then weight i else 0 := Finset.sum_comm
      _ ≤ _ := by
        simpa [div_eq_mul_inv] using
          Finset.sum_le_sum (s := X) (fun e he => capacity e (hX he))
  have small := bound ground Finset.Subset.rfl
  simp only [Finset.inter_eq_right.mpr (sub _)] at small
  obtain ⟨i, hi, hcut⟩ := select_tight_weighted_outcome weight
    (fun i => (join i).card) (fun c i => (cut c ∩ join i).card)
    (ground.card / 3) positive normal small
    (fun c i => by exact_mod_cast Finset.card_pos.mpr (meets c i))
    (fun c => by simpa [triple c] using bound (cut c) (cutSub c))
  refine ⟨i, ?_, fun c => by exact_mod_cast hcut c⟩
  have hn : (3 : ℚ) * (join i).card ≤ ground.card := by linarith
  exact_mod_cast hn

end OMA.AlonTarsi
