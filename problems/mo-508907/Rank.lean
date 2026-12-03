import OMAStatements.S_mo_508907

namespace MO508907

open OMA.S_mo_508907

theorem step_card {n : ℕ} {x y : Cube n} (h : Step x y) :
    y.card = x.card + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  exact Finset.card_insert_of_notMem hi

theorem card_cotransverse {m n : ℕ} {f : Cube m → Cube n} (h : Cotransverse f)
    (x : Cube m) : (f x).card = (f ∅).card + x.card := by
  induction x using Finset.induction_on with
  | empty => simp
  | insert i x hi ih =>
    rw [step_card (h.2 x (insert i x) ⟨i, hi, rfl⟩), ih, Finset.card_insert_of_notMem hi, Nat.add_assoc]

theorem cotransverse_dim {m n : ℕ} {f : Cube m → Cube n} (h : Cotransverse f) : m ≤ n := by
  have hc := Finset.card_le_univ (f Finset.univ)
  rw [card_cotransverse h, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem card_cotransverse_endo {n : ℕ} {f : Cube n → Cube n} (h : Cotransverse f)
    (x : Cube n) : (f x).card = x.card := by
  have hc := Finset.card_le_univ (f Finset.univ)
  rw [card_cotransverse h, Finset.card_univ, Fintype.card_fin] at hc
  have he : (f ∅).card = 0 := by omega
  rw [card_cotransverse h, he, zero_add]

theorem generated_dim {m n : ℕ} {f : Cube m → Cube n} (h : Generated f) : m ≤ n := by
  induction h with
  | identity => exact le_rfl
  | preWide hw _ ih => exact (cotransverse_dim hw.1).trans ih
  | preSymm _ _ ih => exact ih

theorem symmetry_of_injective_atoms {n : ℕ} {f : Cube n → Cube n}
    (h : Cotransverse f) (hi : Function.Injective (fun i : Fin n => f {i})) :
    ∃ σ : Equiv.Perm (Fin n), f = symmetry σ := by
  have hs (i : Fin n) : ∃ j, f {i} = {j} :=
    Finset.card_eq_one.mp (by simpa using card_cotransverse_endo h {i})
  let e (i : Fin n) := Classical.choose (hs i)
  have he (i : Fin n) : f {i} = {e i} := Classical.choose_spec (hs i)
  have heinj : Function.Injective e := by
    intro i j hij
    have hh : f {i} = f {j} := by rw [he i, he j, hij]
    exact hi hh
  let σ := Equiv.ofBijective e ((Finite.injective_iff_bijective).mp heinj)
  refine ⟨σ, funext fun x => ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [symmetry, Finset.card_map, card_cotransverse_endo h])
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
  have hm := h.1.monotone (Finset.singleton_subset_iff.mpr hi)
  have he' : e i ∈ f {i} := by rw [he]; exact Finset.mem_singleton_self _
  exact hm he'

theorem injective_cotransverse_symmetry {n : ℕ} {f : Cube n → Cube n}
    (h : Cotransverse f) (hi : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), f = symmetry σ :=
  symmetry_of_injective_atoms h (fun _ _ he => Finset.singleton_inj.mp (hi he))

@[simp] theorem symmetry_refl {n : ℕ} (x : Cube n) :
    symmetry (Equiv.refl (Fin n)) x = x := by simp [symmetry]

theorem symmetry_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Cube n) :
    symmetry τ (symmetry σ x) = symmetry (σ.trans τ) x := by
  rw [symmetry, symmetry, Finset.map_map]
  rfl

theorem symmetry_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (symmetry σ) :=
  Finset.map_injective _

/-- A possible first noninjective factor must identify only pairs identified by
the target, up to permutations before that factor. -/
def AllRefinementsInjective {m n : ℕ} (f : Cube m → Cube n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (g : Cube m → Cube m), Wide g →
    (∀ x y, g x = g y → f (symmetry σ x) = f (symmetry σ y)) → Function.Injective g

theorem refinement_cancel_symmetry {m n : ℕ} (τ : Equiv.Perm (Fin m)) {f : Cube m → Cube n}
    (h : AllRefinementsInjective (f ∘ symmetry τ)) : AllRefinementsInjective f := by
  intro σ g hg href
  apply h (σ.trans τ.symm) g hg
  intro x y he
  have hc (z : Cube m) : symmetry τ (symmetry (σ.trans τ.symm) z) = symmetry σ z := by
    rw [symmetry_trans, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  simpa only [Function.comp_apply, hc] using href x y he

theorem generated_injective_of_refinements {m n : ℕ} {f : Cube m → Cube n}
    (hf : Generated f) (hn : m = n) (hr : AllRefinementsInjective f) : Function.Injective f := by
  induction hf with
  | identity => exact Function.injective_id
  | @preWide m k n g h hg hh ih =>
    have hmk : m = k := (cotransverse_dim hg.1).antisymm (hn.symm ▸ generated_dim hh)
    subst k
    subst n
    have hi : Function.Injective g := hr (Equiv.refl _) g hg (by
      intro x y he
      simp only [Function.comp_apply, symmetry_refl, he])
    obtain ⟨σ, rfl⟩ := injective_cotransverse_symmetry hg.1 hi
    exact (ih rfl (refinement_cancel_symmetry σ hr)).comp hi
  | preSymm σ _ ih =>
    exact (ih hn (refinement_cancel_symmetry σ hr)).comp (symmetry_injective σ)

end MO508907
