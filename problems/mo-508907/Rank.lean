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

theorem injective_cotransverse_symmetry {n : ℕ} {f : Cube n → Cube n}
    (h : Cotransverse f) (hi : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), f = symmetry σ := by
  have hs (i : Fin n) : ∃ j, f {i} = {j} :=
    Finset.card_eq_one.mp (by simpa using card_cotransverse_endo h {i})
  let e (i : Fin n) := Classical.choose (hs i)
  have he (i : Fin n) : f {i} = {e i} := Classical.choose_spec (hs i)
  have heinj : Function.Injective e := by
    intro i j hij
    have hh : f {i} = f {j} := by rw [he i, he j, hij]
    exact Finset.singleton_inj.mp (hi hh)
  let σ := Equiv.ofBijective e ((Finite.injective_iff_bijective).mp heinj)
  refine ⟨σ, funext fun x => ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [symmetry, Finset.card_map, card_cotransverse_endo h])
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
  have hm := h.1.monotone (Finset.singleton_subset_iff.mpr hi)
  have he' : e i ∈ f {i} := by rw [he]; exact Finset.mem_singleton_self _
  exact hm he'

end MO508907
