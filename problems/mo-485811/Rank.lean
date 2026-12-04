import OMAStatements.S_mo_485811

namespace PolytopeSkeleton

open OMA.S_mo_485811

variable {P : Type*} [PartialOrder P] [OrderBot P] [OrderTop P]
variable {r : P → ℕ} {d : ℕ}

theorem face_at_rank [Finite P] (hp : IsAbstractPolytope r d) {a b : P} (hab : a ≤ b)
    {k : ℕ} (hlo : r a ≤ k) (hhi : k ≤ r b) :
    ∃ x : P, a ≤ x ∧ x ≤ b ∧ r x = k := by
  induction k, hlo using Nat.le_induction with
  | base => exact ⟨a, le_rfl, hab, rfl⟩
  | succ k hlo ih =>
    obtain ⟨x, hax, hxb, hx⟩ := ih (by omega)
    have hlt : x < b := lt_of_le_of_ne hxb (by
      intro heq
      rw [heq] at hx
      omega)
    obtain ⟨y, hxy, hyb⟩ := exists_covBy_le_of_lt hlt
    exact ⟨y, hax.trans hxy.1.le, hyb, (hp.2.2.2.1 x y hxy).trans (by omega)⟩

theorem flag_rank_unique (hp : IsAbstractPolytope r d) {a b : P}
    {C : Set P} (hC : IsSectionFlag a b C) {x y : P}
    (hx : x ∈ C) (hy : y ∈ C) (hr : r x = r y) : x = y := by
  by_contra hne
  rcases hC.1.2.total hx hy with h | h
  · exact (hp.2.2.1 (lt_of_le_of_ne h hne)).ne hr
  · exact (hp.2.2.1 (lt_of_le_of_ne h (fun e => hne e.symm))).ne hr.symm

theorem edge_has_two_vertices (hp : IsAbstractPolytope r d) {f : P} (hf : r f = 2) :
    Nat.card {v : P // r v = 1 ∧ v ≤ f} = 2 := by
  let e : {v : P // r v = 1 ∧ v ≤ f} ≃ {v : P // ⊥ < v ∧ v < f} :=
    Equiv.subtypeEquivRight (fun v => by
      constructor
      · rintro ⟨hv, hvf⟩
        constructor
        · apply lt_of_le_of_ne bot_le
          intro h
          rw [← h, hp.1] at hv
          omega
        · exact lt_of_le_of_ne hvf (by intro h; rw [h, hf] at hv; omega)
      · rintro ⟨hbot, hvf⟩
        have h₁ := hp.2.2.1 hbot
        have h₂ := hp.2.2.1 hvf
        exact ⟨by rw [hp.1] at h₁; omega, hvf.le⟩)
  exact (Nat.card_congr e).trans (hp.2.2.2.2.1 ⊥ f bot_le (by rw [hf, hp.1]))

end PolytopeSkeleton
