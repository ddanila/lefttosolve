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

theorem flag_has_rank [Finite P] (hp : IsAbstractPolytope r d) {a b : P} (hab : a ≤ b)
    {C : Set P} (hC : IsSectionFlag a b C) {k : ℕ}
    (hlo : r a < k) (hhi : k < r b) : ∃ x ∈ C, r x = k := by
  classical
  by_contra hn
  push Not at hn
  let L (n : ℕ) := ∃ x : P, (x = a ∨ x ∈ C) ∧ r x < k ∧ r x = n
  let U (n : ℕ) := ∃ x : P, (x = b ∨ x ∈ C) ∧ k < r x ∧ r x = n
  let i := Nat.findGreatest L k
  obtain ⟨x, hx, hxk, hxi⟩ := Nat.findGreatest_spec (P := L) hlo.le ⟨a, Or.inl rfl, hlo, rfl⟩
  have hey : ∃ j, U j := ⟨r b, b, Or.inl rfl, hhi, rfl⟩
  obtain ⟨y, hy, hyk, hyj⟩ := Nat.find_spec hey
  have lower (z : P) (hz : z ∈ C) (hzk : r z < k) : z ≤ x := by
    have hr : r z ≤ i := Nat.le_findGreatest (P := L) hzk.le ⟨z, Or.inr hz, hzk, rfl⟩
    rcases hx with rfl | hx
    · exact False.elim (not_lt_of_ge (hxi ▸ hr) (hp.2.2.1 (hC.1.1 hz).1))
    · exact (hC.1.2.total hz hx).elim id (fun h => by
        by_contra hh
        exact (not_lt_of_ge (hxi ▸ hr)) (hp.2.2.1 (lt_of_le_not_ge h hh)))
  have upper (z : P) (hz : z ∈ C) (hkz : k < r z) : y ≤ z := by
    have hr : Nat.find hey ≤ r z := Nat.find_min' hey ⟨z, Or.inr hz, hkz, rfl⟩
    rcases hy with rfl | hy
    · exact False.elim (not_lt_of_ge (hyj ▸ hr) (hp.2.2.1 (hC.1.1 hz).2))
    · exact (hC.1.2.total hy hz).elim id (fun h => by
        by_contra hh
        exact (not_lt_of_ge (hyj ▸ hr)) (hp.2.2.1 (lt_of_le_not_ge h hh)))
  have hax : a ≤ x := hx.elim (fun h => h ▸ le_rfl) (fun h => (hC.1.1 h).1.le)
  have hyb : y ≤ b := hy.elim (fun h => h ▸ le_rfl) (fun h => (hC.1.1 h).2.le)
  have hxy : x ≤ y := by
    rcases hx with hx | hx
    · rw [hx]
      exact hy.elim (fun h => h ▸ hab) (fun h => (hC.1.1 h).1.le)
    · rcases hy with hy | hy
      · rw [hy]
        exact (hC.1.1 hx).2.le
      · exact (hC.1.2.total hx hy).elim id (fun h => False.elim (by
          have := hp.2.2.1.monotone h
          omega))
  obtain ⟨z, hxz, hzy, hzk⟩ := face_at_rank hp hxy hxk.le hyk.le
  have haz : a < z := lt_of_le_of_ne (hax.trans hxz) (by intro h; rw [← h] at hzk; omega)
  have hzb : z < b := lt_of_le_of_ne (hzy.trans hyb) (by intro h; rw [h] at hzk; omega)
  have hchain : IsChain (· ≤ ·) (insert z C) := by
    apply hC.1.2.insert
    intro w hw _
    by_cases hwk : r w < k
    · exact Or.inr ((lower w hw hwk).trans hxz)
    · exact Or.inl (hzy.trans (upper w hw (by have := hn w hw; omega)))
  have hflag : IsSectionChain a b (insert z C) :=
    ⟨by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact ⟨haz, hzb⟩
      · exact hC.1.1 hw, hchain⟩
  have eq := hC.2 _ hflag (Set.subset_insert _ _)
  exact hn z (eq ▸ Set.mem_insert z C) hzk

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
