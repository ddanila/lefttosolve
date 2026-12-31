import OMAReductions.R_arxiv_2610_21210_R1_H2_R1

/-!
Comparison with Holton and McKay, JCT B 45 (1988), Theorem 1.1.
The published theorem is an explicit hypothesis. The final statement is
@zxcipo753's cubic step, not the noncubic branch of the minimum-order problem.
-/

open SimpleGraph OMA.S_arxiv_2610_21210

namespace CubicComparison

def ThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∀ D : Finset (Fin n), D.card ≤ 2 →
    (G.induce {x | x ∉ D}).Connected

theorem deleteTwo {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (h : ∀ u w : Fin n, (G.induce {x | x ≠ u ∧ x ≠ w}).Connected) :
    ThreeConnected G := by
  refine ⟨hn, ?_⟩
  intro D hD
  rcases (show D.card = 0 ∨ D.card = 1 ∨ D.card = 2 by omega) with hz | ho | ht
  · have hc : G.Connected := by
      refine (connected_iff _).mpr ⟨?_, ⟨⟨0, by omega⟩⟩⟩
      intro a b
      have ex : ∃ c : Fin n, c ∉ ({a,b} : Finset (Fin n)) := by
        by_contra! hh
        have hle : (Finset.univ : Finset (Fin n)) ⊆ {a,b} := fun c _ => hh c
        have hc := Finset.card_le_card hle
        have ha := Finset.card_insert_le a ({b} : Finset (Fin n))
        rw [Finset.card_univ, Fintype.card_fin] at hc
        rw [Finset.card_singleton] at ha
        omega
      obtain ⟨c, hc⟩ := ex
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      let F : G.induce {x | x ≠ c ∧ x ≠ c} →g G :=
        ⟨Subtype.val, fun he => he⟩
      exact ((h c c) ⟨a, Ne.symm hc.1, Ne.symm hc.1⟩ ⟨b, Ne.symm hc.2, Ne.symm hc.2⟩).map F
    rw [Finset.card_eq_zero.mp hz]
    rw [show {x : Fin n | x ∉ (∅ : Finset (Fin n))} = Set.univ by ext; simp]
    exact (induceUnivIso G).connected_iff.mpr hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ho
    rw [show {x : Fin n | x ∉ ({a} : Finset (Fin n))} = {x | x ≠ a ∧ x ≠ a} by ext; simp]
    exact h a a
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp ht
    rw [show {x : Fin n | x ∉ ({a,b} : Finset (Fin n))} = {x | x ≠ a ∧ x ≠ b} by
      ext; simp [not_or]]
    exact h a b

open scoped Classical in
def HoltonMcKay : Prop :=
  ∀ (n : ℕ), n ≤ 36 → ∀ (G : SimpleGraph (Fin n)),
    IsPlanar G → G.IsRegularOfDegree 3 → ThreeConnected G → G.IsHamiltonian

theorem cubic (hm : HoltonMcKay) : OMA.R_arxiv_2610_21210_R1_H2_R1.H1 := by
  classical
  intro n _ hn _
  rintro ⟨G, plan, hypo, reg, _, _, conn⟩
  apply hypo.2.1
  apply hm n (by omega) G plan _ (deleteTwo hypo.1 conn)
  intro v
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  exact reg v

#print axioms deleteTwo
#print axioms cubic
end CubicComparison
