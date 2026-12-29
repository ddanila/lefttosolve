import Implication

/-!
Erdős 628, the Erdős–Lovász–Tihany conjecture. The argument for the (2,k-1)
split follows Okechukwu, Hexagon 2612.10134v1, page 2. A clique would leave
at least k-1 vertices after removing an edge with one endpoint outside it.
The claim below is the proposition from Formal Conjectures, Apache 2.0.
Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/628.lean#L46-L52
-/

namespace TihanyCheck
open SimpleGraph DoubleCritical

def Claim : Prop := ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (_hG_chrom : G.chromaticNumber = (k : ℕ∞))
    (_hG_clique : G.CliqueFree k)
    (a b : ℕ) (_ha : a ≥ 2) (_hb : b ≥ 2) (_hab : a + b = k + 1),
    ∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- If there were a k-clique and a vertex outside it, deleting the outside
vertex and one neighbor would leave too many vertices of the clique. -/
theorem cliqueFree (hd : IsDoubleCritical G) (hn : G ≠ ⊤)
    (hk : chi G = k) (hpos : 3 ≤ k) : G.CliqueFree k := by
  classical
  intro Q hQ
  obtain ⟨x,hx⟩ : ∃ x : V, x ∉ Q := by
    by_contra! h
    apply hn
    rw [← isClique_univ]
    convert hQ.isClique using 1
    ext z
    simp [h z]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [hQ.card_eq]; omega)
  obtain ⟨y,hxy⟩ := (hd.1 x v).nonempty_neighborSet_left
    (show x ≠ v from fun eq => hx (eq.symm ▸ hv))
  have loss := hd.2 x y hxy
  let U := ({x,y} : Set V)ᶜ
  let f : ↥(Q.erase y) → U := fun z => ⟨z.val, by
    obtain ⟨hy,hz⟩ := Finset.mem_erase.mp z.property
    have hz' : z.val ≠ x := fun e => hx (e ▸ hz)
    simp [U,hy,hz']⟩
  have bound : ((Q.erase y).card : ℕ∞) ≤ (G.induce U).chromaticNumber := by
    apply le_chromaticNumber_of_pairwise_adj (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]) f
    intro i j ne
    exact hQ.isClique (Finset.mem_of_mem_erase i.property) (Finset.mem_of_mem_erase j.property)
      (fun e => ne (Subtype.ext e))
  rw [← natCast_chi, ENat.natCast_le_natCast] at bound
  change (Q.erase y).card ≤ chi (deleteVertices G {x, y}) at bound
  have lower := Finset.pred_card_le_card_erase (s := Q) (a := y)
  rw [hQ.card_eq] at lower
  omega

/-- Two colors on a side require an edge. Its deletion retains the other side. -/
theorem noSplit (hd : IsDoubleCritical G) (hk : chi G = k)
    (S : Set V) (hs : (G.induce S).chromaticNumber ≥ ((2 : ℕ) : ℕ∞))
    (ht : (G.induce Sᶜ).chromaticNumber ≥ ((k - 1 : ℕ) : ℕ∞)) : False := by
  obtain ⟨u,v,huv⟩ := ne_bot_iff_exists_adj.mp
    (two_le_chromaticNumber_iff_ne_bot.mp (by simpa using hs))
  have loss := hd.2 u.val v.val huv
  have sub : Sᶜ ≤ ({u.val,v.val} : Set V)ᶜ :=
    Set.compl_subset_compl.mpr (by simp [Set.insert_subset_iff])
  have lower := le_trans ht (chromaticNumber_mono_of_hom (G.induceHomOfLE sub).toHom)
  rw [← natCast_chi, ENat.natCast_le_natCast] at lower
  change k - 1 ≤ chi (deleteVertices G {u.val,v.val}) at lower
  omega

theorem fromStatement (h : MainCounterexampleClaim) : ¬ Claim.{0} := by
  intro split
  obtain ⟨n,G,hd,hn,hk⟩ := h.1 kStar le_rfl
  have large : 3 ≤ kStar := by decide +kernel
  obtain ⟨S,hs,ht⟩ := split (Fin n) G kStar (by rw [← natCast_chi, hk])
    (cliqueFree hd hn hk large) 2 (kStar - 1) le_rfl (by omega) (by omega)
  exact noSplit hd hk S hs ht

end TihanyCheck
#print axioms TihanyCheck.fromStatement
