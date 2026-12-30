import OMAStatements.S_oeis_a365739

/-!
A splice criterion for A365739. All maxima are those in @jarrettbranch's
statement. No part of the proof uses the conjectured inequality.
-/

namespace TotientCut
open Finset Nat OMA.S_oeis_a365739

abbrev Chain (P : ℕ → Prop) (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ m ∈ S, 1 ≤ m ∧ m ≤ n ∧ P m) ∧
  ∀ x ∈ S, ∀ y ∈ S, x < y → totient x ≤ totient y

abbrev Sizes (P : ℕ → Prop) (n : ℕ) : Set ℕ :=
  {k | ∃ S : Finset ℕ, S.card = k ∧ Chain P n S}

lemma bounded (P : ℕ → Prop) (n : ℕ) : BddAbove (Sizes P n) := by
  refine ⟨(Icc 1 n).card, ?_⟩
  rintro _ ⟨S, rfl, h, _⟩
  exact card_le_card (fun m hm => mem_Icc.mpr ⟨(h m hm).1, (h m hm).2.1⟩)

lemma attain (P : ℕ → Prop) (n : ℕ) :
    ∃ S : Finset ℕ, S.card = longest P n ∧ Chain P n S := by
  have ne : (Sizes P n).Nonempty := ⟨0, ∅, rfl, by simp [Chain]⟩
  exact Nat.sSup_mem ne (bounded P n)

lemma bound {P : ℕ → Prop} {n : ℕ} {S : Finset ℕ} (h : Chain P n S) :
    S.card ≤ longest P n :=
  le_csSup (bounded P n) ⟨S, rfl, h⟩

noncomputable def A (c t : ℕ) := longest (fun x => totient x ≤ t) c
noncomputable def B (c t : ℕ) := longest (fun x => ¬ x.Prime ∧ totient x ≤ t) c
noncomputable def allLen (n : ℕ) := longest (fun _ => True) n
noncomputable def subLen (n : ℕ) := longest (fun x => ¬ x.Prime) n

/-- Prefix and suffix are separated both in label and in totient. -/
def Cut (S : Finset ℕ) (c t : ℕ) :=
  (∀ x ∈ S, x ≤ c → totient x ≤ t) ∧
  (∀ x ∈ S, c < x → t ≤ totient x)

/-- A chain with a compatible cut admits every replacement attaining A c t.
In particular its loss against the unrestricted optimum is at least A c t − B c t. -/
theorem insert_prefix {S : Finset ℕ} {c n t : ℕ} (hc : c ≤ n)
    (h : Chain (fun x => ¬ x.Prime) n S) (ht : Cut S c t) :
    S.card + A c t ≤ allLen n + (S.filter (fun x => x ≤ c)).card := by
  let L := S.filter (fun x => x ≤ c)
  let R := S.filter (fun x => c < x)
  obtain ⟨T, hT, gT, mT⟩ := attain (fun x => totient x ≤ t) c
  have left (x : ℕ) (hx : x ∈ L) := mem_filter.mp hx
  have right (x : ℕ) (hx : x ∈ R) := mem_filter.mp hx
  have split : L ∪ R = S := by
    ext x
    simp only [L, R, mem_union, mem_filter]
    constructor
    · exact fun p => p.elim And.left And.left
    · exact fun hx => (le_or_gt x c).imp (And.intro hx) (And.intro hx)
  have lr : Disjoint L R := disjoint_left.mpr fun {x} p q =>
    (not_lt.mpr (left x p).2) (right x q).2
  have tr : Disjoint T R := disjoint_left.mpr fun {x} p q =>
    (not_lt.mpr (gT x p).2.1) (right x q).2
  have ar : (T ∪ R).card ≤ allLen n := by
    refine bound ⟨?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with p | p
      · exact ⟨(gT x p).1, (gT x p).2.1.trans hc, trivial⟩
      · have d := h.1 x (right x p).1
        exact ⟨d.1, d.2.1, trivial⟩
    · intro x hx y hy hxy
      rcases mem_union.mp hx with p | p <;> rcases mem_union.mp hy with q | q
      · exact mT x p y q hxy
      · exact (gT x p).2.2.trans (ht.2 y (right y q).1 (right y q).2)
      · exact False.elim ((not_lt.mpr (gT y q).2.1) (lt_trans (right x p).2 hxy))
      · exact h.2 x (right x p).1 y (right y q).1 hxy
  rw [card_union_of_disjoint tr, hT] at ar
  have sc := card_union_of_disjoint lr
  rw [split] at sc
  rw [sc]
  change A c t + R.card ≤ allLen n at ar
  change L.card + R.card + A c t ≤ allLen n + L.card
  omega

theorem splice {S : Finset ℕ} {c n t : ℕ} (hc : c ≤ n)
    (h : Chain (fun x => ¬ x.Prime) n S) (ht : Cut S c t) :
    S.card + A c t ≤ allLen n + B c t := by
  let L := S.filter (fun x => x ≤ c)
  have left (x : ℕ) (hx : x ∈ L) := mem_filter.mp hx
  have bl : L.card ≤ B c t := by
    refine bound ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨p, q⟩ := left x hx
      exact ⟨(h.1 x p).1, q, (h.1 x p).2.2, ht.1 x p q⟩
    · exact fun x hx y hy => h.2 x (left x hx).1 y (left y hy).1
  exact (insert_prefix hc h ht).trans (Nat.add_le_add_left bl _)

/-- Every gap of an optimal nonprime chain can be tested at each threshold
between the adjacent totients. A failed global bound forces failure at each cut. -/
theorem necessary {c n d : ℕ} (hc : c ≤ n) (bad : allLen n ≤ subLen n + d) :
    ∃ S : Finset ℕ, S.card = subLen n ∧ Chain (fun x => ¬ x.Prime) n S ∧
      ∀ t, Cut S c t → A c t ≤ B c t + d := by
  obtain ⟨S, hn, h⟩ := attain (fun x => ¬ x.Prime) n
  change S.card = subLen n at hn
  refine ⟨S, hn, h, ?_⟩
  intro t ht
  have hh := splice hc h ht
  omega

/-- Every selected label must pass the test just before it is read. In fact
one and the same chain passes all these tests simultaneously. -/
theorem critical {n d : ℕ} (bad : allLen n ≤ subLen n + d) :
    ∃ S : Finset ℕ, S.card = subLen n ∧ Chain (fun x => ¬ x.Prime) n S ∧
      ∀ m ∈ S, A (m-1) (totient m) ≤ (S.filter (fun x => x ≤ m-1)).card + d := by
  obtain ⟨S, hn, h⟩ := attain (fun x => ¬ x.Prime) n
  change S.card = subLen n at hn
  refine ⟨S, hn, h, ?_⟩
  intro m hm
  obtain ⟨p, q, _⟩ := h.1 m hm
  have ht : Cut S (m-1) (totient m) := by
    constructor
    · intro x hx hx'
      exact h.2 x hx m hm (by omega)
    · intro x hx hx'
      rcases (show m ≤ x by omega).eq_or_lt with rfl | l
      · exact le_rfl
      · exact h.2 m hm x hx l
  have hh := insert_prefix (show m-1 ≤ n by omega) h ht
  omega

end TotientCut

#print axioms TotientCut.necessary
#print axioms TotientCut.critical
