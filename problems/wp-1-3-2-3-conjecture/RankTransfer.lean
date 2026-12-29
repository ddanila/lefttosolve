import Mathlib

/-!
Comparison of the count statement in Aires, Bai, Chan and Heilman,
https://hexagonmath.org/2612.03278v1, Appendix G, with H2 in @softclone's
reduction wp-1-3-2-3-conjecture.R2 at commit 087608d12fa959576e751d5e525ab906fa759fc5.
The published theorem with its mathematical input is an explicit hypothesis.
-/

namespace RankTransfer

open scoped Classical
noncomputable section

-- Types and definitions from the authors' verification, with namespaces elided.
variable {α : Type}

structure Strict (R : α → α → Prop) : Prop where
  irrefl : ∀ t, ¬ R t t
  trans : ∀ {x y z}, R x y → R y z → R x z

structure Listing (R : α → α → Prop) (N : Int) (e : α → Int) : Prop where
  size : 0 ≤ N
  bound : ∀ t, 0 ≤ e t ∧ e t < N
  unique : ∀ {i j}, e i = e j → i = j
  full : ∀ k, 0 ≤ k → k < N → ∃ t, e t = k
  respects : ∀ {i j}, R i j → e i < e j

structure Roster (A : List α) : Prop where
  unique : A.Nodup
  covers : ∀ x, x ∈ A

structure Enumerates (R : α → α → Prop) (N : Int) (L : List (α → Int)) : Prop where
  unique : L.Nodup
  exactList : ∀ f, f ∈ L ↔ Listing R N f

def Apart (R : α → α → Prop) (x y : α) := x ≠ y ∧ ¬R x y ∧ ¬R y x

def number (L : List (α → Int)) (x y : α) :=
  (L.filter (fun f => decide (f x < f y))).length

def distance (L : List (α → Int)) (x y : α) (k : Int) :=
  (L.filter (fun f => decide (f y - f x = k))).length

def LogConcavity : Prop :=
  ∀ {β : Type} {S : β → β → Prop} {B : List β} {E : List (β → Int)},
    Strict S → Roster B → Enumerates S (↑B.length) E → E ≠ [] →
      ∀ i j, i ≠ j → ∀ k : Int, 1 ≤ k →
        distance E i j k * distance E i j (k + 2) ≤
          distance E i j (k + 1) * distance E i j (k + 1)

def Published : Prop :=
  ∀ {β : Type} {R : β → β → Prop} {A : List β} {L : List (β → Int)},
    LogConcavity → Strict R → Roster A → Enumerates R (↑A.length) L →
    (∃ x y, Apart R x y) →
    ∃ x y, Apart R x y ∧ L.length ≤ 3 * number L x y ∧ 3 * number L x y ≤ 2 * L.length

def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ (po : PartialOrder (Fin n)),
    (¬ ∀ i j : Fin n, @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i) →
    ∃ i j : Fin n, i ≠ j ∧
      let extensions : Finset (Fin n ≃ Fin n) :=
        Finset.univ.filter
          (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

variable {n : ℕ}

private def ranks (R : α → α → Prop) [Fintype α] (n : ℕ) :=
  Finset.univ.filter (fun r : α ≃ Fin n => ∀ a b, R a b → r a < r b)

private def encode (r : α ≃ Fin n) : α → Int := fun a => (r a).val

private theorem inj : Function.Injective (encode (α := α) (n := n)) := by
  intro r s h
  ext x
  have t := congrFun h x
  simpa only [encode, Int.ofNat_inj] using t

private theorem runs [Fintype α] (R : α → α → Prop) :
    Enumerates R (↑n) ((ranks R n).toList.map encode) := by
  refine ⟨(Finset.nodup_toList _).map inj, ?_⟩
  intro f
  simp only [List.mem_map, Finset.mem_toList, ranks, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨by omega, fun a => ?_, ?_, ?_, ?_⟩
    · simp [encode]
    · intro a b h
      exact r.injective (Fin.ext (Int.ofNat_inj.mp h))
    · intro k hlo hhi
      let x : Fin n := ⟨k.toNat, by omega⟩
      exact ⟨r.symm x, by simp [encode, x, Int.toNat_of_nonneg hlo]⟩
    · intro a b h
      exact Int.ofNat_lt.mpr (hr a b h)
  · intro l
    let m (i : α) : Fin n := ⟨(f i).toNat, by have := l.bound i; omega⟩
    have em (i : α) : ((m i).val : Int) = f i := Int.toNat_of_nonneg (l.bound i).1
    have im : Function.Injective m := by
      intro i j h
      apply l.unique
      rw [← em i, ← em j, h]
    have sm : Function.Surjective m := by
      intro k
      obtain ⟨i, hi⟩ := l.full (k.val : Int) (by omega) (by omega)
      exact ⟨i, Fin.ext (Int.ofNat_inj.mp ((em i).trans hi))⟩
    refine ⟨Equiv.ofBijective m ⟨im, sm⟩, ?_, funext em⟩
    intro i j h
    change m i < m j
    rw [Fin.lt_def, ← Int.ofNat_lt, em, em]
    exact l.respects h

private theorem positive [Fintype α] [PartialOrder α] (hc : Fintype.card α = n) :
    0 < (ranks ((· < ·) : α → α → Prop) n).card := by
  let _ : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let s := (monoEquivOfFin (LinearExtension α) (k := n) hc).symm
  let e : α ≃ LinearExtension α := Equiv.refl α
  have h : StrictMono (toLinearExtension : α → LinearExtension α) :=
    toLinearExtension.monotone.strictMono_of_injective (fun _ _ h => h)
  apply Finset.card_pos.mpr
  refine ⟨e.trans s.toEquiv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact fun _ _ hab => s.strictMono (h hab)

private theorem num (s : Finset (α ≃ Fin n)) (x y : α) :
    number (s.toList.map encode) x y =
      (s.filter (fun r => r x < r y)).card := by
  rw [number, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (s.nodup_toList.filter _), List.toFinset_filter]
  congr 1
  ext r
  simp [encode]

private theorem finite [Fintype α] [PartialOrder α] (p : Published)
    (ks : LogConcavity) (hc : Fintype.card α = n)
    (ht : ¬ ∀ i j : α, i ≤ j ∨ j ≤ i) :
    ∃ i j : α, i ≠ j ∧
      let extensions := ranks ((· < ·) : α → α → Prop) n
      let before := (extensions.filter (fun r => r i < r j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3 := by
  let R : α → α → Prop := (· < ·)
  let A := (Finset.univ : Finset α).toList
  have ha : Roster A := ⟨Finset.nodup_toList _, by simp [A]⟩
  have len : A.length = n := by simp [A, hc]
  have hr : Strict R := ⟨lt_irrefl, fun h k => lt_trans h k⟩
  have ht' : ∃ i j : α, Apart R i j := by
    push Not at ht
    obtain ⟨i, j, hij, hji⟩ := ht
    exact ⟨i, j, fun e => hij (le_of_eq e), fun h => hij (le_of_lt h), fun h => hji (le_of_lt h)⟩
  let S := ranks R n
  have hs : Enumerates R (↑A.length) (S.toList.map encode) := by
    rw [len]
    exact runs R
  obtain ⟨i, j, h, h1, h2⟩ := p ks hr ha hs ht'
  refine ⟨i, j, h.1, ?_⟩
  simp only [num, List.length_map, Finset.length_toList] at h1 h2
  have cpos : 0 < (S.card : ℚ) := by exact_mod_cast positive hc
  change 1 / 3 ≤ ((S.filter (fun r => r i < r j)).card : ℚ) / S.card ∧
    ((S.filter (fun r => r i < r j)).card : ℚ) / S.card ≤ 2 / 3
  constructor
  · rw [div_le_div_iff₀ (by norm_num) cpos, one_mul, mul_comm]
    exact_mod_cast h1
  · rw [div_le_div_iff₀ cpos (by norm_num), mul_comm]
    exact_mod_cast h2

theorem transfer (published : Published) (ks : LogConcavity) : H2 := by
  intro n _ po h
  let ext : Finset (Fin n ≃ Fin n) :=
    Finset.univ.filter
      (fun r => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → r a < r b)
  have he : ranks (@LT.lt (Fin n) po.toLT) n = ext := by
    ext r
    simp only [ranks, ext, Finset.mem_filter, Finset.mem_univ, true_and]
  have claim := @finite (Fin n) n _ po published ks (Fintype.card_fin n) h
  rw [he] at claim
  exact claim

end
end RankTransfer

#print axioms RankTransfer.transfer
