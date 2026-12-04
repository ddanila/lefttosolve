import Mathlib
import MO481653.Defects

namespace MO481653

open Equiv Finset
open scoped Classical

variable {α V : Type*} {d : V → ℕ}

/-- Swap two stubs in the names of all matched pairs. When they belong to
different pairs this interchanges their partners. -/
noncomputable def switchPairing (p : Pairing α) (a b : α) : Pairing α := by
  let e := Equiv.swap a b
  let f (x : α) := e (p.val (e x))
  have hi : Function.Involutive f := by
    intro x
    dsimp only [f, e]
    rw [swap_apply_self, p.property.1, swap_apply_self]
  refine ⟨hi.toPerm f, hi, fun x h => p.property.2 (e x) (e.injective ?_)⟩
  change f x = x at h
  change f x = e (e x)
  rw [h]
  exact (swap_apply_self a b x).symm

theorem switchPairing_apply (p : Pairing α) (a b x : α) :
    (switchPairing p a b).val x = swap a b (p.val (swap a b x)) := rfl

theorem switchPairing_involutive (a b : α) :
    Function.Involutive (fun p : Pairing α => switchPairing p a b) := by
  intro p
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [switchPairing_apply, switchPairing_apply, swap_apply_self, swap_apply_self]

def Touched (p : Pairing α) (a b x : α) : Prop :=
  x = a ∨ x = p.val a ∨ x = b ∨ x = p.val b

variable {p : Pairing (Stub d)} {a b : Stub d}

/-- The two original pairs lie on disjoint vertex sets, there is no edge
between those sets, and the second pair is not a loop. -/
structure LegalSwitch (p : Pairing (Stub d)) (a b : Stub d) : Prop where
  disjoint : ∀ u v : Stub d, (u = a ∨ u = p.val a) → (v = b ∨ v = p.val b) → u.1 ≠ v.1
  noCross : ∀ x : Stub d,
    (x.1 = a.1 ∨ x.1 = (p.val a).1) → (p.val x).1 ≠ b.1 ∧ (p.val x).1 ≠ (p.val b).1
  ordinary : b.1 ≠ (p.val b).1

private theorem LegalSwitch.ne (h : LegalSwitch p a b) : a ≠ b :=
  fun hab => h.disjoint a b (Or.inl rfl) (Or.inl rfl) (congrArg (fun z : Stub d => z.1) hab)

private theorem LegalSwitch.left_ne_partner (h : LegalSwitch p a b) : a ≠ p.val b :=
  fun hab => h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) (congrArg (fun z : Stub d => z.1) hab)

private theorem LegalSwitch.partner_ne_right (h : LegalSwitch p a b) : p.val a ≠ b :=
  fun hab => h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl) (congrArg (fun z : Stub d => z.1) hab)

theorem switch_at_left (h : LegalSwitch p a b) :
    (switchPairing p a b).val a = p.val b := by
  rw [switchPairing_apply, @swap_apply_left (Stub d) (Classical.decEq _) a b]
  exact @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b (p.val b)
    h.left_ne_partner.symm (p.property.2 b)

theorem switch_at_right (h : LegalSwitch p a b) :
    (switchPairing p a b).val b = p.val a := by
  rw [switchPairing_apply, @swap_apply_right (Stub d) (Classical.decEq _) a b]
  exact @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b (p.val a)
    (p.property.2 a) h.partner_ne_right

theorem switch_at_left_partner (h : LegalSwitch p a b) :
    (switchPairing p a b).val (p.val a) = b := by
  rw [← switch_at_right h, (switchPairing p a b).property.1]

theorem switch_at_right_partner (h : LegalSwitch p a b) :
    (switchPairing p a b).val (p.val b) = a := by
  rw [← switch_at_left h, (switchPairing p a b).property.1]

theorem switch_untouched (x : Stub d) (hx : ¬ Touched p a b x) :
    (switchPairing p a b).val x = p.val x := by
  have ha : x ≠ a := fun e => hx (Or.inl e)
  have hb : x ≠ b := fun e => hx (Or.inr (Or.inr (Or.inl e)))
  have hpa : p.val x ≠ a := fun e => hx (Or.inr (Or.inl (by rw [← e, p.property.1])))
  have hpb : p.val x ≠ b := fun e => hx (Or.inr (Or.inr (Or.inr (by rw [← e, p.property.1]))))
  rw [switchPairing_apply, @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b x ha hb]
  exact @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b (p.val x) hpa hpb

theorem switch_at_touched_ne (h : LegalSwitch p a b) (x : Stub d) (hx : Touched p a b x) :
    ((switchPairing p a b).val x).1 ≠ x.1 := by
  rcases hx with hx | hx | hx | hx <;> subst x
  · rw [switch_at_left h]
    exact (h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl)).symm
  · rw [switch_at_left_partner h]
    exact (h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl)).symm
  · rw [switch_at_right h]
    exact h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl)
  · rw [switch_at_right_partner h]
    exact h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl)

private theorem LegalSwitch.noCross_rev (h : LegalSwitch p a b) (x : Stub d)
    (hx : x.1 = b.1 ∨ x.1 = (p.val b).1) :
    (p.val x).1 ≠ a.1 ∧ (p.val x).1 ≠ (p.val a).1 := by
  constructor <;> intro hy
  · have hh := h.noCross (p.val x) (Or.inl hy)
    rw [p.property.1] at hh
    exact hx.elim hh.1 hh.2
  · have hh := h.noCross (p.val x) (Or.inr hy)
    rw [p.property.1] at hh
    exact hx.elim hh.1 hh.2

private theorem new_left_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = a.1) (hq : ((switchPairing p a b).val y).1 = (p.val b).1) : y = a := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · rfl
    · rw [switch_at_left_partner h] at hq
      exact (h.ordinary hq).elim
    · exact (h.disjoint a b (Or.inl rfl) (Or.inl rfl) hy.symm).elim
    · exact (h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) hy.symm).elim
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross y (Or.inl hy)).2 hq).elim

private theorem new_left_partner_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = (p.val a).1) (hq : ((switchPairing p a b).val y).1 = b.1) : y = p.val a := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · rw [switch_at_left h] at hq
      exact (h.ordinary hq.symm).elim
    · rfl
    · exact (h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl) hy.symm).elim
    · exact (h.disjoint (p.val a) (p.val b) (Or.inr rfl) (Or.inr rfl) hy.symm).elim
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross y (Or.inr hy)).1 hq).elim

private theorem new_right_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = b.1) (hq : ((switchPairing p a b).val y).1 = (p.val a).1) : y = b := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · exact (h.disjoint a b (Or.inl rfl) (Or.inl rfl) hy).elim
    · exact (h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl) hy).elim
    · rfl
    · exact (h.ordinary hy.symm).elim
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross_rev y (Or.inl hy)).2 hq).elim

private theorem new_right_partner_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = (p.val b).1) (hq : ((switchPairing p a b).val y).1 = a.1) : y = p.val b := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · exact (h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) hy).elim
    · exact (h.disjoint (p.val a) (p.val b) (Or.inr rfl) (Or.inr rfl) hy).elim
    · exact (h.ordinary hy).elim
    · rfl
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross_rev y (Or.inr hy)).1 hq).elim

theorem switch_touched_unique (h : LegalSwitch p a b) {x y : Stub d}
    (hx : Touched p a b x) (hxy : x.1 = y.1)
    (he : ((switchPairing p a b).val x).1 = ((switchPairing p a b).val y).1) :
    x = y := by
  rcases hx with hx | hx | hx | hx <;> subst x
  · rw [switch_at_left h] at he
    exact (new_left_unique h y hxy.symm he.symm).symm
  · rw [switch_at_left_partner h] at he
    exact (new_left_partner_unique h y hxy.symm he.symm).symm
  · rw [switch_at_right h] at he
    exact (new_right_unique h y hxy.symm he.symm).symm
  · rw [switch_at_right_partner h] at he
    exact (new_right_partner_unique h y hxy.symm he.symm).symm

def BadStub (p : Pairing (Stub d)) (a : Stub d) : Prop :=
  (p.val a).1 = a.1 ∨
    ∃ x : Stub d, x ≠ a ∧ x.1 = a.1 ∧ (p.val x).1 = (p.val a).1

theorem exists_badStub (p : Pairing (Stub d)) (h : ¬SimplePairing p) :
    ∃ a : Stub d, BadStub p a := by
  by_contra hn
  apply h
  constructor
  · intro a ha
    exact hn ⟨a, Or.inl ha⟩
  · intro v i j hij
    by_contra hi
    have hne : (⟨v,j⟩ : Stub d) ≠ ⟨v,i⟩ := fun hh =>
      hi ((Sigma.mk.inj_iff.mp hh).2.eq.symm)
    exact hn ⟨⟨v,i⟩, Or.inr ⟨⟨v,j⟩, hne, rfl, hij.symm⟩⟩

private theorem loop_after_switch_old (h : LegalSwitch p a b) (w : LoopWitness d)
    (hw : LoopOccurs d (switchPairing p a b) w) : LoopOccurs d p w := by
  by_cases ht : Touched p a b w.1
  · change (switchPairing p a b).val w.1 = (⟨w.1.1, w.2.val⟩ : Stub d) at hw
    have hh := congrArg (fun z : Stub d => z.1) hw
    exact (switch_at_touched_ne h _ ht hh).elim
  · unfold LoopOccurs at *
    rwa [switch_untouched _ ht] at hw

private theorem parallel_after_switch_old (h : LegalSwitch p a b) (w : ParallelWitness d)
    (hw : ParallelOccurs d (switchPairing p a b) w) : ParallelOccurs d p w := by
  rcases w with ⟨⟨⟨⟨v,i⟩, j, hj⟩, ⟨⟨u,k⟩, l, hl⟩⟩, huv⟩
  change (switchPairing p a b).val ⟨v,i⟩ = ⟨u,k⟩ ∧
    (switchPairing p a b).val ⟨v,j⟩ = ⟨u,l⟩ at hw
  have he : ((switchPairing p a b).val ⟨v,i⟩).1 = ((switchPairing p a b).val ⟨v,j⟩).1 := by
    rw [hw.1, hw.2]
  have hi : ¬Touched p a b ⟨v,i⟩ := fun ht =>
    hj (Sigma.mk.inj_iff.mp (switch_touched_unique h (y := ⟨v,j⟩) ht rfl he).symm).2.eq
  have hj' : ¬Touched p a b ⟨v,j⟩ := fun ht =>
    hj (Sigma.mk.inj_iff.mp (switch_touched_unique h (y := ⟨v,i⟩) ht rfl he.symm)).2.eq
  rw [switch_untouched _ hi, switch_untouched _ hj'] at hw
  exact hw

theorem defectWitnessCount_switch_lt [Fintype V] (h : LegalSwitch p a b) (ha : BadStub p a) :
    defectWitnessCount d (switchPairing p a b) < defectWitnessCount d p := by
  let L (r : Pairing (Stub d)) : Finset (LoopWitness d) := univ.filter (LoopOccurs d r)
  let P (r : Pairing (Stub d)) : Finset (ParallelWitness d) := univ.filter (ParallelOccurs d r)
  let q := switchPairing p a b
  have hL : L q ⊆ L p := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, loop_after_switch_old h w (mem_filter.mp hw).2⟩
  have hP : P q ⊆ P p := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, parallel_after_switch_old h w (mem_filter.mp hw).2⟩
  change (L q).card + (P q).card < (L p).card + (P p).card
  by_cases hl : (p.val a).1 = a.1
  · obtain ⟨j, hj⟩ : ∃ j : Fin (d a.1), p.val a = ⟨a.1, j⟩ := by
      cases ha : p.val a with
      | mk u j =>
        rw [ha] at hl
        change u = a.1 at hl
        subst u
        exact ⟨j, rfl⟩
    have hja : j ≠ a.2 := fun e => p.property.2 a (hj.trans (by rw [e]))
    let w : LoopWitness d := ⟨a, j, hja⟩
    have hw : w ∈ L p := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hwn : w ∉ L q := by
      intro hw'
      have hq : q.val a = ⟨a.1, j⟩ := (mem_filter.mp hw').2
      have hh := congrArg (fun z : Stub d => z.1) hq
      exact switch_at_touched_ne h a (Or.inl rfl) hh
    exact Nat.add_lt_add_of_lt_of_le (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hL, fun e => hwn (e.symm ▸ hw)⟩)) (card_le_card hP)
  · obtain ⟨x, hxa, hx, hpx⟩ := ha.resolve_left hl
    obtain ⟨j, hj⟩ : ∃ j : Fin (d a.1), x = ⟨a.1, j⟩ := by
      cases x with
      | mk u i =>
        change u = a.1 at hx
        subst u
        exact ⟨i, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin (d (p.val a).1), p.val x = ⟨(p.val a).1, k⟩ := by
      cases hpx' : p.val x with
      | mk u i =>
        rw [hpx'] at hpx
        change u = (p.val a).1 at hpx
        subst u
        exact ⟨i, rfl⟩
    have hja : j ≠ a.2 := fun e => hxa (hj.trans (by rw [e]))
    have hka : k ≠ (p.val a).2 := fun e =>
      hxa (p.val.injective (hk.trans (by rw [e])))
    let w : ParallelWitness d := ⟨⟨⟨a, j, hja⟩, ⟨p.val a, k, hka⟩⟩, (fun he => hl he.symm)⟩
    have hw : w ∈ P p := by
      refine mem_filter.mpr ⟨mem_univ _, rfl, ?_⟩
      rw [← hj]
      exact hk
    have hwn : w ∉ P q := by
      intro hw'
      have hh : q.val a = p.val a := (mem_filter.mp hw').2.1
      rw [switch_at_left h] at hh
      exact h.ne (p.val.injective hh.symm)
    exact Nat.add_lt_add_of_le_of_lt (card_le_card hL) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hP, fun e => hwn (e.symm ▸ hw)⟩))

theorem switch_recover (h : LegalSwitch p a b) :
    let q := switchPairing p a b
    q.val (p.val a) = b ∧ switchPairing q a (q.val (p.val a)) = p := by
  dsimp only
  rw [switch_at_left_partner h]
  exact ⟨rfl, switchPairing_involutive a b p⟩

theorem parallel_companion_untouched (h : LegalSwitch p a b) {x : Stub d}
    (hn : (p.val a).1 ≠ a.1) (hx : x ≠ a) (howner : x.1 = a.1) :
    ¬Touched p a b x := by
  rintro (he | he | he | he)
  · exact hx he
  · have hh := congrArg (fun z : Stub d => z.1) he
    exact hn (hh.symm.trans howner)
  · have hh := congrArg (fun z : Stub d => z.1) he
    exact h.disjoint a b (Or.inl rfl) (Or.inl rfl) (howner.symm.trans hh)
  · have hh := congrArg (fun z : Stub d => z.1) he
    exact h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) (howner.symm.trans hh)

section ForwardCount

variable [Fintype V]

private theorem card_stubs_at_le (S : Finset V) {D : ℕ} (hD : ∀ v, d v ≤ D) :
    (univ.filter (fun x : Stub d => x.1 ∈ S)).card ≤ S.card * D := by
  rw [← Fintype.card_subtype, stubCut_card]
  calc
    _ ≤ ∑ _v ∈ S, D := sum_le_sum fun v _ => hD v
    _ = _ := by simp

private theorem card_loopStubs_le (p : Pairing (Stub d)) :
    (univ.filter (fun x : Stub d => (p.val x).1 = x.1)).card ≤ defectWitnessCount d p := by
  let S : Finset (Stub d) := univ.filter (fun x : Stub d => (p.val x).1 = x.1)
  let W : Finset (LoopWitness d) := univ.filter (LoopOccurs d p)
  have he (x : S) : ∃ w ∈ W, w.1 = x.val := by
    have hx := (mem_filter.mp x.property).2
    obtain ⟨j, hj⟩ : ∃ j : Fin (d x.val.1), p.val x.val = ⟨x.val.1, j⟩ := by
      cases h : p.val x.val with
      | mk u j =>
        rw [h] at hx
        change u = x.val.1 at hx
        subst u
        exact ⟨j, rfl⟩
    have hn : j ≠ x.val.2 := fun h => p.property.2 x.val (hj.trans (by rw [h]))
    exact ⟨⟨x.val, j, hn⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  choose w hw hh using he
  let f (x : S) : W := ⟨w x, hw x⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have h := congrArg (fun z : W => z.val.1) he
    exact (hh x).symm.trans (h.trans (hh y))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact hc.trans (Nat.le_add_right _ _)

theorem legalSwitch_card_lower (p : Pairing (Stub d)) (a : Stub d) {D : ℕ} (hD : ∀ v, d v ≤ D) :
    Fintype.card (Stub d) - (2 * ((2 + 2 * D) * D) + defectWitnessCount d p) ≤
      (univ.filter (LegalSwitch p a)).card := by
  let side : Finset V := {a.1, (p.val a).1}
  let source : Finset (Stub d) := univ.filter (fun x : Stub d => x.1 ∈ side)
  let forbidden := side ∪ source.image (fun x => (p.val x).1)
  let B : Finset (Stub d) := univ.filter (fun x : Stub d => x.1 ∈ forbidden)
  let loops : Finset (Stub d) := univ.filter (fun x : Stub d => (p.val x).1 = x.1)
  let bad := B ∪ B.image p.val ∪ loops
  have hs : side.card ≤ 2 := by dsimp [side]; exact card_insert_le _ _ |>.trans (by simp)
  have hsource : source.card ≤ 2 * D := (card_stubs_at_le side hD).trans (Nat.mul_le_mul_right _ hs)
  have hforbidden : forbidden.card ≤ 2 + 2 * D :=
    (card_union_le side (source.image _)).trans (Nat.add_le_add hs (card_image_le.trans hsource))
  have hB : B.card ≤ (2 + 2 * D) * D :=
    (card_stubs_at_le forbidden hD).trans (Nat.mul_le_mul_right _ hforbidden)
  have hbad : bad.card ≤ 2 * ((2 + 2 * D) * D) + defectWitnessCount d p := by
    refine (card_union_le (B ∪ B.image p.val) loops).trans (Nat.add_le_add ?_ (card_loopStubs_le p))
    have hh := (card_union_le B (B.image p.val)).trans (Nat.add_le_add hB (card_image_le.trans hB) :
      B.card + (B.image p.val).card ≤ (2 + 2 * D) * D + (2 + 2 * D) * D)
    omega
  have hgood : badᶜ ⊆ univ.filter (LegalSwitch p a) := by
    intro b hb
    have hnb : b.1 ∉ forbidden := by
      intro hx
      exact (mem_compl.mp hb) (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩)))
    have hnp : (p.val b).1 ∉ forbidden := by
      intro hx
      apply mem_compl.mp hb
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨p.val b, mem_filter.mpr ⟨mem_univ _, hx⟩, p.property.1 b⟩))
    have hnb' : (p.val b).1 ≠ b.1 := by
      intro e
      exact (mem_compl.mp hb) (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e⟩))
    refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_, Ne.symm hnb'⟩⟩
    · intro u v hu hv he
      have hside : u.1 ∈ side := by
        rcases hu with hu | hu <;> simp [side, hu]
      have hfor : u.1 ∈ forbidden := mem_union_left _ hside
      rcases hv with hv | hv
      · exact hnb ((he.trans (congrArg (fun t : Stub d => t.1) hv)) ▸ hfor)
      · exact hnp ((he.trans (congrArg (fun t : Stub d => t.1) hv)) ▸ hfor)
    · intro x hx
      have hside : x.1 ∈ side := mem_insert.mpr (hx.imp id (fun e => mem_singleton.mpr e))
      have hfor : (p.val x).1 ∈ forbidden := mem_union_right _
        (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hside⟩, rfl⟩)
      exact ⟨fun e => hnb (e ▸ hfor), fun e => hnp (e ▸ hfor)⟩
  have h := card_le_card hgood
  rw [card_compl] at h
  exact (Nat.sub_le_sub_left hbad _).trans h

end ForwardCount

section ReverseCount

variable [Fintype V]

private noncomputable local instance pairingFintypeSwitch {β : Type*} [Fintype β] : Fintype (Pairing β) := by
  unfold Pairing
  infer_instance

abbrev IncomingSwitch (q : Pairing (Stub d)) :=
  {z : Pairing (Stub d) × Stub d × Stub d //
    BadStub z.1 z.2.1 ∧ LegalSwitch z.1 z.2.1 z.2.2 ∧ switchPairing z.1 z.2.1 z.2.2 = q}

private abbrev ReverseCode (q : Pairing (Stub d)) :=
  (Σ a : Stub d, Fin (d a.1)) ⊕ (Σ x : Stub d, Fin (d x.1) × Fin (d (q.val x).1))

private def reverseEndpoints (q : Pairing (Stub d)) : ReverseCode q → Stub d × Stub d
  | .inl ⟨a, j⟩ => (a, ⟨a.1, j⟩)
  | .inr ⟨x, i, j⟩ => (⟨x.1, i⟩, ⟨(q.val x).1, j⟩)

private noncomputable def decodeReverse (q : Pairing (Stub d)) (k : ReverseCode q) :
    Pairing (Stub d) × Stub d × Stub d :=
  let (a, c) := reverseEndpoints q k
  let b := q.val c
  (switchPairing q a b, a, b)

omit [Fintype V] in
private theorem stub_of_owner {x : Stub d} {v : V} (h : x.1 = v) :
    ∃ i : Fin (d v), x = ⟨v, i⟩ := by
  cases x with
  | mk u j =>
    change u = v at h
    subst u
    exact ⟨j, rfl⟩

omit [Fintype V] in
private theorem reverseCode_exists (q : Pairing (Stub d)) (z : IncomingSwitch q) :
    ∃ k : ReverseCode q, decodeReverse q k = z.val := by
  obtain ⟨⟨p, a, b⟩, ha, hab, rfl⟩ := z
  let q := switchPairing p a b
  have hb : q.val (p.val a) = b := (switch_recover hab).1
  have hp : switchPairing q a b = p := switchPairing_involutive a b p
  have hkey : ∃ k : ReverseCode q, reverseEndpoints q k = (a, p.val a) := by
    by_cases hloop : (p.val a).1 = a.1
    · obtain ⟨j, hj⟩ := stub_of_owner hloop
      exact ⟨.inl ⟨a, j⟩, congrArg (Prod.mk a) hj.symm⟩
    · obtain ⟨x, hx, hxa, hpx⟩ := ha.resolve_left hloop
      have hqx : q.val x = p.val x := switch_untouched x (parallel_companion_untouched hab hloop hx hxa)
      obtain ⟨i, hi⟩ := stub_of_owner hxa.symm
      have hc : (p.val a).1 = (q.val x).1 := by rw [hqx, hpx]
      obtain ⟨j, hj⟩ := stub_of_owner hc
      exact ⟨.inr ⟨x, i, j⟩, Prod.ext hi.symm hj.symm⟩
  obtain ⟨k, hk⟩ := hkey
  refine ⟨k, ?_⟩
  change decodeReverse q k = (p, a, b)
  rw [decodeReverse, hk]
  dsimp only
  rw [hb, hp]

theorem incomingSwitch_card_le (q : Pairing (Stub d)) {D : ℕ} (hD : ∀ v, d v ≤ D) :
    Fintype.card (IncomingSwitch q) ≤ Fintype.card (Stub d) * (D + D ^ 2) := by
  choose f hf using reverseCode_exists q
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf x, ← hf y, he]
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, mul_add]
  apply Nat.add_le_add
  · simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _x : Stub d, D := sum_le_sum fun x _ => hD x.1
      _ = _ := by simp
  · simp only [Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ ∑ _x : Stub d, D ^ 2 := sum_le_sum fun x _ =>
        (Nat.mul_le_mul (hD x.1) (hD (q.val x).1)).trans_eq (sq D).symm
      _ = _ := by simp

private noncomputable def defectLevel (d : V → ℕ) (k : ℕ) : Finset (Pairing (Stub d)) :=
  univ.filter (fun p => defectWitnessCount d p = k)

private noncomputable def defectAtMost (d : V → ℕ) (k : ℕ) : Finset (Pairing (Stub d)) :=
  univ.filter (fun p => defectWitnessCount d p ≤ k)

private theorem defectLevel_le (d : V → ℕ) (hD : ∀ v, d v ≤ 6)
    (hsize : 1248 ≤ Fintype.card (Stub d)) {k : ℕ} (hk : k + 1 ≤ 456) :
    (defectLevel d (k + 1)).card ≤ 84 * (defectAtMost d k).card := by
  let L := Fintype.card (Stub d)
  let A := defectLevel d (k + 1)
  let B := defectAtMost d k
  have hex (p : A) : ∃ a : Stub d, BadStub p.val a := by
    apply exists_badStub
    intro hs
    have hh := (defectWitnessCount_eq_zero_iff d p.val).mpr hs
    have hp : defectWitnessCount d p.val = k + 1 := (mem_filter.mp p.property).2
    omega
  choose a ha using hex
  let F := Σ p : A, ↥(univ.filter (LegalSwitch p.val (a p)))
  let R := Σ q : B, IncomingSwitch q.val
  let f (z : F) : R := by
    obtain ⟨p, b⟩ := z
    have hab := (mem_filter.mp b.property).2
    let q := switchPairing p.val (a p) b.val
    have hq : q ∈ B := by
      have hh := defectWitnessCount_switch_lt hab (ha p)
      change defectWitnessCount d q < defectWitnessCount d p.val at hh
      have hp : defectWitnessCount d p.val = k + 1 := (mem_filter.mp p.property).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact ⟨⟨q, hq⟩, ⟨(p.val, a p, b.val), ha p, hab, rfl⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨p,b⟩ ⟨p',b'⟩ h
    have h₁ := congrArg (fun z : R => z.2.val.1) h
    change p.val = p'.val at h₁
    have hp : p = p' := Subtype.ext h₁
    subst p'
    have h₂ := congrArg (fun z : R => z.2.val.2.2) h
    change b.val = b'.val at h₂
    exact congrArg (Sigma.mk p) (Subtype.ext h₂)
  have hc := Fintype.card_le_of_injective f hf
  have hforward : L * A.card ≤ 2 * Fintype.card F := by
    rw [Fintype.card_sigma, mul_sum]
    calc
      _ = ∑ _p : A, L := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        rw [Fintype.card_coe]
        have hl := legalSwitch_card_lower p.val (a p) hD
        have hp : defectWitnessCount d p.val = k + 1 := (mem_filter.mp p.property).2
        rw [hp] at hl
        change L - (2 * ((2 + 2 * 6) * 6) + (k + 1)) ≤ _ at hl
        change 1248 ≤ L at hsize
        omega
  have hreverse : Fintype.card R ≤ B.card * (42 * L) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _q : B, 42 * L := by
        apply sum_le_sum
        intro q _
        simpa [L, Nat.mul_comm] using incomingSwitch_card_le q.val hD
      _ = _ := by simp
  have hbal : L * A.card ≤ L * (84 * B.card) := by
    calc
      _ ≤ 2 * Fintype.card F := hforward
      _ ≤ 2 * Fintype.card R := Nat.mul_le_mul_left _ hc
      _ ≤ 2 * (B.card * (42 * L)) := Nat.mul_le_mul_left _ hreverse
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hbal (by change 0 < Fintype.card (Stub d); omega)

private theorem defectAtMost_le (d : V → ℕ) (hD : ∀ v, d v ≤ 6)
    (hsize : 1248 ≤ Fintype.card (Stub d)) (k : ℕ) (hk : k ≤ 456) :
    (defectAtMost d k).card ≤ 85 ^ k * (defectAtMost d 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : defectAtMost d (k + 1) = defectAtMost d k ∪ defectLevel d (k + 1) := by
      ext p
      simp only [defectAtMost, defectLevel, mem_filter, mem_univ, true_and, mem_union]
      omega
    rw [he, pow_succ]
    calc
      _ ≤ _ := card_union_le _ _
      _ ≤ (defectAtMost d k).card + 84 * (defectAtMost d k).card :=
        Nat.add_le_add_left (defectLevel_le d hD hsize hk) _
      _ = 85 * (defectAtMost d k).card := by ring
      _ ≤ 85 * (85 ^ k * (defectAtMost d 0).card) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by ring

theorem profile_simplePairing_lower {m : ℕ} (hm : 156 ≤ m) :
    (1 / (2 * 85 ^ (456 : ℕ)) : ℝ) ≤ simplePairingFraction (profileStubDegree m) := by
  let d := profileStubDegree m
  have hD (v : Fin (2 * m)) : d v ≤ 6 := by dsimp [d, profileStubDegree]; split <;> decide
  have hd (v : Fin (2 * m)) : 4 ≤ d v := by dsimp [d, profileStubDegree]; split <;> decide
  have hsize : 1248 ≤ Fintype.card (Stub d) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ (2 * m) * 4 := by omega
      _ = ∑ _v : Fin (2 * m), 4 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => hd v)
  have hcount := defectAtMost_le d hD hsize 456 le_rfl
  have hzero : (defectAtMost d 0).card = Nat.card {p : Pairing (Stub d) // SimplePairing p} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp [defectAtMost, defectWitnessCount_eq_zero_iff]
  have h456 : (defectAtMost d 456).card =
      Nat.card {p : Pairing (Stub d) // defectWitnessCount d p ≤ 456} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [h456, hzero] at hcount
  have hcount' : (Nat.card {p : Pairing (Stub d) // defectWitnessCount d p ≤ 456} : ℝ) ≤
      85 ^ (456 : ℕ) * (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) := by
    exact_mod_cast hcount
  have hf := profile_boundedDefectWitness_fraction (show 0 < m by omega)
  change 1 / 2 ≤ _ / (Nat.card (Pairing (Stub d)) : ℝ) at hf
  have hf' := hf.trans (div_le_div_of_nonneg_right hcount' (by positivity))
  rw [mul_div_assoc] at hf'
  change _ ≤ (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) / _
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * 85 ^ (456 : ℕ))).mpr
  have hh := mul_le_mul_of_nonneg_left hf' (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hh
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

end ReverseCount

end MO481653
