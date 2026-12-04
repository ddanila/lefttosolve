import Mathlib

namespace MO481653

open Equiv Finset
open scoped Classical

/-- A pairing of the labelled stubs is a fixed-point-free involution. -/
def Pairing (α : Type*) :=
  {p : Perm α // Function.Involutive p ∧ ∀ x, p x ≠ x}

private def restrictPairing {α : Type*} (p : Pairing α) (s : α → Prop)
    (hs : ∀ x, s (p.val x) ↔ s x) : Pairing {x // s x} :=
  ⟨p.val.subtypePerm hs, fun x => Subtype.ext (p.property.1 x.val),
    fun x h => p.property.2 x.val (congrArg Subtype.val h)⟩

private noncomputable def gluedPairing {α : Type*} (s : α → Prop)
    (a : Pairing {x // s x}) (b : Pairing {x // ¬ s x}) :
    {p : Pairing α // ∀ x, s (p.val x) ↔ s x} := by
  let f (x : α) := if hx : s x then (a.val ⟨x, hx⟩).val else (b.val ⟨x, hx⟩).val
  have hf (x : α) : s (f x) ↔ s x := by
    by_cases hx : s x
    · dsimp only [f]
      rw [dif_pos hx]
      exact iff_of_true (a.val ⟨x, hx⟩).property hx
    · dsimp only [f]
      rw [dif_neg hx]
      exact iff_of_false (b.val ⟨x, hx⟩).property hx
  have hi : Function.Involutive f := by
    intro x
    by_cases hx : s x
    · simpa only [f, dif_pos hx, dif_pos (a.val ⟨x, hx⟩).property] using
        congrArg Subtype.val (a.property.1 ⟨x, hx⟩)
    · simpa only [f, dif_neg hx, dif_neg (b.val ⟨x, hx⟩).property] using
        congrArg Subtype.val (b.property.1 ⟨x, hx⟩)
  refine ⟨⟨hi.toPerm f, hi, ?_⟩, hf⟩
  intro x h
  change f x = x at h
  by_cases hx : s x
  · exact a.property.2 ⟨x, hx⟩ (Subtype.ext (by simpa only [f, dif_pos hx] using h))
  · exact b.property.2 ⟨x, hx⟩ (Subtype.ext (by simpa only [f, dif_neg hx] using h))

noncomputable def cutPairingEquiv {α : Type*} (s : α → Prop) :
    {p : Pairing α // ∀ x, s (p.val x) ↔ s x} ≃ (Pairing {x // s x} × Pairing {x // ¬s x}) where
  toFun p := ⟨restrictPairing p.val s p.property,
    restrictPairing p.val (fun x => ¬s x) (fun x => not_congr (p.property x))⟩
  invFun p := gluedPairing s p.1 p.2
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    by_cases s x <;> simp [gluedPairing, restrictPairing, *]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext x
      simp [gluedPairing, restrictPairing, x.property]
    · apply Subtype.ext
      ext x
      simp [gluedPairing, restrictPairing, x.property]

private theorem pairing_iff_cycleType {α : Type*} [Fintype α] {p : Perm α} {n : ℕ}
    (hn : Fintype.card α = 2 * n) :
    (Function.Involutive p ∧ ∀ x, p x ≠ x) ↔ p.cycleType = Multiset.replicate n 2 := by
  constructor
  · rintro ⟨hi, hf⟩
    have hs : p.support = univ := by ext x; simp [hf x]
    have hpow : p ^ 2 = 1 := by
      ext x
      simpa [pow_two] using hi x
    have hrep := Perm.cycleType_of_pow_prime_eq_one hpow
    have hsum := p.sum_cycleType
    rw [hs, card_univ, hn, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rwa [show p.cycleType.card = n by omega] at hrep
  · intro h
    have hpow : p ^ 2 = 1 := (Perm.pow_prime_eq_one_iff).mpr (by
      rw [h]
      exact fun _ hc => Multiset.eq_of_mem_replicate hc)
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · simpa [pow_two] using congrArg (fun q : Perm α => q x) hpow
    · have hsum := p.sum_cycleType
      rw [h, Multiset.sum_replicate, smul_eq_mul] at hsum
      have hs : p.support = univ := Finset.eq_univ_of_card _ (by omega)
      have hm : x ∈ p.support := hs.symm ▸ mem_univ x
      exact (Perm.mem_support.mp hm) hx

theorem pairing_card_mul {α : Type*} [Fintype α] {n : ℕ} (hn : Fintype.card α = 2 * n) :
    Nat.card (Pairing α) * (2 ^ n * n.factorial) = (2 * n).factorial := by
  let m := Multiset.replicate n (2 : ℕ)
  let s : Finset (Perm α) := univ.filter (fun p => p.cycleType = m)
  have he : Nat.card (Pairing α) = s.card := by
    rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card]
    change Nat.card (Pairing α) = Nat.card {p : Perm α // p ∈ s}
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp [s, m, pairing_iff_cycleType hn])
  have hc := Perm.card_of_cycleType_mul_eq α m
  change s.card * ((Fintype.card α - m.sum).factorial * m.prod *
    (∏ k ∈ m.toFinset, (m.count k).factorial)) = _ at hc
  have hp : (∏ k ∈ m.toFinset, (m.count k).factorial) = n.factorial := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [m]
    · have hset : m.toFinset = {2} := by
        ext k
        simp [m, hn.ne']
      rw [hset, prod_singleton]
      simp [m]
  rw [hp, hn] at hc
  simp only [m, Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate] at hc
  have ht : 2 * n - n * 2 = 0 := by omega
  rw [ht, Nat.factorial_zero, one_mul, ← he] at hc
  have hcond : n * 2 ≤ 2 * n ∧ ∀ k ∈ Multiset.replicate n 2, 2 ≤ k := by
    constructor
    · omega
    · intro k hk
      exact (Multiset.eq_of_mem_replicate hk).ge
  simpa only [if_pos hcond] using hc

theorem pairing_card_real {α : Type*} [Fintype α] {n : ℕ} (hn : Fintype.card α = 2 * n) :
    (Nat.card (Pairing α) : ℝ) = ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast pairing_card_mul hn

private theorem pairing_card_split_ratio {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {a b : ℕ} (ha : Fintype.card α = 2 * a) (hb : Fintype.card β = 2 * b)
    (hc : Fintype.card γ = 2 * (a + b)) :
    (Nat.card (Pairing α) : ℝ) * (Nat.card (Pairing β) : ℝ) /
        (Nat.card (Pairing γ) : ℝ) =
      ((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ) := by
  have hchoose (u v : ℕ) : ((u + v).choose u : ℝ) =
      ((u + v).factorial : ℝ) / ((u.factorial : ℝ) * (v.factorial : ℝ)) := by
    exact Nat.cast_add_choose ℝ
  rw [pairing_card_real ha, pairing_card_real hb, pairing_card_real hc, hchoose, mul_add 2,
    hchoose, pow_add]
  field_simp

theorem cutPairing_ratio {α : Type*} [Fintype α] (s : α → Prop) {a b : ℕ}
    (ha : Nat.card {x // s x} = 2 * a) (hb : Nat.card {x // ¬s x} = 2 * b) :
    (Nat.card {p : Pairing α // ∀ x, s (p.val x) ↔ s x} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ) := by
  rw [Nat.card_eq_fintype_card] at ha hb
  have hc := Fintype.card_congr (Equiv.sumCompl s).symm
  rw [Fintype.card_sum, ha, hb, ← mul_add] at hc
  rw [Nat.card_congr (cutPairingEquiv s), Nat.card_prod, Nat.cast_mul]
  exact pairing_card_split_ratio ha hb hc

/-- The pairing agrees with a prescribed pairing on the selected stubs. -/
def ExtendsPairing {α : Type*} (s : α → Prop) (q : Pairing {x // s x}) (p : Pairing α) : Prop :=
  ∀ x : {x // s x}, p.val x.val = (q.val x).val

private theorem extends_preserves {α : Type*} {s : α → Prop}
    {q : Pairing {x // s x}} {p : Pairing α} (h : ExtendsPairing s q p) (x : α) :
    s (p.val x) ↔ s x := by
  have hf (y : α) (hy : s y) : s (p.val y) := by
    rw [h ⟨y, hy⟩]
    exact (q.val ⟨y, hy⟩).property
  exact ⟨fun hx => p.property.1 x ▸ hf _ hx, hf x⟩

noncomputable def extendsPairingEquiv {α : Type*} (s : α → Prop) (q : Pairing {x // s x}) :
    {p : Pairing α // ExtendsPairing s q p} ≃ Pairing {x // ¬ s x} where
  toFun p := restrictPairing p.val (fun x => ¬s x) (fun x => not_congr (extends_preserves p.property x))
  invFun r := ⟨(gluedPairing s q r).val, by
    intro x
    simp [gluedPairing, x.property]⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    by_cases hx : s x
    · simpa [gluedPairing, hx] using (p.property ⟨x, hx⟩).symm
    · simp [gluedPairing, restrictPairing, hx]
  right_inv r := by
    apply Subtype.ext
    ext x
    simp [gluedPairing, restrictPairing, x.property]

theorem extendsPairing_card {α : Type*} (s : α → Prop) (q : Pairing {x // s x}) :
    Nat.card {p : Pairing α // ExtendsPairing s q p} = Nat.card (Pairing {x // ¬s x}) :=
  Nat.card_congr (extendsPairingEquiv s q)

theorem extendsPairing_fraction_one {α : Type*} [Fintype α] (s : α → Prop)
    (q : Pairing {x // s x}) {n : ℕ} (hn : Fintype.card α = 2 * (n + 1))
    (hc : Nat.card {x // ¬s x} = 2 * n) :
    (Nat.card {p : Pairing α // ExtendsPairing s q p} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ := by
  rw [Nat.card_eq_fintype_card] at hc
  rw [extendsPairing_card, pairing_card_real hc, pairing_card_real hn,
    show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ (2 : ℝ)]
  push_cast
  field_simp; ring

theorem extendsPairing_fraction_two {α : Type*} [Fintype α] (s : α → Prop)
    (q : Pairing {x // s x}) {n : ℕ} (hn : Fintype.card α = 2 * (n + 2))
    (hc : Nat.card {x // ¬s x} = 2 * n) :
    (Nat.card {p : Pairing α // ExtendsPairing s q p} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  rw [Nat.card_eq_fintype_card] at hc
  rw [extendsPairing_card, pairing_card_real hc, pairing_card_real hn,
    show 2 * (n + 2) = 2 * n + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ (2 * n + 1 + 1 + 1), Nat.factorial_succ (2 * n + 1 + 1),
    Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
    show n + 2 = n + 1 + 1 by omega, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
    pow_succ (2 : ℝ) (n + 1), pow_succ (2 : ℝ) n]
  push_cast
  field_simp; ring

private def pairingMap {α β : Type*} (e : α ≃ β) (p : Pairing α) : Pairing β :=
  ⟨e.symm.trans (p.val.trans e), fun x => by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [p.property.1 (e.symm x), e.apply_symm_apply],
    fun x h => p.property.2 (e.symm x) (by simpa using congrArg e.symm h)⟩

private theorem agrees_on_embedding_iff {α β : Type*} (f : β ↪ α) (q : Pairing β)
    (p : Pairing α) :
    (∀ x, p.val (f x) = f (q.val x)) ↔
      ExtendsPairing (· ∈ Set.range f) (pairingMap (Equiv.ofInjective f f.injective) q) p := by
  let e := Equiv.ofInjective f f.injective
  change _ ↔ ExtendsPairing (· ∈ Set.range f) (pairingMap e q) p
  have he (x : β) : (e x).val = f x := rfl
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := e.surjective x
    change p.val (f y) = (e (q.val (e.symm (e y)))).val
    rw [e.symm_apply_apply, he]
    exact h y
  · intro h x
    have hh := h (e x)
    change p.val (f x) = (e (q.val (e.symm (e x)))).val at hh
    rwa [e.symm_apply_apply, he] at hh

private theorem complement_range_card {α β : Type*} [Fintype α] [Fintype β]
    (f : β ↪ α) {k : ℕ} (h : Fintype.card α = Fintype.card β + k) :
    Nat.card {x : α // x ∉ Set.range f} = k := by
  have hs := Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range f))
  have hr := Fintype.card_congr (Equiv.ofInjective f f.injective)
  rw [Fintype.card_sum, ← hr, h] at hs
  rw [Nat.card_eq_fintype_card]
  omega

theorem pairing_fraction_of_one_pair {α β : Type*} [Fintype α] [Fintype β]
    (f : β ↪ α) (q : Pairing β) {n : ℕ} (hn : Fintype.card α = 2 * (n + 1))
    (hβ : Fintype.card β = 2) :
    (Nat.card {p : Pairing α // ∀ x, p.val (f x) = f (q.val x)} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (agrees_on_embedding_iff f q))]
  exact extendsPairing_fraction_one _ _ hn (complement_range_card f (by omega))

theorem pairing_fraction_of_two_pairs {α β : Type*} [Fintype α] [Fintype β]
    (f : β ↪ α) (q : Pairing β) {n : ℕ} (hn : Fintype.card α = 2 * (n + 2))
    (hβ : Fintype.card β = 4) :
    (Nat.card {p : Pairing α // ∀ x, p.val (f x) = f (q.val x)} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (agrees_on_embedding_iff f q))]
  exact extendsPairing_fraction_two _ _ hn (complement_range_card f (by omega))

theorem pairing_fraction_of_partner {α : Type*} [Fintype α] {x y : α} (hxy : x ≠ y)
    {n : ℕ} (hn : Fintype.card α = 2 * (n + 1)) :
    (Nat.card {p : Pairing α // p.val x = y} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ := by
  let f : Bool ↪ α := ⟨fun b => if b then y else x, by
    intro b c h
    cases b <;> cases c <;> simp_all⟩
  let q : Pairing Bool := ⟨Equiv.boolNot, Bool.involutive_not, by intro b; cases b <;> decide⟩
  have he (p : Pairing α) : p.val x = y ↔ ∀ b, p.val (f b) = f (q.val b) := by
    constructor
    · intro h b
      cases b
      · exact h
      · change p.val y = x
        rw [← h, p.property.1]
    · exact fun h => h false
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact pairing_fraction_of_one_pair f q hn (by decide)

theorem pairing_fraction_of_two_partners {α : Type*} [Fintype α] {x y z w : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {n : ℕ} (hn : Fintype.card α = 2 * (n + 2)) :
    (Nat.card {p : Pairing α // p.val x = y ∧ p.val z = w} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  let f : Bool × Bool ↪ α :=
    ⟨fun (a, b) => if a then (if b then w else z) else (if b then y else x), by
      rintro ⟨a,b⟩ ⟨c,e⟩ h
      cases a <;> cases b <;> cases c <;> cases e <;> simp_all⟩
  let q : Pairing (Bool × Bool) :=
    ⟨(Equiv.refl Bool).prodCongr Equiv.boolNot, by
      rintro ⟨a,b⟩; cases b <;> rfl, by
      rintro ⟨a,b⟩ h
      have hh := congrArg Prod.snd h
      cases b <;> contradiction⟩
  have he (p : Pairing α) : (p.val x = y ∧ p.val z = w) ↔
      ∀ b, p.val (f b) = f (q.val b) := by
    constructor
    · rintro ⟨h₁,h₂⟩ ⟨a,b⟩
      cases a <;> cases b
      · exact h₁
      · change p.val y = x
        rw [← h₁, p.property.1]
      · exact h₂
      · change p.val w = z
        rw [← h₂, p.property.1]
    · exact fun h => ⟨h (false, false), h (true, false)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact pairing_fraction_of_two_pairs f q hn (by decide)

end MO481653
