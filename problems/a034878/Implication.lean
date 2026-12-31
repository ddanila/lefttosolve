import OMAStatements.S_oeis_a034878
import «a075082-c2».Implication

/-!
Derive the full A034878 equivalence from Banthia's exponent-one classification.
The definitions here allow repeated indices as well as indices 0 and 1.
-/

namespace A034878
open OMA.S_oeis_a034878
open scoped Nat

def strip (l : List ℕ) : List ℕ := l.filter (2 ≤ ·)

theorem mem_strip {a : ℕ} {l : List ℕ} :
    a ∈ strip l ↔ a ∈ l ∧ 2 ≤ a := by
  simp [strip]

theorem prod_strip (l : List ℕ) :
    ((strip l).map Nat.factorial).prod = (l.map Nat.factorial).prod := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : 2 ≤ a
    · simp [strip, h] at ih ⊢
      exact .inl ih
    · have ha : a ! = 1 := by interval_cases a <;> rfl
      simp [strip, h, ha] at ih ⊢
      exact ih

theorem no_two : ¬ InA034878 2 := by
  rintro ⟨l, b, h⟩
  have e : (l.map Nat.factorial).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have := b a ha
    interval_cases a <;> rfl
  exact absurd (e.symm.trans h) (by decide)

theorem cancel_top {n : ℕ} (hn : 0 < n) {l : List ℕ}
    (prod : (l.map Nat.factorial).prod = n !) (top : n - 1 ∈ l) : IsJordanPolya n := by
  refine ⟨l.erase (n - 1), ?_⟩
  apply Nat.mul_left_cancel (Nat.factorial_pos (n - 1))
  rw [List.prod_map_erase Nat.factorial top, prod, mul_comm]
  simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (n - 1)

theorem forward (hc : A075082.Classification) {n : ℕ} (hn : 0 < n)
    (hi : InA034878 n) : (IsJordanPolya n ∧ n ≠ 2) ∨ n = 9 ∨ n = 10 := by
  have h2 : n ≠ 2 := fun e => no_two (e ▸ hi)
  by_cases h1 : n = 1
  · subst n
    exact .inl ⟨⟨[], rfl⟩, h2⟩
  obtain ⟨l, b, hp⟩ := hi
  by_cases h : n - 1 ∈ l
  · exact .inl ⟨cancel_top hn hp h, h2⟩
  have hb (a) (ha : a ∈ (↑(strip l) : Multiset ℕ)) : 2 ≤ a ∧ a < n - 1 := by
    obtain ⟨ha', ha2⟩ := mem_strip.mp (Multiset.mem_coe.mp ha)
    have := b a ha'
    have hne : a ≠ n - 1 := fun e => h (e ▸ ha')
    omega
  have eq : n ! = ((↑(strip l) : Multiset ℕ).map Nat.factorial).prod := by
    simpa using (prod_strip l).trans hp |>.symm
  rcases A075082.gap hc n (by omega) _ hb eq with h9 | h6 | h5 | h16
  · exact .inr (.inl h9.1)
  · exact .inr (.inr h6.1)
  · exact .inr (.inr h5.1)
  · left
    rw [h16.1]
    exact ⟨⟨[2, 2, 2, 2], by decide⟩, by decide⟩

/-- Adjoin (n−1)! to a Jordan–Pólya representation after erasing all unit factors. -/
theorem expand {n : ℕ} (hn : 0 < n) (h2 : n ≠ 2) (h : IsJordanPolya n) : InA034878 n := by
  obtain ⟨l, e⟩ := h
  have ep := (prod_strip l).trans e
  refine ⟨(n - 1) :: strip l, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have ha2 := (mem_strip.mp ha).2
      have hd : a ! ∣ n := ep ▸ List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have := A075082.distinct_bound hn h2 ha2 hd
      omega
  · rw [List.map_cons, List.prod_cons, ep, mul_comm]
    simpa only [Nat.sub_add_cancel hn] using (Nat.factorial_succ (n - 1)).symm

theorem transfer (hc : A075082.Classification) : type_of% @OMA.S_oeis_a034878.main := by
  intro n hn
  refine ⟨forward hc hn, ?_⟩
  rintro (⟨h, h2⟩ | rfl | rfl)
  · exact expand hn h2 h
  · exact ⟨[7, 3, 3, 2], by simp, by decide⟩
  · exact ⟨[7, 6], by simp, by decide⟩

theorem prime_cut {n p : ℕ} (h : IsJordanPolya n) (hp : p.Prime) (hd : p ∣ n) :
    p ! ∣ n := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨x, hx, dx⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact dvd_trans (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp dx))
    (List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- The three exceptions are genuine and the empty product covers 1. -/
theorem boundary :
    InA034878 1 ∧ IsJordanPolya 1 ∧
    ¬ InA034878 2 ∧ IsJordanPolya 2 ∧
    InA034878 9 ∧ ¬ IsJordanPolya 9 ∧ InA034878 10 ∧ ¬ IsJordanPolya 10 :=
  ⟨⟨[], by simp, rfl⟩, ⟨[], rfl⟩, no_two, ⟨[2], by decide⟩,
   ⟨[7, 3, 3, 2], by simp, by decide⟩,
   fun h => absurd (prime_cut h Nat.prime_three (by decide)) (by decide),
   ⟨[7, 6], by simp, by decide⟩,
   fun h => absurd (prime_cut h Nat.prime_five (by decide)) (by decide)⟩

#print axioms prime_cut
#print axioms boundary
#print axioms mem_strip
#print axioms prod_strip
#print axioms no_two
#print axioms cancel_top
#print axioms forward
#print axioms expand
#print axioms transfer

end A034878
