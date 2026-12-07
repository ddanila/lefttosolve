import Mathlib

namespace LTS.A376118

/-- Two lists have the same equality classes of positions. -/
def SamePattern (xs ys : List ℕ) : Prop :=
  xs.length = ys.length ∧
  ∀ i j : ℕ, i < xs.length → j < xs.length →
    (xs.getD i 0 = xs.getD j 0 ↔ ys.getD i 0 = ys.getD j 0)

private theorem getD_eq_getElem (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]

/-- Every realization of a pattern is an injective relabeling of the symbols it uses. -/
theorem samePattern_iff_relabel (xs ys : List ℕ) :
    SamePattern xs ys ↔ ∃ f : ℕ → ℕ, Set.InjOn f {d | d ∈ xs} ∧ ys = xs.map f := by
  constructor
  · intro ⟨len, h⟩
    let f := fun d => ys.getD (xs.idxOf d) 0
    have recover (i : ℕ) (hi : i < xs.length) : f xs[i] = ys.getD i 0 := by
      have idx : xs.idxOf xs[i] < xs.length :=
        List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
      apply (h _ _ idx hi).mp
      rw [getD_eq_getElem xs idx, getD_eq_getElem xs hi, List.getElem_idxOf]
    refine ⟨f, ?_, ?_⟩
    · intro a ha b hb eq
      have ia := List.idxOf_lt_length_iff.mpr (show a ∈ xs from ha)
      have ib := List.idxOf_lt_length_iff.mpr (show b ∈ xs from hb)
      have same := (h _ _ ia ib).mpr eq
      simpa only [getD_eq_getElem xs ia, getD_eq_getElem xs ib, List.getElem_idxOf] using same
    · apply List.ext_getElem (by simpa using len.symm)
      intro i hy hx
      have hi : i < xs.length := by simpa using hx
      simpa only [List.getElem_map, getD_eq_getElem ys hy] using (recover i hi).symm
  · rintro ⟨f, inj, rfl⟩
    refine ⟨by simp, ?_⟩
    intro i j hi hj
    have hi' : i < (xs.map f).length := by simpa using hi
    have hj' : j < (xs.map f).length := by simpa using hj
    rw [getD_eq_getElem xs hi, getD_eq_getElem xs hj, getD_eq_getElem _ hi',
      getD_eq_getElem _ hj']
    simp only [List.getElem_map]
    exact ⟨congrArg f, inj (List.getElem_mem hi) (List.getElem_mem hj)⟩

theorem palindrome_of_samePattern {xs ys : List ℕ} (h : SamePattern xs ys)
    (pal : xs.Palindrome) : ys.Palindrome := by
  obtain ⟨f, _, rfl⟩ := (samePattern_iff_relabel xs ys).mp h
  exact pal.map f

/-- The first occurrence of each symbol is a canonical label for its class. -/
def firstOccurrences (xs : List ℕ) : List ℕ := xs.map fun d => xs.idxOf d

private theorem idxOf_relabel (xs : List ℕ) (f : ℕ → ℕ) (d : ℕ)
    (inj : ∀ a ∈ xs, f a = f d → a = d) : (xs.map f).idxOf (f d) = xs.idxOf d := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = d
    · subst a
      simp
    · have h' : f a ≠ f d := fun e => h (inj a (by simp) e)
      rw [List.map_cons, List.idxOf_cons_ne _ h', List.idxOf_cons_ne _ h,
        ih (fun b hb => inj b (List.mem_cons_of_mem _ hb))]

theorem samePattern_iff_firstOccurrences (xs ys : List ℕ) :
    SamePattern xs ys ↔ firstOccurrences xs = firstOccurrences ys := by
  constructor
  · intro h
    obtain ⟨f, inj, rfl⟩ := (samePattern_iff_relabel xs ys).mp h
    rw [firstOccurrences, firstOccurrences, List.map_map]
    apply List.map_congr_left
    intro d hd
    exact (idxOf_relabel xs f d fun a ha => inj ha hd).symm
  · intro h
    have lifts (l : List ℕ) : SamePattern l (firstOccurrences l) := by
      exact (samePattern_iff_relabel _ _).mpr
        ⟨fun d => l.idxOf d, fun _ ha _ _ e => (List.idxOf_inj ha).mp e, rfl⟩
    obtain ⟨lx, hx⟩ := lifts xs
    obtain ⟨ly, hy⟩ := lifts ys
    rw [← h] at ly hy
    refine ⟨lx.trans ly.symm, ?_⟩
    intro i j hi hj
    exact (hx i j hi hj).trans (hy i j (by omega) (by omega)).symm

/-- Class weight is the value of the decimal mask of the class. -/
def weight (xs : List ℕ) (d : ℕ) : ℕ :=
  Nat.ofDigits 10 (xs.map fun a => if a = d then 1 else 0)

theorem value_eq_sum_weights (xs : List ℕ) (f : ℕ → ℕ) (classes : Finset ℕ)
    (cover : ∀ a ∈ xs, a ∈ classes) :
    Nat.ofDigits 10 (xs.map f) = ∑ d ∈ classes, f d * weight xs d := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    have ha := cover a (by simp)
    have ht : ∀ d ∈ xs, d ∈ classes := fun d hd => cover d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, Nat.ofDigits, weight] at ih ⊢
    rw [ih ht]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp [mul_ite, ha]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

/-- The scan can discard every realization when all class weights are divisible by 3. -/
theorem three_dvd_of_weights {xs : List ℕ} {classes : Finset ℕ} {f : ℕ → ℕ}
    (cover : ∀ a ∈ xs, a ∈ classes)
    (h : ∀ d ∈ classes, 3 ∣ weight xs d) : 3 ∣ Nat.ofDigits 10 (xs.map f) := by
  rw [value_eq_sum_weights xs f classes cover]
  exact Finset.dvd_sum fun d hd => dvd_mul_of_dvd_right (h d hd) _

/-- If all ten digits are used and their class weights have one residue modulo three,
every assignment is composite as soon as its value is greater than three. -/
theorem three_dvd_of_uniform_weights {xs : List ℕ} {classes : Finset ℕ}
    {f : ℕ → ℕ} {r : ZMod 3}
    (cover : ∀ a ∈ xs, a ∈ classes)
    (inj : Set.InjOn f (classes : Set ℕ))
    (allDigits : classes.image f = Finset.range 10)
    (uniform : ∀ d ∈ classes, (weight xs d : ZMod 3) = r) :
    3 ∣ Nat.ofDigits 10 (xs.map f) := by
  have digitSum : ∑ d ∈ classes, f d = 45 := by
    calc
      ∑ d ∈ classes, f d = ∑ d ∈ classes.image f, d := by rw [Finset.sum_image inj]
      _ = 45 := by rw [allDigits]; decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [value_eq_sum_weights xs f classes cover, Nat.cast_sum]
  simp only [Nat.cast_mul]
  calc
    ∑ d ∈ classes, (f d : ZMod 3) * weight xs d = ∑ d ∈ classes, (f d : ZMod 3) * r :=
      Finset.sum_congr rfl fun d hd => by rw [uniform d hd]
    _ = 0 := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, digitSum, show ((45 : ℕ) : ZMod 3) = 0 by decide,
        zero_mul]

/-- No even-length palindromic prime other than 11 can contribute to the count. -/
theorem even_palindromic_prime_eq_eleven {p : ℕ} (hp : p.Prime)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p)
    (even : Even (Nat.digits 10 p).length) : p = 11 := by
  have div := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) even
  rcases (Nat.dvd_prime hp).mp div with h | h
  · norm_num at h
  · exact h.symm

/-- The arithmetic and pattern conditions in the upstream term definition. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
  ∀ q : ℕ, q.Prime → SamePattern (Nat.digits 10 p) (Nat.digits 10 q) → q = p

/-- A pattern with two distinct prime realizations contributes no term. -/
theorem not_isTerm_of_two_primes {p q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (different : q ≠ r)
    (pq : SamePattern (Nat.digits 10 p) (Nat.digits 10 q))
    (pr : SamePattern (Nat.digits 10 p) (Nat.digits 10 r)) : ¬ IsTerm p := by
  intro term
  exact different ((term.2.2 q hq pq).trans (term.2.2 r hr pr).symm)

theorem isTerm_ge_ten {p : ℕ} (term : IsTerm p) : 10 ≤ p := by
  by_contra! h
  apply not_isTerm_of_two_primes Nat.prime_two Nat.prime_three (by decide)
    (p := p) ?_ ?_ term
  all_goals
    rw [Nat.digits_of_lt 10 p term.1.ne_zero h]
    apply (samePattern_iff_firstOccurrences _ _).mpr
    simp [firstOccurrences]

theorem isTerm_eleven : IsTerm 11 := by
  refine ⟨by decide, by decide, fun q hq same => ?_⟩
  have pal := palindrome_of_samePattern same (by decide)
  apply even_palindromic_prime_eq_eleven hq pal.reverse_eq
  rw [← same.1]
  decide

theorem not_isTerm_of_length_three {p : ℕ} (len : (Nat.digits 10 p).length = 3) :
    ¬ IsTerm p := by
  intro term
  obtain ⟨a, b, c, digits⟩ : ∃ a b c, Nat.digits 10 p = [a, b, c] := by
    generalize h : Nat.digits 10 p = ds at len ⊢
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ := ds <;> simp_all
  have pal := term.2.1
  rw [digits] at pal
  have ca : c = a := ((show c = a ∧ a = c by simpa using pal)).1
  subst c
  by_cases eq : a = b
  · subst b
    have value : p = 111 * a := by
      calc
        p = Nat.ofDigits 10 (Nat.digits 10 p) := (Nat.ofDigits_digits 10 p).symm
        _ = 111 * a := by rw [digits]; simp [Nat.ofDigits]; omega
    have hdiv : 3 ∣ p := ⟨37 * a, by omega⟩
    rcases (Nat.dvd_prime term.1).mp hdiv with bad | bad
    · norm_num at bad
    · have hten := isTerm_ge_ten term
      omega
  · have key : firstOccurrences (Nat.digits 10 p) = [0, 1, 0] := by
      rw [digits]
      simp [firstOccurrences, List.idxOf_cons_ne _ eq]
    have pq : SamePattern (Nat.digits 10 p) (Nat.digits 10 101) :=
      (samePattern_iff_firstOccurrences _ _).mpr (key.trans (by decide))
    have pr : SamePattern (Nat.digits 10 p) (Nat.digits 10 131) :=
      (samePattern_iff_firstOccurrences _ _).mpr (key.trans (by decide))
    exact not_isTerm_of_two_primes (by decide) (by decide) (by decide) pq pr term

theorem not_isTerm_of_length_five {p : ℕ} (len : (Nat.digits 10 p).length = 5) :
    ¬ IsTerm p := by
  intro term
  obtain ⟨a, b, c, d, e, digits⟩ : ∃ a b c d e, Nat.digits 10 p = [a, b, c, d, e] := by
    generalize h : Nat.digits 10 p = ds at len ⊢
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, tail⟩⟩⟩⟩⟩⟩ := ds <;> simp_all
  have pal := term.2.1
  rw [digits] at pal
  have ⟨hea, hdb⟩ : e = a ∧ d = b := by
    simp at pal
    exact ⟨pal.1, pal.2.1⟩
  subst e d
  have exclude (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
      (pq : firstOccurrences [a, b, c, b, a] = firstOccurrences (Nat.digits 10 q))
      (pr : firstOccurrences [a, b, c, b, a] = firstOccurrences (Nat.digits 10 r)) : False := by
    apply not_isTerm_of_two_primes hq hr hne _ _ term
    · exact (samePattern_iff_firstOccurrences _ _).mpr (digits ▸ pq)
    · exact (samePattern_iff_firstOccurrences _ _).mpr (digits ▸ pr)
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      have value : p = 11111 * a := by
        calc
          p = Nat.ofDigits 10 (Nat.digits 10 p) := (Nat.ofDigits_digits 10 p).symm
          _ = 11111 * a := by rw [digits]; simp [Nat.ofDigits]; omega
      have hdiv : 41 ∣ p := ⟨271 * a, by omega⟩
      rcases (Nat.dvd_prime term.1).mp hdiv with bad | bad
      · norm_num at bad
      · rw [← bad] at len
        exact (by decide : (Nat.digits 10 41).length ≠ 5) len
    · apply exclude 11311 11411 (by norm_num) (by norm_num) (by decide)
      all_goals
        simp [firstOccurrences, List.idxOf_cons_ne _ hac]
  · by_cases hac : a = c
    · subst c
      apply exclude 18181 32323 (by norm_num) (by norm_num) (by decide)
      all_goals
        simp [firstOccurrences, List.idxOf_cons_ne _ hab]
    · by_cases hbc : b = c
      · subst c
        apply exclude 13331 15551 (by norm_num) (by norm_num) (by decide)
        all_goals
          simp [firstOccurrences, List.idxOf_cons_ne _ hab]
      · apply exclude 10301 10501 (by norm_num) (by norm_num) (by decide)
        all_goals
          simp [firstOccurrences, List.idxOf_cons_ne _ hab, List.idxOf_cons_ne _ hac,
            List.idxOf_cons_ne _ hbc]

/-- Every term below one hundred thousand is 11. -/
theorem isTerm_below_hundred_thousand {p : ℕ} (bound : p < 100000) : IsTerm p ↔ p = 11 := by
  constructor
  · intro term
    have hhi : (Nat.digits 10 p).length ≤ 5 :=
      (Nat.digits_length_le_iff (by decide) p).mpr bound
    have hlo : 1 < (Nat.digits 10 p).length :=
      (Nat.lt_digits_length_iff (by decide) p).mpr (isTerm_ge_ten term)
    rcases Nat.even_or_odd (Nat.digits 10 p).length with even | odd
    · exact even_palindromic_prime_eq_eleven term.1 term.2.1 even
    · obtain ⟨k, hk⟩ := odd
      have h : (Nat.digits 10 p).length = 3 ∨ (Nat.digits 10 p).length = 5 := by omega
      exact False.elim (h.elim (fun h => not_isTerm_of_length_three h term)
        (fun h => not_isTerm_of_length_five h term))
  · rintro rfl
    exact isTerm_eleven

/-- An upper-bound certificate only needs to cover the keys of unique prime patterns. -/
theorem ncard_le_of_pattern_keys (bound : ℕ) (keys : Finset (List ℕ))
    (cover : ∀ p : ℕ, IsTerm p → p < bound → firstOccurrences (Nat.digits 10 p) ∈ keys) :
    Set.ncard {p : ℕ | IsTerm p ∧ p < bound} ≤ keys.card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun p : ℕ => firstOccurrences (Nat.digits 10 p))
  · intro p hp
    exact cover p hp.1 hp.2
  · intro p hp q hq same
    exact (hp.1.2.2 q hq.1.1 ((samePattern_iff_firstOccurrences _ _).mpr same)).symm

/-- The scan only has to cover odd lengths from three onward, with one extra term for 11. -/
theorem ncard_le_of_odd_pattern_keys (bound : ℕ) (keys : Finset (List ℕ))
    (cover : ∀ p : ℕ, IsTerm p → p < bound → Odd (Nat.digits 10 p).length →
      firstOccurrences (Nat.digits 10 p) ∈ keys) :
    Set.ncard {p : ℕ | IsTerm p ∧ p < bound} ≤ keys.card + 1 := by
  let extra := firstOccurrences (Nat.digits 10 11)
  calc
    Set.ncard {p : ℕ | IsTerm p ∧ p < bound} ≤ (insert extra keys).card := by
      apply ncard_le_of_pattern_keys
      intro p hp hb
      rcases Nat.even_or_odd (Nat.digits 10 p).length with even | odd
      · rw [even_palindromic_prime_eq_eleven hp.1 hp.2.1 even]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (cover p hp hb odd)
    _ ≤ keys.card + 1 := Finset.card_insert_le _ _

#print axioms samePattern_iff_relabel
#print axioms palindrome_of_samePattern
#print axioms samePattern_iff_firstOccurrences
#print axioms three_dvd_of_weights
#print axioms three_dvd_of_uniform_weights
#print axioms even_palindromic_prime_eq_eleven
#print axioms not_isTerm_of_two_primes
#print axioms isTerm_ge_ten
#print axioms isTerm_eleven
#print axioms isTerm_below_hundred_thousand
#print axioms ncard_le_of_pattern_keys
#print axioms ncard_le_of_odd_pattern_keys

end LTS.A376118
