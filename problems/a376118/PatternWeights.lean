import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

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
#print axioms ncard_le_of_pattern_keys
#print axioms ncard_le_of_odd_pattern_keys


/-- Mirror a half word, counting its final (central) symbol once. -/
def oddMirror (half : List ℕ) : List ℕ :=
  half ++ half.dropLast.reverse

private theorem oddMirror_cons (a : ℕ) {half : List ℕ} (nonempty : half ≠ []) :
    oddMirror (a :: half) = a :: (oddMirror half ++ [a]) := by
  cases half with
  | nil => contradiction
  | cons b tail => simp [oddMirror, List.append_assoc]

theorem palindrome_exists_oddHalf {xs : List ℕ} (pal : xs.Palindrome)
    (odd : Odd xs.length) :
    ∃ half : List ℕ, xs = oddMirror half ∧ xs.length = 2 * half.length - 1 := by
  induction pal with
  | nil =>
    obtain ⟨k, hk⟩ := odd
    simp at hk
  | singleton a => exact ⟨[a], rfl, rfl⟩
  | @cons_concat a xs _ ih =>
    have innerOdd : Odd xs.length := by
      obtain ⟨k, hk⟩ := odd
      simp only [List.length_cons, List.length_append, List.length_nil] at hk
      exact ⟨k - 1, by omega⟩
    obtain ⟨half, eq, length⟩ := ih innerOdd
    have nonempty : half ≠ [] := by
      intro h
      rw [h] at eq
      obtain ⟨k, hk⟩ := innerOdd
      simp [eq, oddMirror] at hk
    refine ⟨a :: half, ?_, ?_⟩
    · rw [oddMirror_cons a nonempty, eq]
    · simp only [List.length_cons, List.length_append, List.length_nil]
      have hlen : 0 < half.length := List.length_pos_iff.mpr nonempty
      omega

/-- A new position either repeats a representative or is its own representative. -/
def nextLabels (stem : List ℕ) : List ℕ :=
  (List.range stem.length).filter (fun i => stem.getD i 0 == i) ++ [stem.length]

def canonicalWordsFrom (stem : List ℕ) : ℕ → List (List ℕ)
  | 0 => [stem]
  | length + 1 => (nextLabels stem).flatMap fun a =>
      canonicalWordsFrom (stem ++ [a]) length

def canonicalWords (length : ℕ) : List (List ℕ) :=
  canonicalWordsFrom [] length

theorem mem_canonicalWords (xs : List ℕ) : firstOccurrences xs ∈ canonicalWords xs.length := by
  let key := firstOccurrences xs
  have hlen : key.length = xs.length := by simp [key, firstOccurrences]
  have next (i : ℕ) (hi : i < xs.length) :
      key.getD i 0 ∈ nextLabels (key.take i) := by
    let d := xs[i]
    let k := xs.idxOf d
    have dmem : d ∈ xs.take (i + 1) := by
      exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [d]⟩
    have lt := ((xs.take_prefix (i + 1)).mem_iff_idxOf_lt_length d).mp dmem
    have kle : k ≤ i := by
      simp only [List.length_take] at lt
      dsimp [k]
      omega
    have htake : (key.take i).length = i := by simp [hlen, Nat.min_eq_left hi.le]
    have hkey : key.getD i 0 = k := by
      rw [getD_eq_getElem key (hlen ▸ hi)]
      simp [key, firstOccurrences, k, d]
    rw [hkey, nextLabels]
    rcases kle.eq_or_lt with same | prior
    · simp [htake, same]
    · apply List.mem_append_left
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (htake.symm ▸ prior), ?_⟩
      have hk : k < xs.length := prior.trans hi
      have hkt : k < (key.take i).length := htake.symm ▸ prior
      have eq : xs[k] = d := List.getElem_idxOf hk
      rw [getD_eq_getElem _ hkt, List.getElem_take]
      change (key[k] == k) = true
      simp only [key, firstOccurrences, List.getElem_map, eq, k, beq_self_eq_true]
  have extend (n i : ℕ) (total : i + n = xs.length) :
      key ∈ canonicalWordsFrom (key.take i) n := by
    induction n generalizing i with
    | zero =>
      have e : key.length = i := by omega
      simp [canonicalWordsFrom, ← e]
    | succ n ih =>
      have hi : i < xs.length := by omega
      apply List.mem_flatMap.mpr
      refine ⟨key.getD i 0, next i hi, ?_⟩
      rw [getD_eq_getElem key (hlen ▸ hi), ← List.take_succ_eq_append_getElem]
      exact ih (i + 1) (by omega)
  simpa [canonicalWords] using extend xs.length 0 (by omega)

private theorem oddMirror_map (half : List ℕ) (f : ℕ → ℕ) :
    oddMirror (half.map f) = (oddMirror half).map f := by
  simp only [oddMirror, List.map_append, List.map_reverse, List.map_dropLast]

/-- Every length-`2 * halfLength - 1` palindrome has a canonical key in this finite list. -/
theorem mem_oddKeys {xs : List ℕ} {halfLength : ℕ} (pos : 0 < halfLength)
    (pal : xs.Palindrome) (len : xs.length = 2 * halfLength - 1) :
    firstOccurrences xs ∈ (canonicalWords halfLength).map
      (fun half => firstOccurrences (oddMirror half)) := by
  have odd : Odd xs.length := ⟨halfLength - 1, by omega⟩
  obtain ⟨half, eq, length⟩ := palindrome_exists_oddHalf pal odd
  have halfLen : half.length = halfLength := by omega
  let f := fun a => half.idxOf a
  refine List.mem_map.mpr ⟨half.map f, ?_, ?_⟩
  · simpa only [firstOccurrences, halfLen] using mem_canonicalWords half
  · rw [oddMirror_map, ← eq]
    symm
    apply (samePattern_iff_firstOccurrences _ _).mp
    apply (samePattern_iff_relabel _ _).mpr
    refine ⟨f, ?_, rfl⟩
    intro a ha b hb same
    have mem : a ∈ half := by
      change a ∈ xs at ha
      rw [eq, oddMirror, List.mem_append, List.mem_reverse] at ha
      exact ha.elim id fun h => List.mem_of_mem_dropLast h
    exact (List.idxOf_inj mem).mp same


/-- Fuel-bounded repeated squaring with reduction at every multiplication. -/
private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
    if e = 0 then 1 % m else
      let t := modPower m fuel ((a * a) % m) (e / 2)
      if e % 2 = 0 then t else (a * t) % m

private theorem modPower_lt {m : ℕ} (hm : 0 < m) (fuel a e : ℕ) :
    modPower m fuel a e < m := by
  induction fuel generalizing a e with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel ih =>
    simp only [modPower]
    split
    · exact Nat.mod_lt _ hm
    · split
      · exact ih _ _
      · exact Nat.mod_lt _ hm

private theorem modPower_cast (m fuel a e : ℕ) (bound : e < 2 ^ fuel) :
    (modPower m fuel a e : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have : e = 0 := by simpa using bound
    simp [modPower, this, ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases zero : e = 0
    · simp [modPower, zero, ZMod.natCast_mod]
    have half : e / 2 < 2 ^ fuel := by rw [pow_succ] at bound; omega
    have t := ih ((a * a) % m) (e / 2) half
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod m), ← pow_mul] at t
    simp only [modPower, if_neg zero]
    split <;> rename_i parity
    · rw [t, show 2 * (e / 2) = e by omega]
    · rw [ZMod.natCast_mod, Nat.cast_mul, t, ← pow_succ',
        show 2 * (e / 2) + 1 = e by omega]

private theorem factorization_eq_of_not_dvd_div {m n q : ℕ}
    (mn : m ∣ n) (n0 : n ≠ 0) (hq : q.Prime) (qdvd : q ∣ n)
    (miss : ¬ m ∣ n / q) :
    m.factorization q = n.factorization q := by
  have m0 : m ≠ 0 := by
    rintro rfl
    exact n0 (zero_dvd_iff.mp mn)
  have exponents := (Nat.factorization_le_iff_dvd m0 n0).mpr mn
  refine le_antisymm (exponents q) ?_
  by_contra! less
  apply miss
  have div0 : n / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) qdvd) hq.pos).ne'
  apply (Nat.factorization_le_iff_dvd m0 div0).mp
  intro r
  rw [Nat.factorization_div qdvd, Finsupp.tsub_apply]
  by_cases eq : r = q
  · subst r
    rw [hq.factorization_self]
    omega
  · rw [hq.factorization, Finsupp.single_eq_of_ne eq, tsub_zero]
    exact exponents r

/-- A partial factor of `n - 1` exceeding `sqrt n` can certify primality.
For each prime divisor of that factor, a witness must retain its full
prime-power contribution to the order modulo every prime divisor of `n`. -/
theorem prime_of_partial_orders {n F : ℕ}
    (n1 : 1 < n) (large : n < F ^ 2) (Fdiv : F ∣ n - 1)
    (witness : ∀ q : ℕ, q.Prime → q ∣ F → ∀ r : ℕ, r.Prime → r ∣ n →
      ∃ a : ZMod r, a ^ (n - 1) = 1 ∧ a ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  by_contra hn
  let r := n.minFac
  have nr : r ∣ n := Nat.minFac_dvd n
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rsmall : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have n0 : n - 1 ≠ 0 := by omega
  have F0 : F ≠ 0 := by
    rintro rfl
    exact n0 (zero_dvd_iff.mp Fdiv)
  have r0 : r - 1 ≠ 0 := by have := rp.one_lt; omega
  have Fdr : F ∣ r - 1 := by
    apply (Nat.factorization_prime_le_iff_dvd F0 r0).mp
    intro q hq
    by_cases qF : q ∣ F
    · obtain ⟨a, power, miss⟩ := witness q hq qF r rp nr
      let : Fact r.Prime := ⟨rp⟩
      have ne : a ≠ 0 := by
        rintro rfl
        rw [zero_pow n0] at power
        exact zero_ne_one power
      have on : orderOf a ∣ n - 1 := orderOf_dvd_of_pow_eq_one power
      have or : orderOf a ∣ r - 1 :=
        orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)
      have o0 : orderOf a ≠ 0 := by
        rintro h
        rw [h] at on
        exact n0 (zero_dvd_iff.mp on)
      have eq := factorization_eq_of_not_dvd_div on n0 hq (qF.trans Fdiv)
        (fun h => miss (orderOf_dvd_iff_pow_eq_one.mp h))
      calc
        F.factorization q ≤ (n - 1).factorization q :=
          (Nat.factorization_le_iff_dvd F0 n0).mpr Fdiv q
        _ = (orderOf a).factorization q := eq.symm
        _ ≤ (r - 1).factorization q :=
          (Nat.factorization_le_iff_dvd o0 r0).mpr or q
    · rw [Nat.factorization_eq_zero_of_not_dvd qF]
      exact Nat.zero_le _
  have lt : F < r := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero r0) Fdr
    omega
  exact (not_lt_of_ge rsmall) (large.trans (Nat.pow_lt_pow_left lt (by decide)))

/-- Pocklington's criterion with independently checkable residue and gcd conditions. -/
theorem prime_of_partial_residues {n F : ℕ}
    (n1 : 1 < n) (large : n < F ^ 2) (Fdiv : F ∣ n - 1)
    (witness : ∀ q : ℕ, q.Prime → q ∣ F → ∃ a s : ℕ,
      a ^ (n - 1) ≡ 1 [MOD n] ∧ a ^ ((n - 1) / q) ≡ s [MOD n] ∧
        Nat.Coprime (s + n - 1) n) : n.Prime := by
  apply prime_of_partial_orders n1 large Fdiv
  intro q hq qF r rp rn
  obtain ⟨a, s, fermat, residue, coprime⟩ := witness q hq qF
  have : NeZero r := ⟨rp.ne_zero⟩
  have fermat' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (fermat.of_dvd rn)
  have residue' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (residue.of_dvd rn)
  push_cast at fermat' residue'
  refine ⟨(a : ZMod r), fermat', fun eq => ?_⟩
  rw [eq] at residue'
  have rzero : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rn
  have cast : ((s + n - 1 : ℕ) : ZMod r) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ← residue', rzero, add_zero, Nat.cast_one, sub_self]
  have dvd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp cast) rn
  rw [show (s + n - 1).gcd n = 1 from coprime] at dvd
  exact rp.not_dvd_one dvd

private theorem modEq_of_modPower {n a e s : ℕ} (bound : e < 2 ^ 80)
    (computed : modPower n 80 a e = s) : a ^ e ≡ s [MOD n] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow, ← modPower_cast n 80 a e bound, computed]

#print axioms prime_of_partial_orders
#print axioms prime_of_partial_residues

/-- Check the factorization of `p - 1` and a witness of order `p - 1`. -/
private theorem certifiedPrime (p a : ℕ) (fs : List ℕ)
    (bounds : 1 < p ∧ p < 2 ^ 80) (prod : fs.prod = p - 1)
    (primes : ∀ q ∈ fs, q.Prime)
    (fermat : modPower p 80 a (p - 1) = 1)
    (orders : fs.all (fun q => modPower p 80 a ((p - 1) / q) != 1) = true) :
    p.Prime := by
  have pos : 1 < p := bounds.1
  let : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← modPower_cast p 80 a (p - 1) (by have := bounds.2; omega), fermat, Nat.cast_one]
  · intro q hq qdiv eq
    have mem : q ∈ fs :=
      mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
        (fun r hr => Nat.prime_iff.mp (primes r hr)) (prod.symm ▸ qdiv)
    have hne := List.all_eq_true.mp orders q mem
    have expBound : (p - 1) / q < 2 ^ 80 :=
      (Nat.div_le_self ..).trans_lt (by have := bounds.2; omega)
    rw [← modPower_cast _ _ _ _ expBound] at eq
    have residue : modPower p 80 a ((p - 1) / q) = 1 := by
      have reduced := modPower_lt (m := p) (by omega) 80 a ((p - 1) / q)
      have value := congrArg ZMod.val eq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt reduced, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt pos] at value
      exact value
    simp [residue] at hne

private structure PrimeNode where
  value : ℕ
  base : ℕ
  parents : List ℕ
  deriving Inhabited

private def nodeAt (nodes : Array PrimeNode) (i : ℕ) : PrimeNode := nodes[i]!

/-- Check a full Lucas certificate or a partial Pocklington certificate. -/
private def primeCheck (p a : ℕ) (fs : List ℕ) : Bool :=
  let product := fs.prod
  decide (1 < p ∧ p < 2 ^ 80) && modPower p 80 a (p - 1) == 1 &&
    (if product == p - 1 then
      fs.all (fun q => modPower p 80 a ((p - 1) / q) != 1)
    else
      decide (p < product ^ 2 ∧ product ∣ p - 1) &&
        fs.all (fun q => decide (Nat.Coprime (modPower p 80 a ((p - 1) / q) + p - 1) p)))

private theorem primeCheck_sound {p a : ℕ} {fs : List ℕ}
    (primes : ∀ q ∈ fs, q.Prime) (checked : primeCheck p a fs = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨⟨bounds, fermat⟩, data⟩ := checked
  split at data <;> rename_i eq
  · exact certifiedPrime p a fs bounds eq primes fermat data
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at data
    obtain ⟨⟨large, divides⟩, coprime⟩ := data
    apply prime_of_partial_residues bounds.1 large divides
    intro q hq qdiv
    have mem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (primes r hr)) qdiv
    have e : p - 1 < 2 ^ 80 := (Nat.sub_le _ _).trans_lt bounds.2
    exact ⟨a, modPower p 80 a ((p - 1) / q),
      modEq_of_modPower e fermat,
      modEq_of_modPower ((Nat.div_le_self ..).trans_lt e) rfl,
      decide_eq_true_eq.mp (List.all_eq_true.mp coprime q mem)⟩

private def nodeCheckWith (atIndex : ℕ → PrimeNode) (i : ℕ) : Bool :=
  let n := atIndex i
  n.value == 2 ||
    (n.parents.all (· < i) && primeCheck n.value n.base
      (n.parents.map fun j => (atIndex j).value))

private theorem nodes_prime_with (atIndex : ℕ → PrimeNode) (size : ℕ)
    (checks : (List.range size).all (nodeCheckWith atIndex) = true)
    (i : ℕ) (valid : i < size) : (atIndex i).value.Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok := List.all_eq_true.mp checks i (List.mem_range.mpr valid)
    simp only [nodeCheckWith, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    rcases ok with two | ⟨parents, check⟩
    · rw [two]
      exact Nat.prime_two
    · refine primeCheck_sound ?_ check
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hji := decide_eq_true_eq.mp (List.all_eq_true.mp parents j hj)
      exact ih j hji (hji.trans valid)


private def nodeCheck (nodes : Array PrimeNode) : ℕ → Bool := nodeCheckWith (nodeAt nodes)

private theorem nodes_prime (nodes : Array PrimeNode)
    (checks : (List.range nodes.size).all (nodeCheck nodes) = true)
    (i : ℕ) (valid : i < nodes.size) : (nodeAt nodes i).value.Prime :=
  nodes_prime_with (nodeAt nodes) nodes.size checks i valid

/-- Partial-factor certificates for two witnesses sharing a three-class pattern
and a third prime certified using only factors below 997. -/
private def partialExamples : Array PrimeNode := #[
  ⟨2, 0, []⟩,
  ⟨3, 2, [0]⟩,
  ⟨5, 2, [0, 0]⟩,
  ⟨7, 3, [0, 1]⟩,
  ⟨11, 2, [0, 2]⟩,
  ⟨17, 3, [0, 0, 0, 0]⟩,
  ⟨19, 2, [0, 1, 1]⟩,
  ⟨23, 5, [0, 4]⟩,
  ⟨31, 3, [0, 1, 2]⟩,
  ⟨41, 6, [0, 0, 0, 2]⟩,
  ⟨43, 3, [0, 1, 3]⟩,
  ⟨89, 3, [0, 0, 0, 4]⟩,
  ⟨101, 2, [0, 0, 2, 2]⟩,
  ⟨137, 3, [0, 0, 0, 5]⟩,
  ⟨151, 6, [0, 1, 2, 2]⟩,
  ⟨173, 2, [0, 0, 10]⟩,
  ⟨179, 2, [0, 11]⟩,
  ⟨199, 3, [0, 1, 1, 4]⟩,
  ⟨347, 2, [0, 15]⟩,
  ⟨571, 3, [0, 1, 2, 6]⟩,
  ⟨809, 3, [0, 0, 0, 12]⟩,
  ⟨823, 3, [0, 1, 13]⟩,
  ⟨1453, 2, [0, 0, 1, 4, 4]⟩,
  ⟨13187, 2, [0, 6, 18]⟩,
  ⟨1734883, 3, [0, 1, 17, 22]⟩,
  ⟨63747583, 3, [0, 1, 7, 19, 20]⟩,
  ⟨10510501150005110501501, 2, [0, 0, 2, 2, 2, 4, 25]⟩,
  ⟨10710701170007110701701, 2, [0, 0, 2, 2, 23, 24]⟩,
  ⟨72906729067276092760927, 6, [0, 1, 3, 4, 8, 9, 14, 16, 21]⟩]

private theorem partialExamples_checked :
    (List.range partialExamples.size).all (nodeCheck partialExamples) = true := by
  decide +kernel

theorem recursive_example_prime : Nat.Prime 10510501150005110501501 :=
  nodes_prime partialExamples partialExamples_checked 26 (by decide)

theorem recursive_companion_prime : Nat.Prime 10710701170007110701701 :=
  nodes_prime partialExamples partialExamples_checked 27 (by decide)

theorem example_large_palindrome_prime : Nat.Prime 72906729067276092760927 :=
  nodes_prime partialExamples partialExamples_checked 28 (by decide)

/-- The two recursively certified primes exclude every realization of this pattern. -/
theorem not_isTerm_of_recursive_example {p : ℕ}
    (matchKey : SamePattern (Nat.digits 10 p) (Nat.digits 10 10510501150005110501501)) :
    ¬ IsTerm p := by
  apply not_isTerm_of_two_primes recursive_example_prime recursive_companion_prime (by decide)
    matchKey
  apply (samePattern_iff_firstOccurrences _ _).mpr
  exact ((samePattern_iff_firstOccurrences _ _).mp matchKey).trans (by decide)

#print axioms not_isTerm_of_recursive_example
#print axioms example_large_palindrome_prime

private def divisorKey (key : List ℕ) (d : ℕ) : Prop :=
  1 < d ∧ d < 10 ^ (key.length - 1) ∧
  ∀ c ∈ List.range key.length, weight key c % d = 0

private instance (key : List ℕ) (d : ℕ) : Decidable (divisorKey key d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ c ∈ List.range key.length, _))

private theorem not_isTerm_of_divisorKey {p d : ℕ}
    (term : IsTerm p) (h : divisorKey (firstOccurrences (Nat.digits 10 p)) d) : False := by
  let digits := Nat.digits 10 p
  let key := firstOccurrences digits
  have length : key.length = digits.length := by simp [key, firstOccurrences]
  have positive : 0 < digits.length := by
    have := isTerm_ge_ten term
    have lh : 1 < digits.length :=
      (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) p).mpr this
    exact Nat.zero_lt_one.trans lh
  have size : 10 ^ (key.length - 1) ≤ p := by
    apply (Nat.lt_digits_length_iff (by decide) p).mp
    change key.length - 1 < digits.length
    omega
  have forward : SamePattern digits key := by
    apply (samePattern_iff_relabel _ _).mpr
    exact ⟨fun a => digits.idxOf a, fun _ ha _ _ e => (List.idxOf_inj ha).mp e, rfl⟩
  have backward : SamePattern key digits := by
    exact (samePattern_iff_firstOccurrences _ _).mpr
      ((samePattern_iff_firstOccurrences _ _).mp forward).symm
  obtain ⟨f, _, eq⟩ := (samePattern_iff_relabel _ _).mp backward
  have cover : ∀ a ∈ key, a ∈ Finset.range key.length := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact Finset.mem_range.mpr (length.symm ▸ List.idxOf_lt_length_iff.mpr hb)
  have dvd : d ∣ p := by
    rw [← Nat.ofDigits_digits 10 p]
    change d ∣ Nat.ofDigits 10 digits
    rw [eq, value_eq_sum_weights key f _ cover]
    exact Finset.dvd_sum fun c hc => dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero (h.2.2 c (by simpa using hc))) _
  have dgt : 1 < d := h.1
  have dlt : d < p := h.2.1.trans_le size
  rcases (Nat.dvd_prime term.1).mp dvd with one | equal <;> omega

private def primePairKey (key : List ℕ) (w : ℕ × ℕ) : Prop :=
  w.1 ≠ w.2 ∧ key = firstOccurrences (Nat.digits 10 w.1) ∧
    key = firstOccurrences (Nat.digits 10 w.2)

private instance (key : List ℕ) (w : ℕ × ℕ) : Decidable (primePairKey key w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def excludedKey (pairs : List (ℕ × ℕ)) (key : List ℕ) : Bool :=
  ([3, 41, 239] : List ℕ).any (fun d => decide (divisorKey key d)) ||
    pairs.any (fun w => decide (primePairKey key w))

private theorem no_term_of_checked_keys {p half : ℕ} (hhalf : 0 < half)
    (len : (Nat.digits 10 p).length = 2 * half - 1)
    (pairs : List (ℕ × ℕ)) (primes : ∀ w ∈ pairs, w.1.Prime ∧ w.2.Prime)
    (coverage : ((canonicalWords half).map (fun h => firstOccurrences (oddMirror h))).all
      (excludedKey pairs) = true) : ¬ IsTerm p := by
  intro term
  have mem := mem_oddKeys hhalf (List.Palindrome.of_reverse_eq term.2.1) len
  have covered := List.all_eq_true.mp coverage _ mem
  simp only [excludedKey, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at covered
  rcases covered with ⟨d, _, div⟩ | ⟨pair, hp, distinct, q, r⟩
  · exact not_isTerm_of_divisorKey term div
  · have prime := primes pair hp
    exact not_isTerm_of_two_primes prime.1 prime.2 distinct
      ((samePattern_iff_firstOccurrences _ _).mpr q)
      ((samePattern_iff_firstOccurrences _ _).mpr r) term
private def prefixNodes : Array PrimeNode := #[
  ⟨2, 0, []⟩,
  ⟨3, 2, [0]⟩,
  ⟨5, 2, [0, 0]⟩,
  ⟨7, 3, [0, 1]⟩,
  ⟨11, 2, [0, 2]⟩,
  ⟨13, 2, [0, 0, 1]⟩,
  ⟨17, 3, [0, 0, 0, 0]⟩,
  ⟨19, 2, [0, 1, 1]⟩,
  ⟨23, 5, [0, 4]⟩,
  ⟨29, 2, [0, 0, 3]⟩,
  ⟨31, 3, [0, 1, 2]⟩,
  ⟨37, 2, [0, 0, 1, 1]⟩,
  ⟨41, 6, [0, 0, 0, 2]⟩,
  ⟨43, 3, [0, 1, 3]⟩,
  ⟨47, 5, [0, 8]⟩,
  ⟨53, 2, [0, 0, 5]⟩,
  ⟨59, 2, [0, 9]⟩,
  ⟨61, 2, [0, 0, 1, 2]⟩,
  ⟨67, 2, [0, 1, 4]⟩,
  ⟨71, 7, [0, 2, 3]⟩,
  ⟨73, 5, [0, 0, 0, 1, 1]⟩,
  ⟨79, 3, [0, 1, 5]⟩,
  ⟨83, 2, [0, 12]⟩,
  ⟨89, 3, [0, 0, 0, 4]⟩,
  ⟨97, 5, [0, 0, 0, 0, 0, 1]⟩,
  ⟨101, 2, [0, 0, 2, 2]⟩,
  ⟨103, 5, [0, 1, 6]⟩,
  ⟨107, 2, [0, 15]⟩,
  ⟨109, 6, [0, 0, 1, 1, 1]⟩,
  ⟨127, 3, [0, 1, 1, 3]⟩,
  ⟨131, 2, [0, 2, 5]⟩,
  ⟨137, 3, [0, 0, 0, 6]⟩,
  ⟨139, 2, [0, 1, 8]⟩,
  ⟨149, 2, [0, 0, 11]⟩,
  ⟨151, 6, [0, 1, 2, 2]⟩,
  ⟨163, 2, [0, 1, 1, 1, 1]⟩,
  ⟨173, 2, [0, 0, 13]⟩,
  ⟨179, 2, [0, 23]⟩,
  ⟨181, 2, [0, 0, 1, 1, 2]⟩,
  ⟨193, 5, [0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨199, 3, [0, 1, 1, 4]⟩,
  ⟨211, 2, [0, 1, 2, 3]⟩,
  ⟨223, 3, [0, 1, 11]⟩,
  ⟨233, 3, [0, 0, 0, 9]⟩,
  ⟨239, 7, [0, 3, 6]⟩,
  ⟨241, 7, [0, 0, 0, 0, 1, 2]⟩,
  ⟨251, 6, [0, 2, 2, 2]⟩,
  ⟨257, 3, [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨263, 5, [0, 30]⟩,
  ⟨269, 2, [0, 0, 18]⟩,
  ⟨271, 6, [0, 1, 1, 1, 2]⟩,
  ⟨277, 5, [0, 0, 1, 8]⟩,
  ⟨281, 3, [0, 0, 0, 2, 3]⟩,
  ⟨283, 3, [0, 1, 14]⟩,
  ⟨311, 17, [0, 2, 10]⟩,
  ⟨359, 7, [0, 37]⟩,
  ⟨367, 6, [0, 1, 17]⟩,
  ⟨409, 21, [0, 0, 0, 1, 6]⟩,
  ⟨421, 2, [0, 0, 1, 2, 3]⟩,
  ⟨433, 5, [0, 0, 0, 0, 1, 1, 1]⟩,
  ⟨443, 2, [0, 5, 6]⟩,
  ⟨461, 2, [0, 0, 2, 8]⟩,
  ⟨467, 2, [0, 43]⟩,
  ⟨479, 13, [0, 44]⟩,
  ⟨503, 5, [0, 46]⟩,
  ⟨541, 2, [0, 0, 1, 1, 1, 2]⟩,
  ⟨547, 2, [0, 1, 3, 5]⟩,
  ⟨563, 2, [0, 52]⟩,
  ⟨577, 5, [0, 0, 0, 0, 0, 0, 1, 1]⟩,
  ⟨593, 3, [0, 0, 0, 0, 11]⟩,
  ⟨599, 7, [0, 5, 8]⟩,
  ⟨607, 3, [0, 1, 25]⟩,
  ⟨631, 3, [0, 1, 1, 2, 3]⟩,
  ⟨641, 3, [0, 0, 0, 0, 0, 0, 0, 2]⟩,
  ⟨673, 5, [0, 0, 0, 0, 0, 1, 3]⟩,
  ⟨683, 5, [0, 4, 10]⟩,
  ⟨727, 5, [0, 1, 4, 4]⟩,
  ⟨733, 6, [0, 0, 1, 17]⟩,
  ⟨743, 5, [0, 3, 15]⟩,
  ⟨757, 2, [0, 0, 1, 1, 1, 3]⟩,
  ⟨761, 6, [0, 0, 0, 2, 7]⟩,
  ⟨809, 3, [0, 0, 0, 25]⟩,
  ⟨811, 3, [0, 1, 1, 1, 1, 2]⟩,
  ⟨829, 2, [0, 0, 1, 1, 8]⟩,
  ⟨883, 2, [0, 1, 1, 3, 3]⟩,
  ⟨1021, 10, [0, 0, 1, 2, 6]⟩,
  ⟨1031, 14, [0, 2, 26]⟩,
  ⟨1049, 3, [0, 0, 0, 30]⟩,
  ⟨1061, 2, [0, 0, 2, 15]⟩,
  ⟨1097, 3, [0, 0, 0, 31]⟩,
  ⟨1153, 5, [0, 0, 0, 0, 0, 0, 0, 1, 1]⟩,
  ⟨1187, 2, [0, 69]⟩,
  ⟨1231, 3, [0, 1, 2, 12]⟩,
  ⟨1237, 2, [0, 0, 1, 26]⟩,
  ⟨1259, 2, [0, 6, 11]⟩,
  ⟨1283, 2, [0, 73]⟩,
  ⟨1429, 6, [0, 0, 1, 3, 6]⟩,
  ⟨1487, 5, [0, 78]⟩,
  ⟨1579, 3, [0, 1, 48]⟩,
  ⟨1619, 2, [0, 81]⟩,
  ⟨1657, 11, [0, 0, 0, 1, 1, 8]⟩,
  ⟨1801, 11, [0, 0, 0, 1, 1, 2, 2]⟩,
  ⟨1951, 3, [0, 1, 2, 2, 5]⟩,
  ⟨2063, 5, [0, 86]⟩,
  ⟨2111, 7, [0, 2, 41]⟩,
  ⟨2309, 2, [0, 0, 68]⟩,
  ⟨2659, 2, [0, 1, 60]⟩,
  ⟨2693, 2, [0, 0, 74]⟩,
  ⟨2753, 3, [0, 0, 0, 0, 0, 0, 13]⟩,
  ⟨2789, 2, [0, 0, 6, 12]⟩,
  ⟨3109, 6, [0, 0, 1, 3, 11]⟩,
  ⟨3347, 2, [0, 3, 44]⟩,
  ⟨3433, 5, [0, 0, 0, 1, 4, 5]⟩,
  ⟨3847, 5, [0, 1, 73]⟩,
  ⟨3943, 3, [0, 1, 1, 1, 20]⟩,
  ⟨4127, 5, [0, 103]⟩,
  ⟨4327, 3, [0, 1, 3, 26]⟩,
  ⟨4519, 3, [0, 1, 1, 46]⟩,
  ⟨4523, 5, [0, 3, 6, 7]⟩,
  ⟨4649, 3, [0, 0, 0, 3, 22]⟩,
  ⟨5077, 2, [0, 0, 1, 1, 1, 14]⟩,
  ⟨5303, 5, [0, 4, 45]⟩,
  ⟨5387, 2, [0, 107]⟩,
  ⟨5477, 2, [0, 0, 11, 11]⟩,
  ⟨6089, 3, [0, 0, 0, 80]⟩,
  ⟨7321, 7, [0, 0, 0, 1, 2, 17]⟩,
  ⟨7753, 10, [0, 0, 0, 1, 6, 7]⟩,
  ⟨7951, 6, [0, 1, 2, 2, 15]⟩,
  ⟨8009, 3, [0, 0, 0, 3, 4, 5]⟩,
  ⟨8969, 3, [0, 0, 0, 7, 16]⟩,
  ⟨9463, 3, [0, 1, 7, 22]⟩,
  ⟨9661, 2, [0, 0, 1, 2, 3, 8]⟩,
  ⟨9829, 10, [0, 0, 1, 1, 1, 3, 5]⟩,
  ⟨10061, 3, [0, 0, 2, 64]⟩,
  ⟨10151, 7, [0, 2, 2, 3, 9]⟩,
  ⟨10211, 6, [0, 2, 85]⟩,
  ⟨10301, 2, [0, 0, 2, 2, 26]⟩,
  ⟨10501, 2, [0, 0, 1, 2, 2, 2, 3]⟩,
  ⟨11131, 2, [0, 1, 2, 3, 15]⟩,
  ⟨11311, 3, [0, 1, 2, 5, 9]⟩,
  ⟨11411, 7, [0, 2, 3, 35]⟩,
  ⟨11897, 3, [0, 0, 0, 97]⟩,
  ⟨12037, 5, [0, 0, 1, 6, 16]⟩,
  ⟨12101, 3, [0, 0, 2, 2, 4, 4]⟩,
  ⟨12379, 2, [0, 1, 103]⟩,
  ⟨12611, 2, [0, 2, 5, 24]⟩,
  ⟨13331, 2, [0, 2, 10, 13]⟩,
  ⟨15551, 7, [0, 2, 2, 54]⟩,
  ⟨15773, 2, [0, 0, 114]⟩,
  ⟨16619, 2, [0, 3, 91]⟩,
  ⟨17627, 2, [0, 3, 94]⟩,
  ⟨17939, 2, [0, 129]⟩,
  ⟨18181, 2, [0, 0, 1, 1, 2, 25]⟩,
  ⟨20707, 5, [0, 1, 3, 6, 9]⟩,
  ⟨21713, 3, [0, 0, 0, 0, 8, 16]⟩,
  ⟨23369, 3, [0, 0, 0, 8, 29]⟩,
  ⟨25601, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2]⟩,
  ⟨26501, 2, [0, 0, 2, 2, 2, 15]⟩,
  ⟨26591, 22, [0, 2, 106]⟩,
  ⟨29251, 2, [0, 1, 1, 2, 2, 2, 5]⟩,
  ⟨32323, 2, [0, 1, 122]⟩,
  ⟨33377, 5, [0, 0, 0, 0, 0, 3, 33]⟩,
  ⟨33569, 3, [0, 0, 0, 0, 0, 87]⟩,
  ⟨33589, 2, [0, 0, 1, 1, 1, 54]⟩,
  ⟨36637, 5, [0, 0, 1, 13, 19]⟩,
  ⟨36671, 13, [0, 2, 7, 39]⟩,
  ⟨37897, 5, [0, 0, 0, 1, 98]⟩,
  ⟨42407, 5, [0, 3, 5, 43]⟩,
  ⟨42643, 2, [0, 1, 1, 8, 26]⟩,
  ⟨43271, 13, [0, 2, 116]⟩,
  ⟨45191, 11, [0, 2, 117]⟩,
  ⟨48571, 2, [0, 1, 2, 99]⟩,
  ⟨56779, 2, [0, 1, 130]⟩,
  ⟨63131, 2, [0, 2, 16, 27]⟩,
  ⟨64091, 2, [0, 2, 5, 6, 9]⟩,
  ⟨79231, 3, [0, 1, 2, 7, 32]⟩,
  ⟨84401, 3, [0, 0, 0, 0, 2, 2, 41]⟩,
  ⟨85009, 13, [0, 0, 0, 0, 1, 3, 4, 8]⟩,
  ⟨94343, 5, [0, 13, 89]⟩,
  ⟨100999, 3, [0, 1, 1, 10, 38]⟩,
  ⟨112289, 3, [0, 0, 0, 0, 0, 4, 4, 9]⟩,
  ⟨127979, 2, [0, 17, 87]⟩,
  ⟨131113, 5, [0, 0, 0, 1, 1, 1, 71]⟩,
  ⟨143513, 3, [0, 0, 0, 151]⟩,
  ⟨153649, 7, [0, 0, 0, 0, 1, 1, 4, 24]⟩,
  ⟨168803, 2, [0, 176]⟩,
  ⟨194017, 5, [0, 0, 0, 0, 0, 1, 13, 14]⟩,
  ⟨234769, 7, [0, 0, 0, 0, 1, 18, 20]⟩,
  ⟨265151, 19, [0, 2, 2, 121]⟩,
  ⟨336767, 7, [0, 8, 125]⟩,
  ⟨337607, 5, [0, 185]⟩,
  ⟨339257, 3, [0, 0, 0, 167]⟩,
  ⟨340037, 2, [0, 0, 177]⟩,
  ⟨358681, 13, [0, 0, 0, 1, 2, 3, 3, 17]⟩,
  ⟨511361, 6, [0, 0, 0, 0, 0, 0, 0, 2, 6, 14]⟩,
  ⟨530303, 5, [0, 188]⟩,
  ⟨534101, 10, [0, 0, 2, 2, 3, 3, 28]⟩,
  ⟨540509, 2, [0, 0, 35, 83]⟩,
  ⟨605051, 2, [0, 2, 2, 143]⟩,
  ⟨643523, 2, [0, 4, 159]⟩,
  ⟨889657, 7, [0, 0, 0, 1, 7, 102]⟩,
  ⟨1003001, 3, [0, 0, 0, 2, 2, 2, 6, 16]⟩,
  ⟨1008001, 13, [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 3]⟩,
  ⟨1022201, 3, [0, 0, 0, 2, 2, 7, 49]⟩,
  ⟨1028201, 3, [0, 0, 0, 2, 2, 15, 24]⟩,
  ⟨1033033, 5, [0, 0, 0, 1, 3, 4, 5, 13]⟩,
  ⟨1035301, 24, [0, 0, 1, 2, 2, 3, 6, 9]⟩,
  ⟨1055501, 3, [0, 0, 2, 2, 2, 104]⟩,
  ⟨1114111, 3, [0, 1, 1, 2, 144]⟩,
  ⟨1117111, 3, [0, 1, 2, 8, 99]⟩,
  ⟨1120211, 2, [0, 2, 3, 5, 92]⟩,
  ⟨1123211, 6, [0, 2, 4, 135]⟩,
  ⟨1177711, 3, [0, 1, 2, 11, 88]⟩,
  ⟨1201021, 2, [0, 0, 1, 2, 11, 65]⟩,
  ⟨1210103, 5, [0, 198]⟩,
  ⟨1212121, 23, [0, 0, 0, 1, 1, 2, 3, 5, 11]⟩,
  ⟨1215121, 7, [0, 0, 0, 0, 1, 2, 17, 22]⟩,
  ⟨1218121, 34, [0, 0, 0, 1, 2, 134]⟩,
  ⟨1221221, 2, [0, 0, 2, 3, 4, 5, 17]⟩,
  ⟨1242421, 6, [0, 0, 1, 2, 153]⟩,
  ⟨1262621, 3, [0, 0, 2, 173]⟩,
  ⟨1272049, 17, [0, 0, 0, 0, 1, 157]⟩,
  ⟨1281821, 3, [0, 0, 2, 174]⟩,
  ⟨1311131, 2, [0, 2, 182]⟩,
  ⟨1333331, 2, [0, 2, 34, 84]⟩,
  ⟨1411141, 2, [0, 0, 1, 2, 9, 82]⟩,
  ⟨1444441, 26, [0, 0, 0, 1, 2, 142]⟩,
  ⟨1551551, 7, [0, 2, 2, 3, 4, 5, 10]⟩,
  ⟨1616161, 17, [0, 0, 0, 0, 0, 1, 2, 3, 5, 11]⟩,
  ⟨1640263, 5, [0, 1, 5, 6, 93]⟩,
  ⟨3343433, 3, [0, 0, 0, 38, 105]⟩,
  ⟨3353533, 5, [0, 0, 1, 3, 5, 11, 22]⟩,
  ⟨3796277, 3, [0, 0, 4, 7, 7, 44]⟩,
  ⟨6145961, 6, [0, 0, 0, 2, 184]⟩,
  ⟨7722277, 5, [0, 0, 1, 199]⟩,
  ⟨9094409, 3, [0, 0, 0, 10, 165]⟩,
  ⟨11105011, 7, [0, 1, 1, 2, 3, 150]⟩,
  ⟨11217121, 7, [0, 0, 0, 0, 0, 1, 2, 155]⟩,
  ⟨11449441, 14, [0, 0, 0, 0, 0, 1, 1, 2, 127]⟩,
  ⟨19999999, 3, [0, 1, 1, 44, 119]⟩,
  ⟨100030001, 3, [0, 0, 0, 0, 2, 2, 2, 2, 3, 96]⟩,
  ⟨100050001, 11, [0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 8, 9]⟩,
  ⟨100111001, 3, [0, 0, 0, 2, 2, 2, 4, 7, 63]⟩,
  ⟨100131001, 41, [0, 0, 0, 1, 2, 2, 2, 161]⟩,
  ⟨100161001, 7, [0, 0, 0, 1, 1, 2, 2, 2, 10, 55]⟩,
  ⟨100404001, 14, [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 109]⟩,
  ⟨100656001, 7, [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 43]⟩,
  ⟨100707001, 7, [0, 0, 0, 1, 2, 2, 2, 162]⟩,
  ⟨100767001, 7, [0, 0, 0, 1, 2, 2, 2, 163]⟩,
  ⟨100888001, 3, [0, 0, 0, 0, 0, 0, 2, 2, 2, 145]⟩,
  ⟨100999001, 3, [0, 0, 0, 2, 2, 2, 179]⟩,
  ⟨101030101, 6, [0, 0, 1, 2, 2, 189]⟩,
  ⟨101060101, 2, [0, 0, 1, 1, 2, 2, 180]⟩,
  ⟨101141101, 2, [0, 0, 1, 1, 2, 2, 28, 86]⟩,
  ⟨101171101, 7, [0, 0, 1, 2, 2, 67, 70]⟩,
  ⟨101282101, 2, [0, 0, 1, 2, 2, 190]⟩,
  ⟨101292101, 2, [0, 0, 2, 2, 3, 5, 138]⟩,
  ⟨101414101, 7, [0, 0, 1, 2, 2, 25, 111]⟩,
  ⟨101616101, 2, [0, 0, 2, 2, 25, 133]⟩,
  ⟨101777101, 6, [0, 0, 1, 2, 2, 191]⟩,
  ⟨101999101, 10, [0, 0, 1, 2, 2, 3, 171]⟩,
  ⟨102040201, 22, [0, 0, 0, 1, 1, 2, 2, 22, 75]⟩,
  ⟨102070201, 22, [0, 0, 0, 1, 2, 2, 54, 66]⟩,
  ⟨102202201, 14, [0, 0, 0, 1, 1, 2, 2, 172]⟩,
  ⟨102232201, 38, [0, 0, 0, 1, 2, 2, 3, 25, 45]⟩,
  ⟨102272201, 6, [0, 0, 0, 2, 2, 194]⟩,
  ⟨102343201, 34, [0, 0, 0, 0, 0, 1, 2, 2, 168]⟩,
  ⟨102383201, 6, [0, 0, 0, 0, 0, 2, 2, 181]⟩,
  ⟨102515201, 6, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 128]⟩,
  ⟨102707201, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 16]⟩,
  ⟨102808201, 13, [0, 0, 0, 1, 2, 2, 4, 11, 58]⟩,
  ⟨103000301, 2, [0, 0, 2, 2, 5, 175]⟩,
  ⟨103161301, 10, [0, 0, 1, 2, 2, 4, 13, 76]⟩,
  ⟨103212301, 2, [0, 0, 1, 2, 2, 33, 105]⟩,
  ⟨103303301, 2, [0, 0, 2, 2, 205]⟩,
  ⟨103333301, 2, [0, 0, 2, 2, 3, 13, 112]⟩,
  ⟨103777301, 2, [0, 0, 2, 2, 4, 178]⟩,
  ⟨103939301, 2, [0, 0, 2, 2, 8, 170]⟩,
  ⟨104000401, 22, [0, 0, 0, 0, 1, 1, 2, 2, 3, 115]⟩,
  ⟨104040401, 3, [0, 0, 0, 0, 2, 2, 9, 129]⟩,
  ⟨104111401, 23, [0, 0, 0, 1, 2, 2, 6, 16, 36]⟩,
  ⟨104222401, 11, [0, 0, 0, 0, 0, 0, 1, 2, 2, 154]⟩,
  ⟨104949401, 3, [0, 0, 0, 2, 2, 57, 95]⟩,
  ⟨105121501, 2, [0, 0, 1, 2, 2, 2, 4, 8, 51]⟩,
  ⟨106060601, 3, [0, 0, 0, 2, 2, 195]⟩,
  ⟨106111601, 6, [0, 0, 0, 0, 2, 2, 3, 166]⟩,
  ⟨108101801, 3, [0, 0, 0, 2, 2, 197]⟩,
  ⟨109101901, 6, [0, 0, 1, 2, 2, 11, 132]⟩,
  ⟨110111011, 2, [0, 1, 2, 20, 31, 56]⟩,
  ⟨110232011, 2, [0, 2, 3, 35, 131]⟩,
  ⟨110252011, 7, [0, 1, 2, 4, 17, 123]⟩,
  ⟨110505011, 7, [0, 2, 3, 4, 183]⟩,
  ⟨110909011, 11, [0, 1, 2, 10, 10, 113]⟩,
  ⟨110999011, 3, [0, 1, 2, 54, 141]⟩,
  ⟨111010111, 3, [0, 1, 2, 25, 164]⟩,
  ⟨111020111, 11, [0, 2, 14, 40, 91]⟩,
  ⟨111050111, 14, [0, 2, 236]⟩,
  ⟨111181111, 15, [0, 1, 2, 42, 149]⟩,
  ⟨111191111, 13, [0, 2, 10, 193]⟩,
  ⟨111515111, 7, [0, 2, 3, 25, 148]⟩,
  ⟨112111211, 2, [0, 2, 7, 16, 20, 31]⟩,
  ⟨112161211, 2, [0, 1, 2, 3, 196]⟩,
  ⟨112171211, 2, [0, 2, 237]⟩,
  ⟨112212211, 2, [0, 1, 2, 4, 192]⟩,
  ⟨113616311, 7, [0, 2, 108, 115]⟩,
  ⟨113888311, 3, [0, 1, 2, 232]⟩,
  ⟨114484411, 3, [0, 1, 1, 2, 221]⟩,
  ⟨114494411, 2, [0, 2, 238]⟩,
  ⟨114818411, 6, [0, 2, 3, 229]⟩,
  ⟨118818811, 2, [0, 1, 1, 2, 4, 47, 62]⟩,
  ⟨121111121, 3, [0, 0, 0, 0, 2, 5, 25, 90]⟩,
  ⟨122919221, 2, [0, 0, 2, 233]⟩,
  ⟨126161621, 2, [0, 0, 2, 5, 73, 79]⟩,
  ⟨126212621, 3, [0, 0, 2, 20, 31, 72]⟩,
  ⟨126616621, 2, [0, 0, 1, 2, 5, 50, 70]⟩,
  ⟨127212721, 7, [0, 0, 0, 0, 1, 2, 15, 20, 31]⟩,
  ⟨127717721, 6, [0, 0, 0, 2, 5, 21, 110]⟩,
  ⟨128181821, 2, [0, 0, 2, 5, 28, 118]⟩,
  ⟨131030131, 2, [0, 1, 2, 3, 4, 30, 59]⟩,
  ⟨131111131, 7, [0, 1, 2, 25, 169]⟩,
  ⟨131333131, 15, [0, 1, 1, 1, 2, 7, 156]⟩,
  ⟨133111331, 2, [0, 2, 4, 214]⟩,
  ⟨133818331, 3, [0, 1, 2, 7, 187]⟩,
  ⟨139999931, 2, [0, 2, 3, 6, 19, 100]⟩,
  ⟨141242141, 3, [0, 0, 2, 5, 27, 120]⟩,
  ⟨181888181, 2, [0, 0, 2, 235]⟩,
  ⟨188888881, 34, [0, 0, 0, 0, 1, 2, 7, 8, 101]⟩,
  ⟨199999991, 7, [0, 2, 239]⟩,
  ⟨322323223, 3, [0, 1, 5, 5, 12, 126]⟩,
  ⟨323232323, 2, [0, 3, 3, 6, 186]⟩,
  ⟨331111133, 2, [0, 0, 4, 53, 158]⟩,
  ⟨355353553, 5, [0, 0, 0, 0, 1, 1, 15, 25, 61]⟩,
  ⟨383838383, 5, [0, 13, 77, 124]⟩,
  ⟨772222277, 2, [0, 0, 3, 10, 200]⟩]

private def prefixIndices : List (ℕ × ℕ) :=
  [(25, 30), (139, 140), (152, 160), (146, 147), (136, 137), (208, 209), (230, 231),
   (212, 234), (210, 211), (223, 225), (215, 228), (216, 217), (218, 227), (224, 226),
   (201, 202), (213, 222), (219, 220), (203, 207), (204, 206), (297, 298), (294, 299),
   (295, 296), (288, 300), (301, 302), (303, 309), (330, 333), (306, 307), (304, 308),
   (291, 292), (293, 305), (289, 290), (310, 319), (253, 254), (329, 332), (320, 325),
   (251, 252), (257, 258), (318, 324), (259, 260), (255, 256), (242, 321), (328, 331),
   (243, 244), (326, 327), (240, 241), (311, 322), (245, 247), (249, 250), (246, 248),
   (280, 285), (286, 287), (312, 317), (272, 283), (313, 315), (271, 278), (279, 284),
   (261, 262), (314, 316), (263, 274), (275, 323), (264, 265), (268, 273), (269, 270),
   (277, 282), (276, 281), (266, 267)]

private def prefixPairs : List (ℕ × ℕ) :=
  prefixIndices.map fun (i, j) => ((nodeAt prefixNodes i).value, (nodeAt prefixNodes j).value)

set_option maxRecDepth 4096 in
private theorem prefixPairs_prime (w : ℕ × ℕ) (mem : w ∈ prefixPairs) :
    w.1.Prime ∧ w.2.Prime := by
  have checks : (List.range prefixNodes.size).all (nodeCheck prefixNodes) = true := by
    decide +kernel
  have valid : prefixIndices.all (fun (i, j) => decide (i < prefixNodes.size ∧ j < prefixNodes.size)) =
      true := by decide +kernel
  obtain ⟨⟨i, j⟩, h, rfl⟩ := List.mem_map.mp mem
  have bounds := decide_eq_true_eq.mp (List.all_eq_true.mp valid (i, j) h)
  exact ⟨nodes_prime prefixNodes checks i bounds.1, nodes_prime prefixNodes checks j bounds.2⟩

private theorem prefixCoverage (half : Fin 4) :
    ((canonicalWords (half.val + 2)).map (fun h => firstOccurrences (oddMirror h))).all
      (excludedKey prefixPairs) = true := by
  fin_cases half <;> decide +kernel

/-- All lengths below ten have exactly the one term 11. -/
theorem isTerm_below_ten_billion {p : ℕ} (bound : p < 10^10) : IsTerm p ↔ p = 11 := by
  constructor
  · intro term
    have hhi : (Nat.digits 10 p).length ≤ 10 :=
      (Nat.digits_length_le_iff (by decide) p).mpr bound
    have hlo : 1 < (Nat.digits 10 p).length :=
      (Nat.lt_digits_length_iff (by decide) p).mpr (isTerm_ge_ten term)
    rcases Nat.even_or_odd (Nat.digits 10 p).length with even | odd
    · exact even_palindromic_prime_eq_eleven term.1 term.2.1 even
    · obtain ⟨k, hk⟩ := odd
      let half : Fin 4 := ⟨k - 1, by omega⟩
      have len : (Nat.digits 10 p).length = 2 * (half.val + 2) - 1 := by
        dsimp [half]
        omega
      exact False.elim (no_term_of_checked_keys (by omega) len prefixPairs prefixPairs_prime
        (prefixCoverage half) term)
  · rintro rfl
    exact isTerm_eleven

#print axioms mem_oddKeys
#print axioms isTerm_below_ten_billion


section ElevenDigits

-- Check certificate batches sequentially to bound the peak memory.
set_option Elab.async false

/-- The witness aligned with one canonical pattern. -/
private inductive PatternWitness
  | collision (i j : ℕ)
  | divisor (d : ℕ)
  | keep

private def rowValid (read : ℕ → PrimeNode) (size : ℕ) (allowed : List (List ℕ))
    (key : List ℕ) : PatternWitness → Bool
  | .collision i j =>
    decide (i < size ∧ j < size ∧
      primePairKey key ((read i).value, (read j).value))
  | .divisor d => decide (divisorKey key d)
  | .keep => decide (key ∈ allowed)

private def rowsValid (read : ℕ → PrimeNode) (size : ℕ) (allowed : List (List ℕ)) :
    List (List ℕ) → List PatternWitness → Bool
  | [], [] => true
  | key :: keys, row :: rows => rowValid read size allowed key row && rowsValid read size allowed keys rows
  | _, _ => false

private theorem row_for_key {read : ℕ → PrimeNode} {size : ℕ} {allowed : List (List ℕ)}
    {keys : List (List ℕ)} {rows : List PatternWitness} {key : List ℕ}
    (valid : rowsValid read size allowed keys rows = true) (mem : key ∈ keys) :
    ∃ row ∈ rows, rowValid read size allowed key row = true := by
  induction keys generalizing rows with
  | nil => simp at mem
  | cons first keys ih =>
    cases rows with
    | nil => simp [rowsValid] at valid
    | cons row rest =>
      simp only [rowsValid, Bool.and_eq_true] at valid
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨row, List.mem_cons_self, valid.1⟩
      · obtain ⟨other, member, h⟩ := ih valid.2 tail
        exact ⟨other, List.mem_cons_of_mem _ member, h⟩

private theorem allowed_key_of_rows {p : ℕ} (term : IsTerm p)
    {read : ℕ → PrimeNode} {size : ℕ} (primes : (List.range size).all (nodeCheckWith read) = true)
    {allowed keys : List (List ℕ)} {rows : List PatternWitness}
    (valid : rowsValid read size allowed keys rows = true)
    (mem : firstOccurrences (Nat.digits 10 p) ∈ keys) :
    firstOccurrences (Nat.digits 10 p) ∈ allowed := by
  obtain ⟨row, _, check⟩ := row_for_key valid mem
  cases row with
  | keep => exact decide_eq_true_eq.mp check
  | divisor d => exact False.elim (not_isTerm_of_divisorKey term (decide_eq_true_eq.mp check))
  | collision i j =>
    obtain ⟨bi, bj, ne, hq, hr⟩ := decide_eq_true_eq.mp check
    exact False.elim (not_isTerm_of_two_primes (nodes_prime_with read size primes i bi)
      (nodes_prime_with read size primes j bj) ne
      ((samePattern_iff_firstOccurrences _ _).mpr hq)
      ((samePattern_iff_firstOccurrences _ _).mpr hr) term)

-- Generated by generate_prefix_certificate.py --eleven.
private def elevenSize : ℕ := 992

private def elevenBlock0 : Array PrimeNode := #[
  ⟨2, 0, []⟩,
  ⟨3, 2, [0]⟩,
  ⟨5, 2, [0, 0]⟩,
  ⟨7, 3, [0, 1]⟩,
  ⟨11, 2, [0, 2]⟩,
  ⟨13, 2, [0, 0]⟩,
  ⟨17, 3, [0, 0, 0]⟩,
  ⟨19, 2, [0, 1]⟩,
  ⟨23, 5, [0, 4]⟩,
  ⟨29, 2, [0, 0, 3]⟩,
  ⟨31, 3, [0, 1]⟩,
  ⟨37, 2, [0, 0, 1]⟩,
  ⟨41, 3, [0, 0, 0]⟩,
  ⟨43, 3, [0, 1, 3]⟩,
  ⟨47, 5, [0, 8]⟩,
  ⟨53, 2, [0, 0, 5]⟩,
  ⟨59, 2, [0, 9]⟩,
  ⟨61, 2, [0, 0, 1]⟩,
  ⟨67, 2, [0, 1, 4]⟩,
  ⟨71, 7, [0, 2]⟩,
  ⟨73, 5, [0, 0, 0, 1]⟩,
  ⟨79, 3, [0, 1, 5]⟩,
  ⟨83, 2, [0, 12]⟩,
  ⟨89, 3, [0, 0, 0, 4]⟩,
  ⟨97, 5, [0, 0, 0, 0]⟩,
  ⟨101, 2, [0, 0, 2]⟩,
  ⟨103, 5, [0, 1, 6]⟩,
  ⟨107, 2, [0, 15]⟩,
  ⟨109, 6, [0, 0, 1]⟩,
  ⟨113, 3, [0, 0, 0, 0]⟩,
  ⟨127, 3, [0, 1, 1]⟩,
  ⟨131, 2, [0, 2, 5]⟩]

private def elevenBlock32 : Array PrimeNode := #[
  ⟨137, 3, [0, 0, 0, 6]⟩,
  ⟨139, 2, [0, 1, 8]⟩,
  ⟨149, 2, [0, 0, 11]⟩,
  ⟨151, 6, [0, 1, 2]⟩,
  ⟨157, 5, [0, 0, 1, 5]⟩,
  ⟨163, 2, [0, 1, 1]⟩,
  ⟨167, 5, [0, 22]⟩,
  ⟨173, 2, [0, 0, 13]⟩,
  ⟨179, 2, [0, 23]⟩,
  ⟨181, 2, [0, 0, 1, 1]⟩,
  ⟨191, 19, [0, 2, 7]⟩,
  ⟨193, 5, [0, 0, 0, 0]⟩,
  ⟨197, 2, [0, 0, 3]⟩,
  ⟨199, 3, [0, 1, 1]⟩,
  ⟨211, 2, [0, 1, 2]⟩,
  ⟨227, 2, [0, 29]⟩,
  ⟨229, 6, [0, 0, 1, 7]⟩,
  ⟨233, 3, [0, 0, 0, 9]⟩,
  ⟨239, 7, [0, 3, 6]⟩,
  ⟨241, 7, [0, 0, 0, 0]⟩,
  ⟨251, 6, [0, 2, 2]⟩,
  ⟨263, 5, [0, 31]⟩,
  ⟨269, 2, [0, 0, 18]⟩,
  ⟨271, 6, [0, 1, 1]⟩,
  ⟨277, 5, [0, 0, 1, 8]⟩,
  ⟨281, 3, [0, 0, 0, 2]⟩,
  ⟨293, 2, [0, 0, 20]⟩,
  ⟨307, 5, [0, 1, 1]⟩,
  ⟨311, 17, [0, 2, 10]⟩,
  ⟨313, 10, [0, 0, 0, 1]⟩,
  ⟨317, 2, [0, 0, 21]⟩,
  ⟨331, 2, [0, 1, 2]⟩]

private def elevenBlock64 : Array PrimeNode := #[
  ⟨337, 10, [0, 0, 0, 0, 1]⟩,
  ⟨347, 2, [0, 39]⟩,
  ⟨349, 2, [0, 0, 1, 9]⟩,
  ⟨353, 3, [0, 0, 0, 0, 0]⟩,
  ⟨359, 7, [0, 40]⟩,
  ⟨367, 6, [0, 1, 17]⟩,
  ⟨373, 2, [0, 0, 1, 10]⟩,
  ⟨379, 2, [0, 1, 1, 1]⟩,
  ⟨383, 5, [0, 42]⟩,
  ⟨389, 2, [0, 0, 24]⟩,
  ⟨397, 5, [0, 0, 1, 1]⟩,
  ⟨401, 3, [0, 0, 0, 0, 2]⟩,
  ⟨419, 2, [0, 4]⟩,
  ⟨421, 2, [0, 0, 1, 2]⟩,
  ⟨431, 7, [0, 2, 13]⟩,
  ⟨433, 5, [0, 0, 0, 0, 1]⟩,
  ⟨443, 2, [0, 5]⟩,
  ⟨463, 3, [0, 1, 3]⟩,
  ⟨467, 2, [0, 49]⟩,
  ⟨487, 3, [0, 1, 1, 1]⟩,
  ⟨503, 5, [0, 52]⟩,
  ⟨509, 2, [0, 0, 30]⟩,
  ⟨521, 3, [0, 0, 0, 2]⟩,
  ⟨523, 2, [0, 1, 1, 9]⟩,
  ⟨541, 2, [0, 0, 1, 1]⟩,
  ⟨557, 2, [0, 0, 33]⟩,
  ⟨563, 2, [0, 57]⟩,
  ⟨569, 3, [0, 0, 0, 19]⟩,
  ⟨571, 3, [0, 1, 2]⟩,
  ⟨577, 5, [0, 0, 0, 0, 0]⟩,
  ⟨587, 2, [0, 58]⟩,
  ⟨599, 7, [0, 5]⟩]

private def elevenBlock96 : Array PrimeNode := #[
  ⟨601, 7, [0, 0, 0, 1, 2]⟩,
  ⟨613, 2, [0, 0, 1, 1]⟩,
  ⟨617, 3, [0, 0, 0, 3]⟩,
  ⟨631, 3, [0, 1, 1, 2]⟩,
  ⟨641, 3, [0, 0, 0, 0, 0]⟩,
  ⟨643, 11, [0, 1, 27]⟩,
  ⟨647, 5, [0, 6]⟩,
  ⟨653, 2, [0, 0, 37]⟩,
  ⟨661, 2, [0, 0, 1, 2]⟩,
  ⟨673, 5, [0, 0, 0, 0, 0]⟩,
  ⟨683, 5, [0, 4, 10]⟩,
  ⟨701, 2, [0, 0, 2, 2]⟩,
  ⟨709, 2, [0, 0, 1, 16]⟩,
  ⟨719, 11, [0, 68]⟩,
  ⟨727, 5, [0, 1, 4]⟩,
  ⟨739, 3, [0, 1, 1, 12]⟩,
  ⟨757, 2, [0, 0, 1, 1]⟩,
  ⟨761, 6, [0, 0, 0, 2]⟩,
  ⟨787, 2, [0, 1, 31]⟩,
  ⟨809, 3, [0, 0, 0, 25]⟩,
  ⟨811, 3, [0, 1, 1, 1]⟩,
  ⟨821, 2, [0, 0, 2, 12]⟩,
  ⟨827, 2, [0, 3, 16]⟩,
  ⟨829, 2, [0, 0, 1, 1]⟩,
  ⟨859, 2, [0, 1, 4]⟩,
  ⟨863, 5, [0, 78]⟩,
  ⟨877, 2, [0, 0, 1, 20]⟩,
  ⟨881, 3, [0, 0, 0, 0, 2]⟩,
  ⟨883, 2, [0, 1, 1, 3]⟩,
  ⟨887, 5, [0, 80]⟩,
  ⟨907, 2, [0, 1, 35]⟩,
  ⟨937, 5, [0, 0, 0, 1, 1]⟩]

private def elevenBlock128 : Array PrimeNode := #[
  ⟨947, 2, [0, 4, 13]⟩,
  ⟨971, 6, [0, 2, 24]⟩,
  ⟨977, 3, [0, 0, 0, 0, 17]⟩,
  ⟨991, 6, [0, 1, 1, 2]⟩,
  ⟨1021, 10, [0, 0, 1, 2]⟩,
  ⟨1031, 14, [0, 2, 26]⟩,
  ⟨1087, 3, [0, 1, 41]⟩,
  ⟨1093, 5, [0, 0, 1, 3]⟩,
  ⟨1103, 5, [0, 7]⟩,
  ⟨1129, 11, [0, 0, 0, 1, 14]⟩,
  ⟨1151, 17, [0, 2, 2]⟩,
  ⟨1153, 5, [0, 0, 0, 0, 0, 0]⟩,
  ⟨1213, 2, [0, 0, 1, 25]⟩,
  ⟨1223, 5, [0, 5, 14]⟩,
  ⟨1231, 3, [0, 1, 2, 12]⟩,
  ⟨1279, 3, [0, 1, 1, 19]⟩,
  ⟨1289, 6, [0, 0, 0, 3]⟩,
  ⟨1291, 2, [0, 1, 2, 13]⟩,
  ⟨1297, 10, [0, 0, 0, 0, 1]⟩,
  ⟨1367, 5, [0, 106]⟩,
  ⟨1373, 2, [0, 0, 3, 3]⟩,
  ⟨1381, 2, [0, 0, 1, 2]⟩,
  ⟨1409, 3, [0, 0, 0, 0, 0, 0]⟩,
  ⟨1429, 2, [0, 0, 1, 3]⟩,
  ⟨1459, 3, [0, 1, 1, 1]⟩,
  ⟨1493, 2, [0, 0, 70]⟩,
  ⟨1523, 2, [0, 113]⟩,
  ⟨1549, 2, [0, 0, 1, 1, 13]⟩,
  ⟨1571, 2, [0, 2, 36]⟩,
  ⟨1579, 3, [0, 1, 53]⟩,
  ⟨1583, 5, [0, 3, 29]⟩,
  ⟨1609, 7, [0, 0, 0, 1, 18]⟩]

private def elevenBlock160 : Array PrimeNode := #[
  ⟨1627, 3, [0, 1, 55]⟩,
  ⟨1657, 11, [0, 0, 0, 1, 1]⟩,
  ⟨1709, 3, [0, 0, 3, 17]⟩,
  ⟨1733, 2, [0, 0, 79]⟩,
  ⟨1759, 6, [0, 1, 58]⟩,
  ⟨1787, 2, [0, 7, 14]⟩,
  ⟨1801, 11, [0, 0, 0, 1, 1]⟩,
  ⟨1811, 6, [0, 2, 41]⟩,
  ⟨1831, 3, [0, 1, 2, 17]⟩,
  ⟨1873, 10, [0, 0, 0, 0, 1]⟩,
  ⟨1931, 2, [0, 2, 43]⟩,
  ⟨1933, 5, [0, 0, 1, 3]⟩,
  ⟨1951, 3, [0, 1, 2, 2]⟩,
  ⟨1993, 5, [0, 0, 0, 1, 22]⟩,
  ⟨2069, 2, [0, 0, 4, 14]⟩,
  ⟨2161, 7, [0, 0, 0, 0, 1]⟩,
  ⟨2213, 2, [0, 0, 3, 21]⟩,
  ⟨2221, 2, [0, 0, 1, 2]⟩,
  ⟨2243, 2, [0, 7, 16]⟩,
  ⟨2287, 19, [0, 1, 1, 30]⟩,
  ⟨2297, 5, [0, 0, 0, 3]⟩,
  ⟨2341, 7, [0, 0, 1, 1, 2]⟩,
  ⟨2371, 2, [0, 1, 2, 21]⟩,
  ⟨2381, 3, [0, 0, 2, 3]⟩,
  ⟨2417, 3, [0, 0, 0, 0, 35]⟩,
  ⟨2473, 5, [0, 0, 0, 1, 26]⟩,
  ⟨2659, 2, [0, 1, 80]⟩,
  ⟨2687, 5, [0, 6, 21]⟩,
  ⟨2699, 2, [0, 7, 19]⟩,
  ⟨2819, 2, [0, 150]⟩,
  ⟨2851, 2, [0, 1, 2, 2]⟩,
  ⟨2861, 2, [0, 0, 2, 4]⟩]

private def elevenBlock192 : Array PrimeNode := #[
  ⟨2897, 3, [0, 0, 0, 0, 41]⟩,
  ⟨2939, 2, [0, 5, 29]⟩,
  ⟨2971, 10, [0, 1, 1, 1, 2]⟩,
  ⟨3121, 7, [0, 0, 0, 0, 1, 2]⟩,
  ⟨3229, 6, [0, 0, 1, 54]⟩,
  ⟨3343, 5, [0, 1, 89]⟩,
  ⟨3359, 11, [0, 8, 20]⟩,
  ⟨3407, 5, [0, 5, 31]⟩,
  ⟨3467, 2, [0, 163]⟩,
  ⟨3541, 6, [0, 0, 1, 2]⟩,
  ⟨3557, 2, [0, 0, 3, 30]⟩,
  ⟨3623, 5, [0, 167]⟩,
  ⟨3761, 3, [0, 0, 0, 0, 2]⟩,
  ⟨3847, 5, [0, 1, 100]⟩,
  ⟨3863, 5, [0, 170]⟩,
  ⟨3881, 13, [0, 0, 0, 2, 24]⟩,
  ⟨3923, 2, [0, 11]⟩,
  ⟨4019, 2, [0, 3, 3]⟩,
  ⟨4289, 3, [0, 0, 0, 0, 0, 0, 18]⟩,
  ⟨4423, 3, [0, 1, 4, 18]⟩,
  ⟨4523, 5, [0, 3, 6]⟩,
  ⟨4673, 3, [0, 0, 0, 0, 0, 0, 20]⟩,
  ⟨4729, 17, [0, 0, 0, 1, 44]⟩,
  ⟨5011, 2, [0, 1, 2, 38]⟩,
  ⟨5039, 11, [0, 4, 48]⟩,
  ⟨5179, 2, [0, 1, 121]⟩,
  ⟨5227, 2, [0, 1, 5]⟩,
  ⟨5261, 2, [0, 0, 2, 53]⟩,
  ⟨5399, 7, [0, 188]⟩,
  ⟨5437, 5, [0, 0, 1, 1, 35]⟩,
  ⟨5623, 5, [0, 1, 127]⟩,
  ⟨5711, 19, [0, 2, 92]⟩]

private def elevenBlock224 : Array PrimeNode := #[
  ⟨5827, 2, [0, 1, 129]⟩,
  ⟨5903, 5, [0, 5, 47]⟩,
  ⟨6011, 2, [0, 2, 96]⟩,
  ⟨6101, 2, [0, 0, 2, 2]⟩,
  ⟨6569, 3, [0, 0, 0, 117]⟩,
  ⟨6619, 2, [0, 1, 136]⟩,
  ⟨6761, 3, [0, 0, 0, 2, 5]⟩,
  ⟨6917, 2, [0, 0, 3, 5]⟩,
  ⟨7039, 3, [0, 1, 1, 6]⟩,
  ⟨7057, 5, [0, 0, 0, 0, 1, 1]⟩,
  ⟨7283, 2, [0, 4, 63]⟩,
  ⟨7457, 3, [0, 0, 0, 0, 0, 49]⟩,
  ⟨7459, 2, [0, 1, 4, 29]⟩,
  ⟨7547, 2, [0, 3, 3]⟩,
  ⟨7727, 5, [0, 206]⟩,
  ⟨7883, 2, [0, 3, 90]⟩,
  ⟨8053, 2, [0, 0, 1, 4]⟩,
  ⟨8111, 11, [0, 2, 116]⟩,
  ⟨9007, 3, [0, 1, 7]⟩,
  ⟨9011, 2, [0, 2, 6]⟩,
  ⟨9091, 3, [0, 1, 1, 2, 25]⟩,
  ⟨9341, 2, [0, 0, 2, 82]⟩,
  ⟨9433, 5, [0, 0, 0, 1, 1, 31]⟩,
  ⟨10061, 3, [0, 0, 2, 84]⟩,
  ⟨10079, 11, [0, 216]⟩,
  ⟨10337, 3, [0, 0, 0, 0, 0, 6]⟩,
  ⟨10837, 2, [0, 0, 1, 1, 3]⟩,
  ⟨11807, 5, [0, 225]⟩,
  ⟨12329, 3, [0, 0, 0, 8]⟩,
  ⟨12739, 2, [0, 1, 4, 43]⟩,
  ⟨13327, 3, [0, 1, 177]⟩,
  ⟨15391, 6, [0, 1, 1, 1, 1]⟩]

private def elevenBlock256 : Array PrimeNode := #[
  ⟨15733, 6, [0, 0, 1, 1, 7]⟩,
  ⟨15767, 5, [0, 239]⟩,
  ⟨15797, 2, [0, 0, 4, 68]⟩,
  ⟨16141, 6, [0, 0, 1, 2, 54]⟩,
  ⟨16301, 2, [0, 0, 2, 2, 37]⟩,
  ⟨16927, 6, [0, 1, 3, 5]⟩,
  ⟨17167, 3, [0, 1, 191]⟩,
  ⟨17669, 2, [0, 0, 3, 99]⟩,
  ⟨17827, 2, [0, 1, 194]⟩,
  ⟨18797, 3, [0, 0, 11]⟩,
  ⟨19139, 2, [0, 3, 147]⟩,
  ⟨19237, 2, [0, 0, 1, 3, 48]⟩,
  ⟨19541, 2, [0, 0, 2, 130]⟩,
  ⟨20123, 2, [0, 247]⟩,
  ⟨20369, 3, [0, 0, 0, 0, 7]⟩,
  ⟨20563, 3, [0, 1, 8, 34]⟩,
  ⟨20693, 2, [0, 0, 3, 111]⟩,
  ⟨20717, 2, [0, 0, 217]⟩,
  ⟨21841, 11, [0, 0, 0, 0, 1, 2]⟩,
  ⟨22189, 2, [0, 0, 1, 13]⟩,
  ⟨22273, 5, [0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨22571, 6, [0, 2, 11]⟩,
  ⟨23203, 3, [0, 1, 1, 144]⟩,
  ⟨24659, 2, [0, 252]⟩,
  ⟨25537, 5, [0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨27481, 7, [0, 0, 0, 1, 2, 48]⟩,
  ⟨28229, 2, [0, 0, 233]⟩,
  ⟨30773, 3, [0, 0, 3, 3]⟩,
  ⟨31159, 3, [0, 1, 1, 1, 93]⟩,
  ⟨31321, 7, [0, 0, 0, 1, 1, 1]⟩,
  ⟨32707, 3, [0, 1, 1, 8]⟩,
  ⟨33589, 2, [0, 0, 1, 1, 1, 60]⟩]

private def elevenBlock288 : Array PrimeNode := #[
  ⟨33967, 3, [0, 1, 1, 1, 6]⟩,
  ⟨34963, 2, [0, 1, 224]⟩,
  ⟨35339, 2, [0, 263]⟩,
  ⟨36251, 2, [0, 2, 2, 2]⟩,
  ⟨36721, 21, [0, 0, 0, 0, 1, 1, 1]⟩,
  ⟨40841, 3, [0, 0, 0, 2, 132]⟩,
  ⟨46471, 3, [0, 1, 2, 155]⟩,
  ⟨47581, 2, [0, 0, 1, 2, 5]⟩,
  ⟨50111, 17, [0, 2, 215]⟩,
  ⟨50957, 2, [0, 0, 253]⟩,
  ⟨51001, 7, [0, 0, 0, 1, 2, 2]⟩,
  ⟨52147, 2, [0, 1, 1, 192]⟩,
  ⟨52163, 2, [0, 4, 182]⟩,
  ⟨53113, 5, [0, 0, 0, 1, 176]⟩,
  ⟨55331, 2, [0, 2, 4, 84]⟩,
  ⟨57773, 3, [0, 0, 4, 5]⟩,
  ⟨61547, 2, [0, 283]⟩,
  ⟨65309, 2, [0, 0, 9, 90]⟩,
  ⟨67699, 2, [0, 1, 1, 204]⟩,
  ⟨68669, 2, [0, 0, 262]⟩,
  ⟨72503, 5, [0, 291]⟩,
  ⟨72953, 3, [0, 0, 0, 4, 119]⟩,
  ⟨91967, 5, [0, 3, 228]⟩,
  ⟨92111, 13, [0, 2, 17]⟩,
  ⟨94399, 3, [0, 1, 256]⟩,
  ⟨94463, 5, [0, 20, 102]⟩,
  ⟨96013, 2, [0, 0, 1, 1, 1, 3]⟩,
  ⟨101159, 7, [0, 11, 147]⟩,
  ⟨102149, 2, [0, 0, 280]⟩,
  ⟨105541, 2, [0, 0, 1, 2, 164]⟩,
  ⟨108401, 3, [0, 0, 0, 0, 2, 2]⟩,
  ⟨108863, 5, [0, 5, 15]⟩]

private def elevenBlock320 : Array PrimeNode := #[
  ⟨109841, 3, [0, 0, 0, 0, 2, 148]⟩,
  ⟨110651, 2, [0, 2, 2, 176]⟩,
  ⟨110819, 2, [0, 18, 118]⟩,
  ⟨113233, 5, [0, 0, 0, 0, 1, 3, 64]⟩,
  ⟨113623, 3, [0, 1, 9, 103]⟩,
  ⟨118751, 17, [0, 2, 2, 2, 2]⟩,
  ⟨118843, 2, [0, 1, 9, 106]⟩,
  ⟨119771, 6, [0, 2, 3, 9]⟩,
  ⟨120739, 2, [0, 1, 269]⟩,
  ⟨123379, 2, [0, 1, 271]⟩,
  ⟨124303, 3, [0, 1, 273]⟩,
  ⟨127331, 6, [0, 2, 3, 6]⟩,
  ⟨127643, 2, [0, 7, 198]⟩,
  ⟨130619, 2, [0, 305]⟩,
  ⟨133153, 7, [0, 0, 0, 0, 0, 1, 7]⟩,
  ⟨133279, 3, [0, 1, 24]⟩,
  ⟨135977, 3, [0, 0, 0, 8, 111]⟩,
  ⟨137339, 2, [0, 307]⟩,
  ⟨139801, 19, [0, 0, 0, 1, 2, 2]⟩,
  ⟨140407, 5, [0, 1, 3, 197]⟩,
  ⟨141793, 5, [0, 0, 0, 0, 0, 1, 3]⟩,
  ⟨145007, 5, [0, 308]⟩,
  ⟨146677, 2, [0, 0, 1, 6, 109]⟩,
  ⟨150377, 3, [0, 0, 0, 265]⟩,
  ⟨156329, 3, [0, 0, 0, 268]⟩,
  ⟨160073, 5, [0, 0, 0, 4, 6]⟩,
  ⟨161281, 11, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨174157, 2, [0, 0, 1, 8, 99]⟩,
  ⟨176711, 13, [0, 2, 12, 78]⟩,
  ⟨178859, 2, [0, 11, 184]⟩,
  ⟨180569, 3, [0, 0, 0, 277]⟩,
  ⟨181399, 3, [0, 1, 3, 3, 98]⟩]

private def elevenBlock352 : Array PrimeNode := #[
  ⟨182821, 6, [0, 0, 1, 2, 4]⟩,
  ⟨188927, 5, [0, 313]⟩,
  ⟨199877, 2, [0, 0, 27, 82]⟩,
  ⟨202471, 15, [0, 1, 2, 6]⟩,
  ⟨204299, 2, [0, 316]⟩,
  ⟨212123, 2, [0, 18, 158]⟩,
  ⟨212453, 2, [0, 0, 301]⟩,
  ⟨213949, 2, [0, 0, 1, 1, 1, 3]⟩,
  ⟨223381, 10, [0, 0, 1, 1, 2, 6]⟩,
  ⟨228127, 5, [0, 1, 43]⟩,
  ⟨233993, 3, [0, 0, 0, 4, 186]⟩,
  ⟨239543, 5, [0, 327]⟩,
  ⟨240589, 6, [0, 0, 1, 1, 12]⟩,
  ⟨241867, 2, [0, 1, 1, 1, 1, 153]⟩,
  ⟨242867, 2, [0, 5, 245]⟩,
  ⟨245627, 2, [0, 42, 101]⟩,
  ⟨248089, 11, [0, 0, 0, 1, 249]⟩,
  ⟨256577, 3, [0, 0, 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7, [0, 1, 1, 1, 2, 4]⟩,
  ⟨269341, 2, [0, 0, 1, 2, 18]⟩,
  ⟨278437, 2, [0, 0, 1, 278]⟩,
  ⟨278827, 2, [0, 1, 294]⟩,
  ⟨282713, 3, [0, 0, 0, 290]⟩,
  ⟨295909, 2, [0, 0, 1, 279]⟩,
  ⟨305369, 6, [0, 0, 0, 3, 3, 7]⟩,
  ⟨312031, 3, [0, 1, 1, 2, 200]⟩,
  ⟨312979, 2, [0, 1, 300]⟩,
  ⟨345193, 5, [0, 0, 0, 1, 7, 112]⟩,
  ⟨363941, 3, [0, 0, 2, 10]⟩,
  ⟨381389, 2, [0, 0, 3, 15]⟩,
  ⟨386303, 5, [0, 3, 12, 105]⟩,
  ⟨389023, 3, [0, 1, 8, 189]⟩]

private def elevenBlock384 : Array PrimeNode := #[
  ⟨399583, 6, [0, 1, 1, 21]⟩,
  ⟨407657, 3, [0, 0, 0, 297]⟩,
  ⟨430949, 2, [0, 0, 3, 255]⟩,
  ⟨436523, 2, [0, 25, 175]⟩,
  ⟨444287, 5, [0, 43, 138]⟩,
  ⟨447829, 2, [0, 0, 1, 18]⟩,
  ⟨464621, 2, [0, 0, 2, 5, 165]⟩,
  ⟨493523, 5, [0, 9, 18]⟩,
  ⟨500111, 17, [0, 2, 5, 205]⟩,
  ⟨538019, 2, [0, 5, 272]⟩,
  ⟨542761, 11, [0, 0, 0, 1, 2, 212]⟩,
  ⟨547601, 3, [0, 0, 0, 0, 2, 2, 11]⟩,
  ⟨565283, 2, [0, 40, 157]⟩,
  ⟨577111, 3, [0, 1, 2, 267]⟩,
  ⟨601333, 2, [0, 0, 1, 296]⟩,
  ⟨603191, 7, [0, 2, 3, 3, 142]⟩,
  ⟨617311, 3, [0, 1, 1, 2, 7]⟩,
  ⟨619819, 10, [0, 1, 7, 221]⟩,
  ⟨712507, 3, [0, 1, 325]⟩,
  ⟨716003, 2, [0, 3, 45]⟩,
  ⟨736889, 3, [0, 0, 0, 311]⟩,
  ⟨744677, 2, [0, 0, 22, 178]⟩,
  ⟨757201, 41, [0, 0, 0, 0, 1, 2, 2]⟩,
  ⟨757507, 2, [0, 1, 42]⟩,
  ⟨766169, 7, [0, 0, 0, 5, 15]⟩,
  ⟨772903, 3, [0, 1, 1, 1, 1, 5]⟩,
  ⟨796009, 13, [0, 0, 0, 1, 6, 172]⟩,
  ⟨815209, 7, [0, 0, 0, 1, 288]⟩,
  ⟨855221, 2, [0, 0, 2, 17]⟩,
  ⟨917659, 7, [0, 1, 1, 3, 234]⟩,
  ⟨936401, 3, [0, 0, 0, 0, 2, 2, 181]⟩,
  ⟨944687, 5, [0, 42, 185]⟩]

private def elevenBlock416 : Array PrimeNode := #[
  ⟨956951, 7, [0, 2, 2, 266]⟩,
  ⟨974849, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨978403, 2, [0, 1, 9, 222]⟩,
  ⟨1013203, 2, [0, 1, 1, 1, 9]⟩,
  ⟨1018649, 3, [0, 0, 0, 331]⟩,
  ⟨1024559, 7, [0, 8, 276]⟩,
  ⟨1040597, 2, [0, 0, 36, 161]⟩,
  ⟨1059059, 2, [0, 3, 4, 5]⟩,
  ⟨1087817, 3, [0, 0, 0, 336]⟩,
  ⟨1106621, 2, [0, 0, 2, 302]⟩,
  ⟨1136983, 5, [0, 1, 3, 4, 8]⟩,
  ⟨1148687, 10, [0, 3, 4, 236]⟩,
  ⟨1171393, 5, [0, 0, 0, 0, 0, 0, 1, 227]⟩,
  ⟨1252739, 2, [0, 14, 254]⟩,
  ⟨1300813, 2, [0, 0, 1, 318]⟩,
  ⟨1310399, 17, [0, 28, 226]⟩,
  ⟨1315073, 3, [0, 0, 0, 0, 0, 0, 0, 0, 4]⟩,
  ⟨1326271, 7, [0, 1, 2, 4, 209]⟩,
  ⟨1414001, 3, [0, 0, 0, 0, 2, 2, 2]⟩,
  ⟨1421731, 3, [0, 1, 1, 2, 258]⟩,
  ⟨1423441, 7, [0, 0, 0, 0, 1, 1, 1, 2]⟩,
  ⟨1473083, 5, [0, 5, 15]⟩,
  ⟨1507097, 3, [0, 0, 0, 10, 16]⟩,
  ⟨1532009, 3, [0, 0, 0, 7, 248]⟩,
  ⟨1595833, 5, [0, 0, 0, 1, 3, 3, 8]⟩,
  ⟨1599463, 3, [0, 1, 1, 6, 218]⟩,
  ⟨1762609, 22, [0, 0, 0, 0, 1, 292]⟩,
  ⟨1901489, 3, [0, 0, 0, 0, 326]⟩,
  ⟨2021053, 2, [0, 0, 1, 4, 17]⟩,
  ⟨2107601, 6, [0, 0, 0, 0, 2, 2, 4]⟩,
  ⟨2118119, 11, [0, 423]⟩,
  ⟨2131859, 2, [0, 29, 246]⟩]

private def elevenBlock448 : Array PrimeNode := #[
  ⟨2199061, 2, [0, 0, 1, 1, 2, 7]⟩,
  ⟨2213243, 2, [0, 425]⟩,
  ⟨2283889, 14, [0, 0, 0, 0, 1, 295]⟩,
  ⟨2311013, 2, [0, 0, 4, 15]⟩,
  ⟨2408639, 7, [0, 10, 15]⟩,
  ⟨2418671, 13, [0, 2, 365]⟩,
  ⟨2555453, 2, [0, 0, 96]⟩,
  ⟨2746781, 13, [0, 0, 2, 337]⟩,
  ⟨2888651, 2, [0, 2, 2, 303]⟩,
  ⟨3155153, 5, [0, 0, 0, 0, 3, 4, 5]⟩,
  ⟨3173539, 2, [0, 1, 72]⟩,
  ⟨3670637, 2, [0, 0, 413]⟩,
  ⟨3946247, 5, [0, 120, 180]⟩,
  ⟨4272223, 3, [0, 1, 9, 13]⟩,
  ⟨4288133, 2, [0, 0, 13, 27]⟩,
  ⟨4377181, 6, [0, 0, 1, 2, 309]⟩,
  ⟨4543207, 3, [0, 1, 406]⟩,
  ⟨4552421, 2, [0, 0, 2, 9, 14]⟩,
  ⟨5011361, 3, [0, 0, 0, 0, 0, 2, 285]⟩,
  ⟨5071369, 17, [0, 0, 0, 1, 11, 223]⟩,
  ⟨5113783, 3, [0, 1, 1, 30]⟩,
  ⟨5669189, 3, [0, 0, 3, 355]⟩,
  ⟨5682379, 3, [0, 1, 5, 53]⟩,
  ⟨5682829, 2, [0, 0, 1, 6, 23]⟩,
  ⟨5716049, 3, [0, 0, 0, 0, 5, 281]⟩,
  ⟨5771111, 11, [0, 2, 397]⟩,
  ⟨5772443, 2, [0, 5, 15, 16]⟩,
  ⟨5957513, 3, [0, 0, 0, 4, 306]⟩,
  ⟨6079219, 2, [0, 1, 419]⟩,
  ⟨6167839, 3, [0, 1, 6, 6, 202]⟩,
  ⟨6181601, 3, [0, 0, 0, 0, 0, 2, 2, 238]⟩,
  ⟨6796729, 17, [0, 0, 0, 1, 1, 312]⟩]

private def elevenBlock480 : Array PrimeNode := #[
  ⟨6909323, 2, [0, 3, 391]⟩,
  ⟨7737619, 2, [0, 1, 3, 6, 250]⟩,
  ⟨7893097, 5, [0, 0, 0, 1, 10, 26]⟩,
  ⟨8512201, 7, [0, 0, 0, 1, 1, 2, 2, 214]⟩,
  ⟨8684177, 3, [0, 0, 0, 0, 394]⟩,
  ⟨9022621, 2, [0, 0, 1, 2, 343]⟩,
  ⟨9068099, 2, [0, 5, 13, 241]⟩,
  ⟨9124327, 5, [0, 1, 1, 1, 1, 35]⟩,
  ⟨9393431, 11, [0, 2, 8, 293]⟩,
  ⟨9783677, 2, [0, 0, 3, 21, 211]⟩,
  ⟨10037773, 2, [0, 0, 1, 1, 373]⟩,
  ⟨10090009, 7, [0, 0, 0, 1, 1, 1, 1, 8]⟩,
  ⟨11135699, 2, [0, 3, 29, 232]⟩,
  ⟨11254769, 3, [0, 0, 0, 0, 3, 62]⟩,
  ⟨11312009, 3, [0, 0, 0, 434]⟩,
  ⟨11850233, 3, [0, 0, 0, 115]⟩,
  ⟨11905613, 2, [0, 0, 10, 314]⟩,
  ⟨12470219, 2, [0, 57, 275]⟩,
  ⟨12814019, 2, [0, 3, 7, 18]⟩,
  ⟨12837509, 2, [0, 0, 26, 284]⟩,
  ⟨13262747, 2, [0, 3, 115]⟩,
  ⟨16232329, 19, [0, 0, 0, 1, 1, 3, 3, 13]⟩,
  ⟨16254463, 3, [0, 1, 3, 7, 270]⟩,
  ⟨17003867, 2, [0, 4, 409]⟩,
  ⟨17004367, 3, [0, 1, 1, 415]⟩,
  ⟨17041237, 2, [0, 0, 1, 131]⟩,
  ⟨17135197, 5, [0, 0, 1, 5, 320]⟩,
  ⟨18063473, 3, [0, 0, 0, 0, 3, 346]⟩,
  ⟨19906153, 10, [0, 0, 0, 1, 3, 3, 261]⟩,
  ⟨20196409, 11, [0, 0, 0, 1, 6, 16]⟩,
  ⟨20372981, 2, [0, 0, 2, 420]⟩,
  ⟨20566963, 2, [0, 1, 1, 5, 5, 230]⟩]

private def elevenBlock512 : Array PrimeNode := #[
  ⟨20650213, 2, [0, 0, 1, 1, 4, 299]⟩,
  ⟨25400269, 7, [0, 0, 1, 1, 97]⟩,
  ⟨25536103, 3, [0, 1, 101, 229]⟩,
  ⟨26101261, 2, [0, 0, 1, 1, 2, 341]⟩,
  ⟨27222233, 3, [0, 0, 0, 11, 310]⟩,
  ⟨28567751, 7, [0, 2, 2, 2, 48]⟩,
  ⟨28850039, 21, [0, 3, 20, 282]⟩,
  ⟨33710437, 2, [0, 0, 1, 1, 414]⟩,
  ⟨33711437, 5, [0, 0, 4, 408]⟩,
  ⟨33755207, 5, [0, 169, 243]⟩,
  ⟨33796277, 2, [0, 0, 152]⟩,
  ⟨33804047, 5, [0, 18, 65]⟩,
  ⟨33936967, 5, [0, 1, 1, 3, 371]⟩,
  ⟨34200337, 5, [0, 0, 0, 0, 1, 402]⟩,
  ⟨34406741, 2, [0, 0, 2, 42, 242]⟩,
  ⟨34460611, 2, [0, 1, 2, 427]⟩,
  ⟨34475921, 3, [0, 0, 0, 0, 2, 386]⟩,
  ⟨34610461, 14, [0, 0, 1, 2, 74]⟩,
  ⟨40059479, 11, [0, 19, 21]⟩,
  ⟨40745963, 2, [0, 510]⟩,
  ⟨41112593, 3, [0, 0, 0, 0, 8, 14]⟩,
  ⟨48681257, 3, [0, 0, 0, 5, 9, 259]⟩,
  ⟨50481463, 3, [0, 1, 16, 16]⟩,
  ⟨51001001, 3, [0, 0, 0, 2, 2, 2, 298]⟩,
  ⟨51016151, 7, [0, 2, 2, 6, 14]⟩,
  ⟨51109061, 2, [0, 0, 2, 454]⟩,
  ⟨53025491, 2, [0, 2, 3, 407]⟩,
  ⟨53033303, 5, [0, 3, 6, 80]⟩,
  ⟨58526269, 2, [0, 0, 1, 13, 25]⟩,
  ⟨63412673, 3, [0, 0, 0, 0, 0, 0, 11, 17]⟩,
  ⟨65017853, 2, [0, 0, 502]⟩,
  ⟨87325373, 2, [0, 0, 44, 322]⟩]

private def elevenBlock544 : Array PrimeNode := #[
  ⟨100410491, 6, [0, 2, 59, 286]⟩,
  ⟨101140411, 3, [0, 1, 2, 3, 3, 3]⟩,
  ⟨101552551, 3, [0, 1, 2, 2, 4, 304]⟩,
  ⟨101750843, 2, [0, 195, 260]⟩,
  ⟨103202023, 3, [0, 1, 3, 4, 360]⟩,
  ⟨103701203, 2, [0, 4, 7, 368]⟩,
  ⟨110053661, 2, [0, 0, 2, 66, 257]⟩,
  ⟨123401779, 2, [0, 1, 511]⟩,
  ⟨123683479, 3, [0, 1, 17, 23]⟩,
  ⟨123901279, 3, [0, 1, 512]⟩,
  ⟨124953749, 2, [0, 0, 39, 350]⟩,
  ⟨141747587, 2, [0, 94, 328]⟩,
  ⟨145901257, 5, [0, 0, 0, 1, 476]⟩,
  ⟨162759133, 5, [0, 0, 1, 1, 1, 1, 8, 274]⟩,
  ⟨203501687, 5, [0, 547]⟩,
  ⟨203548687, 3, [0, 1, 4, 39, 264]⟩,
  ⟨207020207, 5, [0, 33, 405]⟩,
  ⟨207402407, 5, [0, 549]⟩,
  ⟨213957547, 2, [0, 1, 4, 6, 8]⟩,
  ⟨235170953, 3, [0, 0, 0, 8, 121]⟩,
  ⟨235234019, 2, [0, 8, 468]⟩,
  ⟨242356909, 14, [0, 0, 1, 509]⟩,
  ⟨249907499, 2, [0, 554]⟩,
  ⟨355280281, 14, [0, 0, 0, 1, 2, 6, 347]⟩,
  ⟨367023367, 5, [0, 1, 1, 1, 479]⟩,
  ⟨367050367, 3, [0, 1, 1, 1, 1, 6, 335]⟩,
  ⟨367360067, 2, [0, 15, 138]⟩,
  ⟨368888867, 2, [0, 24, 443]⟩,
  ⟨375542207, 5, [0, 5, 6, 6, 8]⟩,
  ⟨436767671, 7, [0, 2, 12, 125]⟩,
  ⟨554163373, 2, [0, 0, 1, 1, 3, 448]⟩,
  ⟨601363601, 3, [0, 0, 0, 0, 2, 2, 13, 289]⟩]

private def elevenBlock576 : Array PrimeNode := #[
  ⟨717065717, 2, [0, 0, 9, 478]⟩,
  ⟨819867701, 2, [0, 0, 2, 2, 9, 374]⟩,
  ⟨876262627, 2, [0, 1, 1, 533]⟩,
  ⟨877013377, 10, [0, 0, 0, 0, 0, 0, 0, 1, 450]⟩,
  ⟨880429289, 3, [0, 0, 0, 550]⟩,
  ⟨1101191101, 2, [0, 0, 1, 2, 2, 459]⟩,
  ⟨1102030201, 11, [0, 0, 0, 1, 1, 2, 2, 11]⟩,
  ⟨1105333501, 2, [0, 0, 1, 2, 2, 2, 404]⟩,
  ⟨1122131221, 6, [0, 0, 1, 2, 3, 9, 41]⟩,
  ⟨1132333231, 7, [0, 1, 2, 3, 130]⟩,
  ⟨1144222441, 11, [0, 0, 0, 1, 2, 20, 333]⟩,
  ⟨1383818383, 3, [0, 1, 1, 64, 361]⟩,
  ⟨1760858579, 2, [0, 580]⟩,
  ⟨7916245829, 2, [0, 0, 52, 171]⟩,
  ⟨10000500001, 11, [0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2]⟩,
  ⟨10000900001, 3, [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 3]⟩,
  ⟨10001610001, 7, [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2]⟩,
  ⟨10002220001, 3, [0, 0, 0, 0, 0, 2, 2, 2, 2, 392]⟩,
  ⟨10002520001, 3, [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 4]⟩,
  ⟨10003630001, 3, [0, 0, 0, 0, 2, 2, 2, 2, 3, 5]⟩,
  ⟨10008180001, 37, [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2]⟩,
  ⟨10013031001, 22, [0, 0, 0, 1, 1, 1, 2, 2, 2, 3]⟩,
  ⟨10013131001, 3, [0, 0, 0, 2, 2, 2, 15, 353]⟩,
  ⟨10014741001, 17, [0, 0, 0, 1, 1, 2, 2, 2, 4, 315]⟩,
  ⟨10016961001, 21, [0, 0, 0, 1, 2, 2, 2, 6, 16]⟩,
  ⟨10021512001, 11, [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 7]⟩,
  ⟨10021912001, 3, [0, 0, 0, 0, 0, 0, 2, 2, 2, 429]⟩,
  ⟨10022722001, 3, [0, 0, 0, 0, 2, 2, 2, 466]⟩,
  ⟨10022922001, 31, [0, 0, 0, 0, 1, 1, 2, 2, 2, 3]⟩,
  ⟨10023232001, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 45]⟩,
  ⟨10023732001, 7, [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 372]⟩,
  ⟨10023832001, 6, [0, 0, 0, 0, 0, 0, 2, 2, 2, 3, 3]⟩]

private def elevenBlock608 : Array PrimeNode := #[
  ⟨10024042001, 6, [0, 0, 0, 0, 2, 2, 2, 3, 403]⟩,
  ⟨10027072001, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 4]⟩,
  ⟨10027272001, 11, [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 9]⟩,
  ⟨10035553001, 6, [0, 0, 0, 2, 2, 2, 4, 7]⟩,
  ⟨10037173001, 3, [0, 0, 0, 2, 2, 2, 88]⟩,
  ⟨10037773001, 3, [0, 0, 0, 2, 2, 2, 490]⟩,
  ⟨10050505001, 3, [0, 0, 0, 2, 2, 2, 2, 104]⟩,
  ⟨10052125001, 6, [0, 0, 0, 2, 2, 2, 2, 2, 2]⟩,
  ⟨10055055001, 7, [0, 0, 0, 1, 2, 2, 2, 2, 25]⟩,
  ⟨10055155001, 7, [0, 0, 0, 2, 2, 2, 2, 4, 352]⟩,
  ⟨10060006001, 3, [0, 0, 0, 0, 2, 2, 2, 4, 7]⟩,
  ⟨10060806001, 23, [0, 0, 0, 0, 1, 2, 2, 2, 3, 363]⟩,
  ⟨10060906001, 3, [0, 0, 0, 0, 2, 2, 2, 6, 375]⟩,
  ⟨10066066001, 3, [0, 0, 0, 0, 2, 2, 2, 49]⟩,
  ⟨10070707001, 3, [0, 0, 0, 2, 2, 2, 12, 367]⟩,
  ⟨10077177001, 7, [0, 0, 0, 1, 2, 2, 2, 4, 376]⟩,
  ⟨10081818001, 7, [0, 0, 0, 0, 1, 1, 2, 2, 2, 7]⟩,
  ⟨10090009001, 3, [0, 0, 0, 2, 2, 2, 491]⟩,
  ⟨10100600101, 2, [0, 0, 1, 1, 1, 2, 2, 12]⟩,
  ⟨10101810101, 2, [0, 0, 2, 2, 168]⟩,
  ⟨10102220101, 2, [0, 0, 1, 1, 1, 2, 2, 3, 70]⟩,
  ⟨10103330101, 2, [0, 0, 1, 2, 2, 223]⟩,
  ⟨10104740101, 10, [0, 0, 1, 1, 2, 2, 3, 5, 329]⟩,
  ⟨10105250101, 6, [0, 0, 1, 2, 2, 4, 8, 9]⟩,
  ⟨10111311101, 2, [0, 0, 2, 2, 4, 9, 90]⟩,
  ⟨10111511101, 6, [0, 0, 1, 2, 2, 161]⟩,
  ⟨10113131101, 2, [0, 0, 1, 2, 2, 519]⟩,
  ⟨10113431101, 6, [0, 0, 1, 2, 2, 520]⟩,
  ⟨10113731101, 10, [0, 0, 1, 1, 2, 2, 4, 99]⟩,
  ⟨10114041101, 2, [0, 0, 2, 2, 545]⟩,
  ⟨10124042101, 6, [0, 0, 1, 2, 2, 9, 9]⟩,
  ⟨10125252101, 2, [0, 0, 2, 2, 156]⟩]

private def elevenBlock640 : Array PrimeNode := #[
  ⟨10126062101, 2, [0, 0, 2, 2, 3, 4, 432]⟩,
  ⟨10126362101, 2, [0, 0, 2, 2, 9, 51]⟩,
  ⟨10126562101, 2, [0, 0, 1, 2, 2, 521]⟩,
  ⟨10127772101, 2, [0, 0, 2, 2, 6, 475]⟩,
  ⟨10129292101, 6, [0, 0, 1, 1, 2, 2, 493]⟩,
  ⟨10130003101, 14, [0, 0, 1, 1, 1, 2, 2, 3, 19]⟩,
  ⟨10130703101, 2, [0, 0, 2, 2, 3, 7, 17]⟩,
  ⟨10133333101, 2, [0, 0, 1, 1, 2, 2, 4, 8]⟩,
  ⟨10138883101, 2, [0, 0, 1, 2, 2, 522]⟩,
  ⟨10139193101, 2, [0, 0, 2, 2, 148]⟩,
  ⟨10140204101, 3, [0, 0, 2, 2, 5, 13, 351]⟩,
  ⟨10141014101, 3, [0, 0, 2, 2, 3, 122]⟩,
  ⟨10141214101, 2, [0, 0, 1, 2, 2, 523]⟩,
  ⟨10143134101, 2, [0, 0, 1, 1, 2, 2, 4, 421]⟩,
  ⟨10150005101, 2, [0, 0, 2, 2, 12, 25]⟩,
  ⟨10155255101, 2, [0, 0, 2, 2, 546]⟩,
  ⟨10155555101, 3, [0, 0, 2, 2, 7, 13, 330]⟩,
  ⟨10161116101, 22, [0, 0, 1, 1, 2, 2, 12, 85]⟩,
  ⟨10161216101, 2, [0, 0, 2, 2, 3, 25, 25]⟩,
  ⟨10177077101, 2, [0, 0, 2, 2, 91, 349]⟩,
  ⟨10177677101, 2, [0, 0, 2, 2, 8, 78]⟩,
  ⟨10180808101, 2, [0, 0, 1, 1, 2, 2, 494]⟩,
  ⟨10181018101, 2, [0, 0, 1, 2, 2, 4, 47]⟩,
  ⟨10191119101, 2, [0, 0, 1, 2, 2, 9, 428]⟩,
  ⟨10200200201, 3, [0, 0, 0, 2, 2, 535]⟩,
  ⟨10202320201, 7, [0, 0, 0, 1, 2, 2, 503]⟩,
  ⟨10202620201, 13, [0, 0, 0, 1, 2, 2, 504]⟩,
  ⟨10203230201, 3, [0, 0, 0, 2, 2, 536]⟩,
  ⟨10204540201, 13, [0, 0, 0, 1, 1, 2, 2, 469]⟩,
  ⟨10204940201, 3, [0, 0, 0, 2, 2, 3, 5, 6]⟩,
  ⟨10210001201, 6, [0, 0, 0, 0, 2, 2, 3, 143]⟩,
  ⟨10210501201, 7, [0, 0, 0, 0, 1, 2, 2, 7, 389]⟩]

private def elevenBlock672 : Array PrimeNode := #[
  ⟨10210601201, 6, [0, 0, 0, 0, 2, 2, 6, 6]⟩,
  ⟨10212121201, 17, [0, 0, 0, 0, 1, 2, 2, 16, 24]⟩,
  ⟨10213331201, 3, [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 440]⟩,
  ⟨10214341201, 29, [0, 0, 0, 0, 1, 1, 2, 2, 3, 6]⟩,
  ⟨10214441201, 3, [0, 0, 0, 0, 2, 2, 514]⟩,
  ⟨10214641201, 11, [0, 0, 0, 0, 1, 2, 2, 483]⟩,
  ⟨10218181201, 13, [0, 0, 0, 0, 1, 2, 2, 53]⟩,
  ⟨10221112201, 19, [0, 0, 0, 1, 2, 2, 5, 431]⟩,
  ⟨10221812201, 3, [0, 0, 0, 2, 2, 537]⟩,
  ⟨10223132201, 3, [0, 0, 0, 2, 2, 9, 442]⟩,
  ⟨10223332201, 7, [0, 0, 0, 1, 1, 2, 2, 63]⟩,
  ⟨10224742201, 13, [0, 0, 0, 1, 2, 2, 505]⟩,
  ⟨10226062201, 14, [0, 0, 0, 1, 2, 2, 7, 8]⟩,
  ⟨10226762201, 3, [0, 0, 0, 2, 2, 50, 359]⟩,
  ⟨10227772201, 14, [0, 0, 0, 1, 2, 2, 7, 9]⟩,
  ⟨10228282201, 13, [0, 0, 0, 1, 1, 2, 2, 470]⟩,
  ⟨10229092201, 7, [0, 0, 0, 1, 1, 2, 2, 471]⟩,
  ⟨10232123201, 3, [0, 0, 0, 0, 0, 0, 2, 2, 5, 6]⟩,
  ⟨10232923201, 11, [0, 0, 0, 0, 0, 0, 1, 2, 2, 447]⟩,
  ⟨10233433201, 7, [0, 0, 0, 0, 1, 2, 2, 17, 338]⟩,
  ⟨10233833201, 6, [0, 0, 0, 0, 2, 2, 7, 9]⟩,
  ⟨10234043201, 3, [0, 0, 0, 0, 0, 0, 2, 2, 8, 14]⟩,
  ⟨10236263201, 3, [0, 0, 0, 0, 0, 2, 2, 29, 323]⟩,
  ⟨10236463201, 7, [0, 0, 0, 0, 0, 1, 1, 2, 2, 435]⟩,
  ⟨10236563201, 3, [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 441]⟩,
  ⟨10237273201, 19, [0, 0, 0, 0, 1, 1, 2, 2, 3, 4]⟩,
  ⟨10238183201, 6, [0, 0, 0, 0, 0, 2, 2, 3, 8]⟩,
  ⟨10238383201, 11, [0, 0, 0, 0, 0, 1, 2, 2, 77]⟩,
  ⟨10240504201, 13, [0, 0, 0, 1, 1, 2, 2, 6, 71]⟩,
  ⟨10244444201, 3, [0, 0, 0, 2, 2, 15, 123]⟩,
  ⟨10250305201, 7, [0, 0, 0, 0, 1, 1, 2, 2, 9]⟩,
  ⟨10251215201, 3, [0, 0, 0, 0, 0, 2, 2, 498]⟩]

private def elevenBlock704 : Array PrimeNode := #[
  ⟨10253335201, 13, [0, 0, 0, 0, 0, 1, 2, 2, 461]⟩,
  ⟨10255055201, 3, [0, 0, 0, 0, 0, 2, 2, 5, 5]⟩,
  ⟨10258585201, 17, [0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 317]⟩,
  ⟨10261516201, 21, [0, 0, 0, 1, 2, 2, 5, 6]⟩,
  ⟨10263136201, 7, [0, 0, 0, 1, 2, 2, 14, 380]⟩,
  ⟨10266266201, 3, [0, 0, 0, 2, 2, 7, 8, 25]⟩,
  ⟨10270007201, 3, [0, 0, 0, 0, 0, 2, 2, 499]⟩,
  ⟨10270207201, 13, [0, 0, 0, 0, 0, 1, 2, 2, 4, 383]⟩,
  ⟨10272227201, 3, [0, 0, 0, 0, 0, 0, 0, 2, 2, 160]⟩,
  ⟨10272427201, 17, [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 25]⟩,
  ⟨10276667201, 3, [0, 0, 0, 0, 0, 0, 2, 2, 16, 319]⟩,
  ⟨10281118201, 11, [0, 0, 0, 1, 2, 2, 506]⟩,
  ⟨10288888201, 17, [0, 0, 0, 1, 1, 2, 2, 472]⟩,
  ⟨10291219201, 11, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 70]⟩,
  ⟨10291519201, 7, [0, 0, 0, 0, 0, 1, 2, 2, 462]⟩,
  ⟨10292929201, 23, [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 27]⟩,
  ⟨10300900301, 2, [0, 0, 2, 2, 237]⟩,
  ⟨10301110301, 3, [0, 0, 2, 2, 5, 7, 9]⟩,
  ⟨10301910301, 10, [0, 0, 1, 1, 2, 2, 4, 422]⟩,
  ⟨10304440301, 2, [0, 0, 2, 2, 3, 3, 3, 4]⟩,
  ⟨10307170301, 2, [0, 0, 2, 2, 3, 71]⟩,
  ⟨10307370301, 13, [0, 0, 1, 2, 2, 6, 444]⟩,
  ⟨10308180301, 6, [0, 0, 1, 2, 2, 4, 24]⟩,
  ⟨10310001301, 6, [0, 0, 1, 1, 1, 2, 2, 26]⟩,
  ⟨10310301301, 6, [0, 0, 1, 2, 2, 5, 5, 5]⟩,
  ⟨10314141301, 2, [0, 0, 1, 1, 2, 2, 179]⟩,
  ⟨10319091301, 2, [0, 0, 1, 1, 2, 2, 3, 3, 362]⟩,
  ⟨10320202301, 3, [0, 0, 2, 2, 548]⟩,
  ⟨10321012301, 11, [0, 0, 2, 2, 244]⟩,
  ⟨10322022301, 6, [0, 0, 1, 2, 2, 526]⟩,
  ⟨10330503301, 2, [0, 0, 1, 1, 2, 2, 5, 7]⟩,
  ⟨10333033301, 3, [0, 0, 2, 2, 13, 53]⟩]

private def elevenBlock736 : Array PrimeNode := #[
  ⟨10333933301, 2, [0, 0, 2, 2, 187]⟩,
  ⟨10338183301, 2, [0, 0, 1, 2, 2, 527]⟩,
  ⟨10340404301, 2, [0, 0, 2, 2, 203]⟩,
  ⟨10352025301, 2, [0, 0, 1, 2, 2, 10, 25]⟩,
  ⟨10353535301, 2, [0, 0, 2, 2, 30, 95]⟩,
  ⟨10370107301, 2, [0, 0, 2, 2, 3, 133]⟩,
  ⟨10383138301, 2, [0, 0, 1, 2, 2, 529]⟩,
  ⟨10390309301, 2, [0, 0, 2, 2, 3, 13, 379]⟩,
  ⟨10391119301, 2, [0, 0, 2, 2, 20, 436]⟩,
  ⟨10399399301, 2, [0, 0, 2, 2, 108, 342]⟩,
  ⟨10400300401, 11, [0, 0, 0, 0, 1, 2, 2, 3, 11]⟩,
  ⟨10403330401, 11, [0, 0, 0, 0, 0, 1, 1, 2, 2, 17]⟩,
  ⟨10411311401, 3, [0, 0, 0, 2, 2, 3, 67]⟩,
  ⟨10411511401, 13, [0, 0, 0, 1, 1, 2, 2, 11, 344]⟩,
  ⟨10414641401, 3, [0, 0, 0, 2, 2, 44, 370]⟩,
  ⟨10415451401, 6, [0, 0, 0, 2, 2, 12, 13]⟩,
  ⟨10416461401, 7, [0, 0, 0, 1, 1, 2, 2, 24]⟩,
  ⟨10421012401, 11, [0, 0, 0, 0, 1, 2, 2, 484]⟩,
  ⟨10422122401, 7, [0, 0, 0, 0, 0, 1, 1, 2, 2, 20]⟩,
  ⟨10430103401, 3, [0, 0, 0, 2, 2, 29, 50]⟩,
  ⟨10440504401, 3, [0, 0, 0, 0, 2, 2, 515]⟩,
  ⟨10445454401, 6, [0, 0, 0, 0, 0, 0, 2, 2, 16, 321]⟩,
  ⟨10499199401, 3, [0, 0, 0, 2, 2, 94]⟩,
  ⟨10501210501, 7, [0, 0, 1, 2, 2, 2, 4, 11]⟩,
  ⟨10551515501, 2, [0, 0, 2, 2, 2, 116]⟩,
  ⟨10555555501, 2, [0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2]⟩,
  ⟨10561616501, 3, [0, 0, 2, 2, 2, 107]⟩,
  ⟨10571717501, 2, [0, 0, 2, 2, 2, 2, 124]⟩,
  ⟨10580008501, 6, [0, 0, 1, 1, 2, 2, 2, 23]⟩,
  ⟨10601110601, 3, [0, 0, 0, 2, 2, 24, 27]⟩,
  ⟨10606660601, 3, [0, 0, 0, 2, 2, 539]⟩,
  ⟨10611111601, 11, [0, 0, 0, 0, 1, 1, 2, 2, 9]⟩]

private def elevenBlock768 : Array PrimeNode := #[
  ⟨10616161601, 3, [0, 0, 0, 0, 0, 0, 2, 2, 4, 399]⟩,
  ⟨10636063601, 3, [0, 0, 0, 0, 2, 2, 6, 76]⟩,
  ⟨10660606601, 3, [0, 0, 0, 2, 2, 3, 3, 424]⟩,
  ⟨10661116601, 3, [0, 0, 0, 2, 2, 7, 30]⟩,
  ⟨10666666601, 3, [0, 0, 0, 2, 2, 12, 430]⟩,
  ⟨10696669601, 3, [0, 0, 0, 0, 0, 2, 2, 180]⟩,
  ⟨10715051701, 6, [0, 0, 1, 1, 2, 2, 496]⟩,
  ⟨10717371701, 2, [0, 0, 2, 2, 3, 70]⟩,
  ⟨10770107701, 2, [0, 0, 1, 2, 2, 4, 68]⟩,
  ⟨10777377701, 2, [0, 0, 2, 2, 231]⟩,
  ⟨10838083801, 7, [0, 0, 0, 1, 2, 2, 507]⟩,
  ⟨10880108801, 3, [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4, 6]⟩,
  ⟨10881718801, 11, [0, 0, 0, 0, 1, 2, 2, 486]⟩,
  ⟨10911111901, 11, [0, 0, 1, 2, 2, 5, 16]⟩,
  ⟨10990909901, 2, [0, 0, 2, 2, 201]⟩,
  ⟨11001410011, 2, [0, 1, 1, 1, 2, 531]⟩,
  ⟨11002820011, 2, [0, 1, 2, 3, 5, 7, 357]⟩,
  ⟨11003930011, 10, [0, 1, 1, 2, 22, 437]⟩,
  ⟨11006060011, 2, [0, 1, 2, 4, 16, 396]⟩,
  ⟨11006660011, 7, [0, 1, 2, 196, 324]⟩,
  ⟨11007170011, 2, [0, 1, 1, 2, 17, 30]⟩,
  ⟨11008080011, 2, [0, 2, 22, 500]⟩,
  ⟨11009190011, 2, [0, 2, 3, 5, 162]⟩,
  ⟨11010401011, 7, [0, 1, 1, 1, 2, 3, 7, 71]⟩,
  ⟨11010701011, 3, [0, 1, 2, 568]⟩,
  ⟨11011511011, 7, [0, 1, 2, 569]⟩,
  ⟨11011911011, 2, [0, 2, 581]⟩,
  ⟨11012121011, 2, [0, 2, 4, 8, 10, 339]⟩,
  ⟨11013731011, 2, [0, 1, 1, 2, 6, 8, 378]⟩,
  ⟨11013831011, 7, [0, 2, 3, 5, 14, 14]⟩,
  ⟨11020302011, 2, [0, 2, 582]⟩,
  ⟨11020802011, 7, [0, 1, 2, 570]⟩]

private def elevenBlock800 : Array PrimeNode := #[
  ⟨11021312011, 3, [0, 1, 2, 56, 433]⟩,
  ⟨11021412011, 7, [0, 2, 3, 9, 15]⟩,
  ⟨11022122011, 2, [0, 1, 2, 69, 129]⟩,
  ⟨11022522011, 2, [0, 2, 22, 132]⟩,
  ⟨11022822011, 2, [0, 2, 42, 473]⟩,
  ⟨11023532011, 10, [0, 1, 1, 2, 15, 451]⟩,
  ⟨11024042011, 2, [0, 1, 2, 13, 27]⟩,
  ⟨11024342011, 10, [0, 1, 1, 2, 4, 492]⟩,
  ⟨11030103011, 2, [0, 2, 220, 356]⟩,
  ⟨11031113011, 3, [0, 1, 2, 23, 75]⟩,
  ⟨11039993011, 2, [0, 1, 1, 1, 1, 1, 2, 464]⟩,
  ⟨11042124011, 2, [0, 2, 24, 28]⟩,
  ⟨11045154011, 6, [0, 2, 4, 544]⟩,
  ⟨11053035011, 2, [0, 2, 6, 542]⟩,
  ⟨11053335011, 2, [0, 2, 583]⟩,
  ⟨11055555011, 2, [0, 2, 29, 489]⟩,
  ⟨11056565011, 3, [0, 1, 2, 81, 410]⟩,
  ⟨11062626011, 2, [0, 2, 183, 390]⟩,
  ⟨11066166011, 2, [0, 2, 7, 47, 369]⟩,
  ⟨11066666011, 2, [0, 1, 2, 571]⟩,
  ⟨11100400111, 6, [0, 1, 1, 1, 2, 532]⟩,
  ⟨11100500111, 7, [0, 2, 3, 73, 385]⟩,
  ⟨11102320111, 3, [0, 1, 2, 3, 8, 122]⟩,
  ⟨11103530111, 14, [0, 2, 6, 18, 417]⟩,
  ⟨11104040111, 13, [0, 2, 6, 240]⟩,
  ⟨11106160111, 23, [0, 1, 1, 2, 551]⟩,
  ⟨11110201111, 7, [0, 1, 1, 1, 2, 13, 416]⟩,
  ⟨11112721111, 3, [0, 1, 1, 2, 213]⟩,
  ⟨11115151111, 3, [0, 1, 1, 2, 3, 134]⟩,
  ⟨11117771111, 13, [0, 2, 166, 400]⟩,
  ⟨11119991111, 13, [0, 2, 7, 540]⟩,
  ⟨11120102111, 17, [0, 2, 5, 235]⟩]

private def elevenBlock832 : Array PrimeNode := #[
  ⟨11124442111, 3, [0, 1, 2, 71, 418]⟩,
  ⟨11127772111, 6, [0, 1, 2, 3, 3, 5, 6]⟩,
  ⟨11131513111, 3, [0, 1, 1, 2, 552]⟩,
  ⟨11131613111, 11, [0, 2, 174, 393]⟩,
  ⟨11135353111, 7, [0, 1, 2, 3, 538]⟩,
  ⟨11151115111, 3, [0, 1, 1, 2, 553]⟩,
  ⟨11155555111, 3, [0, 1, 2, 3, 3, 12, 55]⟩,
  ⟨11188888111, 3, [0, 1, 1, 2, 12, 18]⟩,
  ⟨11199199111, 11, [0, 1, 2, 4, 524]⟩,
  ⟨11216161211, 2, [0, 2, 30, 138]⟩,
  ⟨11221312211, 2, [0, 2, 584]⟩,
  ⟨11222022211, 2, [0, 1, 2, 3, 14, 426]⟩,
  ⟨11222922211, 2, [0, 1, 2, 12, 487]⟩,
  ⟨11241214211, 2, [0, 2, 65, 151]⟩,
  ⟨11251515211, 3, [0, 1, 2, 5, 518]⟩,
  ⟨11261616211, 10, [0, 1, 1, 2, 5, 37]⟩,
  ⟨11266266211, 22, [0, 1, 2, 572]⟩,
  ⟨11281218211, 2, [0, 1, 1, 2, 86, 364]⟩,
  ⟨11299299211, 7, [0, 1, 1, 2, 208]⟩,
  ⟨11317371311, 11, [0, 2, 3, 113, 358]⟩,
  ⟨11323332311, 7, [0, 2, 585]⟩,
  ⟨11353535311, 15, [0, 1, 2, 5, 7, 8]⟩,
  ⟨11361116311, 29, [0, 1, 2, 7, 200]⟩,
  ⟨11393139311, 7, [0, 2, 3, 557]⟩,
  ⟨11412421411, 14, [0, 1, 2, 5, 184]⟩,
  ⟨11414441411, 6, [0, 2, 6, 12, 55]⟩,
  ⟨11416661411, 7, [0, 2, 3, 3, 4, 446]⟩,
  ⟨11424442411, 7, [0, 1, 1, 2, 9, 463]⟩,
  ⟨11442224411, 2, [0, 2, 586]⟩,
  ⟨11474747411, 2, [0, 2, 3, 27, 439]⟩,
  ⟨11511111511, 6, [0, 1, 1, 2, 58, 387]⟩,
  ⟨11616161611, 2, [0, 1, 2, 19, 28]⟩]

private def elevenBlock864 : Array PrimeNode := #[
  ⟨11819991811, 11, [0, 1, 2, 4, 54, 334]⟩,
  ⟨11881818811, 3, [0, 1, 1, 2, 9, 465]⟩,
  ⟨11991119911, 7, [0, 1, 2, 3, 4, 92]⟩,
  ⟨12011011021, 2, [0, 0, 1, 1, 1, 2, 6, 17]⟩,
  ⟨12022222021, 6, [0, 0, 1, 2, 9, 480]⟩,
  ⟨12027272021, 2, [0, 0, 2, 575]⟩,
  ⟨12110101121, 7, [0, 0, 0, 0, 0, 0, 0, 2, 5, 12]⟩,
  ⟨12113331121, 7, [0, 0, 0, 0, 1, 1, 2, 4, 30]⟩,
  ⟨12114241121, 3, [0, 0, 0, 0, 0, 2, 190]⟩,
  ⟨12115551121, 13, [0, 0, 0, 0, 1, 2, 534]⟩,
  ⟨12121212121, 13, [0, 0, 0, 1, 2, 12, 55]⟩,
  ⟨12121512121, 7, [0, 0, 0, 1, 1, 2, 10, 27]⟩,
  ⟨12123132121, 23, [0, 0, 0, 1, 1, 2, 4, 110]⟩,
  ⟨12126262121, 15, [0, 0, 0, 2, 3, 207]⟩,
  ⟨12144144121, 11, [0, 0, 0, 1, 2, 7, 168]⟩,
  ⟨12152125121, 3, [0, 0, 0, 0, 0, 0, 2, 140]⟩,
  ⟨12155155121, 6, [0, 0, 0, 0, 2, 9, 32]⟩,
  ⟨12192129121, 22, [0, 0, 0, 0, 0, 1, 2, 513]⟩,
  ⟨12210101221, 10, [0, 0, 1, 2, 558]⟩,
  ⟨12210201221, 10, [0, 0, 2, 3, 3, 52]⟩,
  ⟨12211811221, 2, [0, 0, 1, 2, 3, 128]⟩,
  ⟨12211911221, 2, [0, 0, 2, 10, 195]⟩,
  ⟨12212321221, 6, [0, 0, 1, 1, 2, 4, 477]⟩,
  ⟨12212921221, 11, [0, 0, 1, 2, 559]⟩,
  ⟨12220202221, 6, [0, 0, 1, 2, 8, 26]⟩,
  ⟨12222122221, 6, [0, 0, 1, 1, 2, 3, 4, 24]⟩,
  ⟨12225552221, 3, [0, 0, 2, 3, 543]⟩,
  ⟨12231113221, 2, [0, 0, 1, 1, 2, 29, 398]⟩,
  ⟨12312121321, 17, [0, 0, 0, 1, 1, 2, 525]⟩,
  ⟨12313231321, 14, [0, 0, 0, 1, 2, 5, 482]⟩,
  ⟨12313331321, 3, [0, 0, 0, 2, 24, 458]⟩,
  ⟨12324242321, 3, [0, 0, 0, 0, 2, 5, 495]⟩]

private def elevenBlock896 : Array PrimeNode := #[
  ⟨12331313321, 7, [0, 0, 0, 2, 22, 141]⟩,
  ⟨12402777787, 2, [0, 1, 3, 3, 3, 10, 17]⟩,
  ⟨12421212421, 6, [0, 0, 1, 2, 560]⟩,
  ⟨12444144421, 2, [0, 0, 1, 2, 561]⟩,
  ⟨12522122521, 7, [0, 0, 0, 1, 2, 7, 7, 21]⟩,
  ⟨12522222521, 6, [0, 0, 0, 2, 144, 366]⟩,
  ⟨12661216621, 2, [0, 0, 1, 2, 5, 501]⟩,
  ⟨12722722721, 3, [0, 0, 0, 0, 0, 2, 45, 384]⟩,
  ⟨12812121821, 2, [0, 0, 2, 19, 485]⟩,
  ⟨12822122821, 6, [0, 0, 1, 2, 5, 11, 388]⟩,
  ⟨12999199921, 13, [0, 0, 0, 0, 1, 2, 3, 481]⟩,
  ⟨12999299921, 3, [0, 0, 0, 0, 2, 7, 82]⟩,
  ⟨13100300131, 3, [0, 1, 2, 6, 14, 86]⟩,
  ⟨13103030131, 10, [0, 1, 2, 573]⟩,
  ⟨13113131131, 2, [0, 1, 1, 2, 4, 10, 14]⟩,
  ⟨13130103131, 2, [0, 2, 19, 50]⟩,
  ⟨13131113131, 2, [0, 1, 1, 2, 556]⟩,
  ⟨13139393131, 2, [0, 1, 1, 1, 1, 2, 154]⟩,
  ⟨13232123231, 19, [0, 2, 6, 126]⟩,
  ⟨13314441331, 2, [0, 1, 1, 2, 7, 17, 332]⟩,
  ⟨13316661331, 2, [0, 1, 2, 3, 541]⟩,
  ⟨13321312331, 2, [0, 2, 99, 139]⟩,
  ⟨13323132331, 2, [0, 1, 2, 116, 395]⟩,
  ⟨13331113331, 6, [0, 2, 21, 135]⟩,
  ⟨13331713331, 6, [0, 2, 5, 8, 20]⟩,
  ⟨13334343331, 10, [0, 1, 2, 3, 4, 474]⟩,
  ⟨13337173331, 2, [0, 2, 5, 54, 381]⟩,
  ⟨13341114331, 3, [0, 1, 2, 46, 445]⟩,
  ⟨13343134331, 2, [0, 2, 27, 497]⟩,
  ⟨13377777331, 2, [0, 1, 2, 29, 460]⟩,
  ⟨13441314431, 29, [0, 2, 87, 149]⟩,
  ⟨13513531531, 2, [0, 1, 2, 12, 19, 55]⟩]

private def elevenBlock928 : Array PrimeNode := #[
  ⟨13616661631, 3, [0, 1, 2, 4, 5, 88]⟩,
  ⟨13838183831, 17, [0, 2, 587]⟩,
  ⟨13838383831, 3, [0, 1, 2, 27, 74]⟩,
  ⟨13883338831, 6, [0, 1, 2, 6, 516]⟩,
  ⟨13919391931, 2, [0, 1, 2, 210]⟩,
  ⟨14111111141, 2, [0, 0, 2, 3, 3, 7, 15]⟩,
  ⟨14114041141, 2, [0, 0, 1, 2, 564]⟩,
  ⟨14141414141, 3, [0, 0, 2, 3, 12, 55]⟩,
  ⟨14144644141, 19, [0, 0, 1, 2, 4, 19, 35]⟩,
  ⟨14211211241, 3, [0, 0, 0, 2, 567]⟩,
  ⟨14341314341, 2, [0, 0, 2, 576]⟩,
  ⟨14421412441, 11, [0, 0, 0, 1, 1, 2, 530]⟩,
  ⟨14431313441, 3, [0, 0, 0, 0, 0, 2, 10, 114]⟩,
  ⟨14477777441, 3, [0, 0, 0, 0, 0, 2, 3, 61]⟩,
  ⟨14541414541, 19, [0, 0, 1, 2, 565]⟩,
  ⟨14641614641, 6, [0, 0, 0, 0, 2, 15, 16]⟩,
  ⟨14811411841, 13, [0, 0, 0, 0, 0, 0, 0, 1, 2, 6, 6]⟩,
  ⟨14994449941, 2, [0, 0, 1, 2, 566]⟩,
  ⟨15121212151, 13, [0, 1, 2, 2, 4, 42]⟩,
  ⟨15141414151, 15, [0, 1, 1, 2, 2, 137]⟩,
  ⟨15211511251, 2, [0, 1, 2, 2, 2, 2, 5, 377]⟩,
  ⟨15353335351, 3, [0, 1, 1, 1, 1, 1, 2, 2, 33]⟩,
  ⟨15858585851, 2, [0, 2, 2, 77, 97]⟩,
  ⟨16116561161, 3, [0, 0, 0, 2, 3, 34, 382]⟩,
  ⟨17777177771, 2, [0, 2, 4, 9, 97]⟩,
  ⟨17794444279, 3, [0, 1, 5, 145, 348]⟩,
  ⟨18111111181, 2, [0, 0, 1, 2, 83, 401]⟩,
  ⟨18118881181, 2, [0, 0, 1, 1, 2, 6, 173]⟩,
  ⟨18818181881, 3, [0, 0, 0, 2, 193, 345]⟩,
  ⟨19199999191, 3, [0, 1, 2, 49, 455]⟩,
  ⟨31133133113, 3, [0, 0, 0, 159, 453]⟩,
  ⟨33113131133, 2, [0, 0, 9, 30, 146]⟩]

private def elevenBlock960 : Array PrimeNode := #[
  ⟨33335353333, 2, [0, 0, 1, 1, 1, 1, 1, 1, 130]⟩,
  ⟨33377377333, 7, [0, 0, 1, 5, 562]⟩,
  ⟨33553335533, 2, [0, 0, 7, 14, 488]⟩,
  ⟨34343334343, 5, [0, 1, 1, 1, 1, 1, 1, 13, 51]⟩,
  ⟨34434443443, 2, [0, 1, 3, 577]⟩,
  ⟨35533333553, 3, [0, 0, 0, 0, 12, 55, 354]⟩,
  ⟨35553535553, 3, [0, 0, 0, 0, 0, 0, 52, 449]⟩,
  ⟨38388888383, 5, [0, 5, 97, 452]⟩,
  ⟨38883838883, 2, [0, 3, 199, 411]⟩,
  ⟨39394394393, 3, [0, 0, 0, 129, 467]⟩,
  ⟨49611111149, 2, [0, 0, 897]⟩,
  ⟨71177177117, 2, [0, 0, 251, 438]⟩,
  ⟨71177777117, 2, [0, 0, 953]⟩,
  ⟨73337773337, 3, [0, 0, 0, 20, 49, 60]⟩,
  ⟨73373337337, 5, [0, 0, 0, 1, 5, 563]⟩,
  ⟨73733733737, 3, [0, 0, 0, 5, 119, 412]⟩,
  ⟨74444444447, 5, [0, 340]⟩,
  ⟨75555555557, 2, [0, 0, 5, 84, 456]⟩,
  ⟨76676767667, 2, [0, 6, 287]⟩,
  ⟨77111111177, 3, [0, 0, 0, 4, 578]⟩,
  ⟨77177177177, 3, [0, 0, 0, 4, 579]⟩,
  ⟨77474747477, 2, [0, 0, 3, 33, 508]⟩,
  ⟨77477777477, 2, [0, 0, 4, 588]⟩,
  ⟨77677677677, 2, [0, 0, 32, 555]⟩,
  ⟨77777677777, 5, [0, 0, 0, 0, 1, 14, 528]⟩,
  ⟨78788788787, 2, [0, 969]⟩,
  ⟨91991119919, 17, [0, 22, 574]⟩,
  ⟨94994949949, 2, [0, 0, 1, 589]⟩,
  ⟨99222222299, 2, [0, 970]⟩,
  ⟨99595559599, 3, [0, 1, 219, 457]⟩,
  ⟨99929992999, 3, [0, 1, 4, 15, 517]⟩,
  ⟨99999199999, 3, [0, 1, 1, 1, 12, 55]⟩]

private def elevenRead (i : ℕ) : PrimeNode :=
  if i < 480 then
    if i < 224 then
      if i < 96 then
        if i < 32 then
          elevenBlock0[i % 32]!
        else
          if i < 64 then
            elevenBlock32[i % 32]!
          else
            elevenBlock64[i % 32]!
      else
        if i < 160 then
          if i < 128 then
            elevenBlock96[i % 32]!
          else
            elevenBlock128[i % 32]!
        else
          if i < 192 then
            elevenBlock160[i % 32]!
          else
            elevenBlock192[i % 32]!
    else
      if i < 352 then
        if i < 288 then
          if i < 256 then
            elevenBlock224[i % 32]!
          else
            elevenBlock256[i % 32]!
        else
          if i < 320 then
            elevenBlock288[i % 32]!
          else
            elevenBlock320[i % 32]!
      else
        if i < 416 then
          if i < 384 then
            elevenBlock352[i % 32]!
          else
            elevenBlock384[i % 32]!
        else
          if i < 448 then
            elevenBlock416[i % 32]!
          else
            elevenBlock448[i % 32]!
  else
    if i < 736 then
      if i < 608 then
        if i < 544 then
          if i < 512 then
            elevenBlock480[i % 32]!
          else
            elevenBlock512[i % 32]!
        else
          if i < 576 then
            elevenBlock544[i % 32]!
          else
            elevenBlock576[i % 32]!
      else
        if i < 672 then
          if i < 640 then
            elevenBlock608[i % 32]!
          else
            elevenBlock640[i % 32]!
        else
          if i < 704 then
            elevenBlock672[i % 32]!
          else
            elevenBlock704[i % 32]!
    else
      if i < 864 then
        if i < 800 then
          if i < 768 then
            elevenBlock736[i % 32]!
          else
            elevenBlock768[i % 32]!
        else
          if i < 832 then
            elevenBlock800[i % 32]!
          else
            elevenBlock832[i % 32]!
      else
        if i < 928 then
          if i < 896 then
            elevenBlock864[i % 32]!
          else
            elevenBlock896[i % 32]!
        else
          if i < 960 then
            elevenBlock928[i % 32]!
          else
            elevenBlock960[i % 32]!

private def elevenRows : List PatternWitness := [
  .divisor 21649, .collision 984 991, .collision 828 960, .collision 829 830, .collision 826 827, .collision 837 990, .keep, .collision 834 835, .collision 840 961, .collision 838 839,
  .collision 820 821, .collision 825 831, .collision 824 836, .collision 832 833, .collision 822 823, .collision 862 982, .collision 980 983, .collision 793 794, .collision 863 981, .collision 857 989,
  .collision 791 792, .collision 795 841, .collision 851 856, .collision 858 864, .collision 796 797, .collision 866 962, .collision 865 959, .collision 783 842, .keep, .collision 979 988,
  .collision 843 844, .collision 788 790, .collision 786 789, .collision 787 860, .collision 784 785, .collision 809 854, .collision 845 849, .collision 846 847, .collision 800 801, .collision 808 855,
  .collision 852 859, .collision 853 861, .collision 798 799, .collision 802 818, .collision 848 850, .collision 815 819, .collision 803 804, .collision 811 812, .collision 806 813, .collision 816 817,
  .collision 810 814, .collision 805 807, .collision 933 954, .keep, .collision 632 633, .collision 910 987, .collision 955 986, .collision 934 951, .collision 634 870, .collision 637 872,
  .collision 871 873, .collision 635 636, .collision 912 963, .collision 874 935, .collision 627 875, .collision 975 985, .collision 957 967, .collision 626 936, .collision 876 911, .collision 877 913,
  .collision 628 629, .collision 630 631, .collision 657 663, .collision 651 662, .collision 946 947, .collision 652 658, .collision 879 881, .collision 645 654, .collision 661 909, .collision 646 650,
  .collision 878 880, .collision 659 908, .collision 647 656, .collision 655 660, .collision 649 653, .collision 638 640, .collision 639 644, .collision 643 648, .collision 641 642, .collision 965 972,
  .collision 958 971, .collision 884 885, .collision 956 978, .collision 964 974, .collision 886 887, .collision 598 882, .collision 597 883, .collision 915 916, .collision 599 600, .collision 919 973,
  .collision 966 968, .collision 592 920, .collision 889 952, .collision 976 977, .collision 590 591, .collision 596 922, .collision 888 921, .collision 593 890, .collision 594 595, .collision 891 923,
  .collision 917 939, .collision 624 940, .collision 601 602, .collision 918 924, .collision 618 625, .collision 614 622, .collision 619 620, .collision 617 623, .collision 616 621, .collision 925 941,
  .collision 603 604, .collision 612 615, .collision 608 609, .collision 605 610, .collision 611 613, .collision 606 607, .collision 767 781, .collision 944 948, .collision 867 937, .collision 748 749,
  .collision 892 904, .collision 670 727, .collision 728 927, .collision 671 672, .collision 673 768, .collision 893 932, .collision 894 928, .collision 750 775, .collision 678 729, .collision 730 774,
  .collision 751 752, .collision 674 676, .collision 675 677, .collision 721 765, .collision 898 942, .collision 938 943, .collision 722 759, .collision 900 905, .collision 868 901, .collision 664 903,
  .collision 720 746, .collision 914 929, .collision 930 950, .collision 766 949, .collision 665 666, .collision 724 726, .collision 869 895, .collision 667 725, .collision 723 747, .collision 668 669,
  .collision 679 771, .collision 902 926, .collision 760 896, .collision 680 780, .collision 776 779, .collision 931 945, .collision 770 782, .collision 734 756, .collision 899 906, .collision 735 907,
  .collision 761 772, .collision 736 777, .collision 681 737, .collision 684 688, .collision 687 757, .collision 682 686, .collision 683 685, .collision 715 744, .collision 732 753, .collision 703 717,
  .collision 762 763, .collision 707 718, .collision 741 755, .collision 710 764, .collision 711 743, .collision 731 738, .collision 700 702, .collision 689 742, .collision 769 778, .collision 712 773,
  .collision 719 740, .collision 690 713, .collision 754 758, .collision 705 733, .collision 709 745, .collision 701 716, .collision 691 692, .collision 698 708, .collision 693 739, .collision 694 697,
  .collision 699 706, .collision 704 714, .collision 695 696]

private def elevenAllowed : List (List ℕ) :=
  ([11141414111, 11999199911, 13111311131] : List ℕ).map fun p => firstOccurrences (Nat.digits 10 p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes0 :
    (List.range' 0 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes32 :
    (List.range' 32 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes64 :
    (List.range' 64 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes96 :
    (List.range' 96 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes128 :
    (List.range' 128 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes160 :
    (List.range' 160 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes192 :
    (List.range' 192 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes224 :
    (List.range' 224 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes256 :
    (List.range' 256 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes288 :
    (List.range' 288 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes320 :
    (List.range' 320 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes352 :
    (List.range' 352 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes384 :
    (List.range' 384 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes416 :
    (List.range' 416 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes448 :
    (List.range' 448 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes480 :
    (List.range' 480 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes512 :
    (List.range' 512 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes544 :
    (List.range' 544 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes576 :
    (List.range' 576 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes608 :
    (List.range' 608 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes640 :
    (List.range' 640 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes672 :
    (List.range' 672 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes704 :
    (List.range' 704 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes736 :
    (List.range' 736 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes768 :
    (List.range' 768 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes800 :
    (List.range' 800 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes832 :
    (List.range' 832 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes864 :
    (List.range' 864 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes896 :
    (List.range' 896 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes928 :
    (List.range' 928 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes960 :
    (List.range' 960 32).all (nodeCheckWith elevenRead) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenPrimes : (List.range elevenSize).all (nodeCheckWith elevenRead) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound : i < 992 := List.mem_range.mp hi
  by_cases h : i < 32
  · exact List.all_eq_true.mp elevenPrimes0 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 64
  · exact List.all_eq_true.mp elevenPrimes32 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 96
  · exact List.all_eq_true.mp elevenPrimes64 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 128
  · exact List.all_eq_true.mp elevenPrimes96 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 160
  · exact List.all_eq_true.mp elevenPrimes128 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 192
  · exact List.all_eq_true.mp elevenPrimes160 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 224
  · exact List.all_eq_true.mp elevenPrimes192 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 256
  · exact List.all_eq_true.mp elevenPrimes224 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 288
  · exact List.all_eq_true.mp elevenPrimes256 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 320
  · exact List.all_eq_true.mp elevenPrimes288 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 352
  · exact List.all_eq_true.mp elevenPrimes320 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 384
  · exact List.all_eq_true.mp elevenPrimes352 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 416
  · exact List.all_eq_true.mp elevenPrimes384 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 448
  · exact List.all_eq_true.mp elevenPrimes416 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 480
  · exact List.all_eq_true.mp elevenPrimes448 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 512
  · exact List.all_eq_true.mp elevenPrimes480 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 544
  · exact List.all_eq_true.mp elevenPrimes512 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 576
  · exact List.all_eq_true.mp elevenPrimes544 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 608
  · exact List.all_eq_true.mp elevenPrimes576 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 640
  · exact List.all_eq_true.mp elevenPrimes608 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 672
  · exact List.all_eq_true.mp elevenPrimes640 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 704
  · exact List.all_eq_true.mp elevenPrimes672 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 736
  · exact List.all_eq_true.mp elevenPrimes704 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 768
  · exact List.all_eq_true.mp elevenPrimes736 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 800
  · exact List.all_eq_true.mp elevenPrimes768 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 832
  · exact List.all_eq_true.mp elevenPrimes800 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 864
  · exact List.all_eq_true.mp elevenPrimes832 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 896
  · exact List.all_eq_true.mp elevenPrimes864 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 928
  · exact List.all_eq_true.mp elevenPrimes896 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 960
  · exact List.all_eq_true.mp elevenPrimes928 i (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp elevenPrimes960 i (List.mem_range'_1.mpr (by omega))

private def elevenKeys := (canonicalWords 6).map (fun h => firstOccurrences (oddMirror h))

private theorem rowsValid_append {read : ℕ → PrimeNode} {size : ℕ} {allowed : List (List ℕ)}
    {ka kb : List (List ℕ)} {ra rb : List PatternWitness}
    (validA : rowsValid read size allowed ka ra = true)
    (validB : rowsValid read size allowed kb rb = true) :
    rowsValid read size allowed (ka ++ kb) (ra ++ rb) = true := by
  induction ka generalizing ra with
  | nil =>
    cases ra with
    | nil => exact validB
    | cons row ra => simp [rowsValid] at validA
  | cons key ka ih =>
    cases ra with
    | nil => simp [rowsValid] at validA
    | cons row ra =>
      simp only [rowsValid, Bool.and_eq_true] at validA
      simp only [List.cons_append, rowsValid, Bool.and_eq_true]
      exact ⟨validA.1, ih validA.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage0 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 0).take 16)
      ((elevenRows.drop 0).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage16 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 16).take 16)
      ((elevenRows.drop 16).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage32 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 32).take 16)
      ((elevenRows.drop 32).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage48 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 48).take 16)
      ((elevenRows.drop 48).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage64 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 64).take 16)
      ((elevenRows.drop 64).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage80 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 80).take 16)
      ((elevenRows.drop 80).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage96 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 96).take 16)
      ((elevenRows.drop 96).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage112 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 112).take 16)
      ((elevenRows.drop 112).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage128 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 128).take 16)
      ((elevenRows.drop 128).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage144 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 144).take 16)
      ((elevenRows.drop 144).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage160 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 160).take 16)
      ((elevenRows.drop 160).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage176 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 176).take 16)
      ((elevenRows.drop 176).take 16) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage192 :
    rowsValid elevenRead elevenSize elevenAllowed ((elevenKeys.drop 192).take 16)
      ((elevenRows.drop 192).take 16) = true := by decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem elevenCoverage : rowsValid elevenRead elevenSize elevenAllowed elevenKeys elevenRows = true := by
  exact rowsValid_append elevenCoverage0 (rowsValid_append elevenCoverage16 (rowsValid_append elevenCoverage32 (rowsValid_append elevenCoverage48 (rowsValid_append elevenCoverage64 (rowsValid_append elevenCoverage80 (rowsValid_append elevenCoverage96 (rowsValid_append elevenCoverage112 (rowsValid_append elevenCoverage128 (rowsValid_append elevenCoverage144 (rowsValid_append elevenCoverage160 (rowsValid_append elevenCoverage176 (elevenCoverage192))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_bound_twelve_digits :
    Set.ncard {p : ℕ | IsTerm p ∧ p < 10^12} ≤ 4 := by
  calc
    _ ≤ elevenAllowed.toFinset.card + 1 := by
      apply ncard_le_of_odd_pattern_keys
      intro p term bound odd
      have hhi : (Nat.digits 10 p).length ≤ 12 :=
        (Nat.digits_length_le_iff (by decide) p).mpr bound
      have hlo : 10 < (Nat.digits 10 p).length := by
        by_contra! h
        have pb : p < 10^10 := (Nat.digits_length_le_iff (by decide) p).mp h
        have eq := (isTerm_below_ten_billion pb).mp term
        rw [eq] at odd
        exact (by decide : ¬ Odd (Nat.digits 10 11).length) odd
      have len : (Nat.digits 10 p).length = 11 := by
        obtain ⟨k, hk⟩ := odd
        omega
      exact List.mem_toFinset.mpr (allowed_key_of_rows term elevenPrimes elevenCoverage
        (mem_oddKeys (halfLength := 6) (by decide) (List.Palindrome.of_reverse_eq term.2.1) len))
    _ = 4 := by decide

#print axioms upper_bound_twelve_digits


end ElevenDigits

section OnDemandSearch

set_option Elab.async false

private def trialPrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997]

/-- Remove copies of a candidate small factor. Fuel only limits the search,
because the resulting factorization is checked again. -/
private def peel (q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if m % q = 0 then
      let (count, rest) := peel q fuel (m / q)
      (count + 1, rest)
    else (0, m)

/-- Stop trial division as soon as the known part exceeds the square root. -/
private def factorUntil (p : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | q :: qs, rem =>
    if let known := (p - 1) / rem; known > p / known then []
    else
      let (count, rest) := peel q 80 rem
      List.replicate count q ++ factorUntil p qs rest

private def smallFactors (p : ℕ) : List ℕ :=
  factorUntil p trialPrimes (p - 1)

/-- An on-demand search oracle whose successful answers are backed by primality proofs. -/
private def onDemandPrime (p : ℕ) : Bool :=
  if p < 38 || p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || modPower p 80 2 (p - 1) != 1 then false
  else
    let fs := smallFactors p
    if fs.prod ≤ p / fs.prod then false
    else fs.all (fun q => decide q.Prime) &&
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).any
        (fun a => primeCheck p a fs)

private theorem onDemandPrime_sound {p : ℕ} (ok : onDemandPrime p = true) : p.Prime := by
  simp only [onDemandPrime] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · simp only [Bool.and_eq_true, List.any_eq_true] at ok
      obtain ⟨factors, a, _, checked⟩ := ok
      exact primeCheck_sound
        (fun q hq => decide_eq_true_eq.mp (List.all_eq_true.mp factors q hq)) checked

/-- Try assignments in order and stop after the second certified prime.
The caller rechecks the returned numbers and their digit patterns. -/
private def seekPair (remaining : List ℕ) (used : List ℕ) (value : ℕ)
    (first : Option ℕ) : Option ℕ × Option (ℕ × ℕ) :=
  match remaining with
  | [] =>
    if onDemandPrime value then
      match first with
      | none => (some value, none)
      | some q => (first, some (q, value))
    else (first, none)
  | w :: tail =>
    let digits := if used.isEmpty then [1, 3, 7, 9] else List.range 10
    digits.foldl (fun (previous, answer) d =>
      if answer.isSome || used.contains d then (previous, answer)
      else seekPair tail (d :: used) (value + d * w) previous) (first, none)

private def checkAssignmentSearch (half : List ℕ) : Bool :=
  let full := oddMirror half
  let key := firstOccurrences full
  let classes := (List.range half.length).filter fun i => half.getD i 0 == i
  match (seekPair (classes.map (weight full)) [] 0 none).2 with
  | none => false
  | some (q, r) =>
    onDemandPrime q && onDemandPrime r && decide (primePairKey key (q, r))

private theorem checkAssignmentSearch_excludes {p : ℕ} {half : List ℕ}
    (key : firstOccurrences (Nat.digits 10 p) =
      firstOccurrences (oddMirror half)) (ok : checkAssignmentSearch half = true) :
    ¬ IsTerm p := by
  simp only [checkAssignmentSearch] at ok
  split at ok
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hq, hr⟩, distinct, qkey, rkey⟩ := ok
    exact not_isTerm_of_two_primes (onDemandPrime_sound hq) (onDemandPrime_sound hr)
      distinct ((samePattern_iff_firstOccurrences _ _).mpr (key.trans qkey))
      ((samePattern_iff_firstOccurrences _ _).mpr (key.trans rkey))

#print axioms checkAssignmentSearch_excludes

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem sevenClassExampleChecked :
    checkAssignmentSearch [0, 1, 2, 3, 4, 5, 6, 2, 4, 1, 5, 0] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightClassExampleChecked :
    checkAssignmentSearch [0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 1, 2] = true := by
  decide +kernel

/-- All realizations of this seven-class 23-digit pattern are excluded. -/
theorem excludes_seven_class_example {p : ℕ}
    (h : firstOccurrences (Nat.digits 10 p) =
      firstOccurrences (oddMirror [0, 1, 2, 3, 4, 5, 6, 2, 4, 1, 5, 0])) : ¬ IsTerm p :=
  checkAssignmentSearch_excludes h sevenClassExampleChecked

/-- All realizations of this eight-class 23-digit pattern are excluded. -/
theorem excludes_eight_class_example {p : ℕ}
    (h : firstOccurrences (Nat.digits 10 p) =
      firstOccurrences (oddMirror [0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 1, 2])) : ¬ IsTerm p :=
  checkAssignmentSearch_excludes h eightClassExampleChecked

#print axioms excludes_seven_class_example
#print axioms excludes_eight_class_example

end OnDemandSearch

end LTS.A376118
