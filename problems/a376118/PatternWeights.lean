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
    let t := modPower m fuel ((a * a) % m) (e / 2)
    if e % 2 = 0 then t else (a * t) % m

private theorem modPower_cast (m fuel a e : ℕ) (bound : e < 2 ^ fuel) :
    (modPower m fuel a e : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have : e = 0 := by simpa using bound
    simp [modPower, this, ZMod.natCast_mod]
  | succ fuel ih =>
    have half : e / 2 < 2 ^ fuel := by rw [pow_succ] at bound; omega
    have t := ih ((a * a) % m) (e / 2) half
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod m), ← pow_mul] at t
    simp only [modPower]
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
      have reduced : modPower p 80 a ((p - 1) / q) < p := by
        have mod_lt : ∀ fuel a e, modPower p fuel a e < p := by
          intro fuel
          induction fuel with
          | zero => intro a e; exact Nat.mod_lt _ (by omega)
          | succ fuel ih =>
            intro a e
            simp only [modPower]
            split
            · exact ih _ _
            · exact Nat.mod_lt _ (by omega)
        exact mod_lt _ _ _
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

private def nodeCheck (nodes : Array PrimeNode) (i : ℕ) : Bool :=
  let n := nodeAt nodes i
  n.value == 2 ||
    (n.parents.all (· < i) && primeCheck n.value n.base
      (n.parents.map fun j => (nodeAt nodes j).value))

private theorem nodes_prime (nodes : Array PrimeNode)
    (checks : (List.range nodes.size).all (nodeCheck nodes) = true)
    (i : ℕ) (valid : i < nodes.size) : (nodeAt nodes i).value.Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok := List.all_eq_true.mp checks i (List.mem_range.mpr valid)
    simp only [nodeCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    rcases ok with two | ⟨parents, check⟩
    · rw [two]
      exact Nat.prime_two
    · refine primeCheck_sound ?_ check
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hji := decide_eq_true_eq.mp (List.all_eq_true.mp parents j hj)
      exact ih j hji (hji.trans valid)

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

end LTS.A376118
