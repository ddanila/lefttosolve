import OMAReductions.R_oeis_a256224_R1

namespace A256224Audit

/-- Conditions on the tail after the two initial values 1 and 2. -/
structure Recurrence (a : ℕ → ℕ) : Prop where
  injective : Function.Injective a
  positive : ∀ i, 0 < a i
  adjacent : ∀ i, (a i).Coprime (a (i+1))
  shared : ∀ i, IsPrimePow ((a i).gcd (a (i+2)))
  least : ∀ i m, 2 < m → (∀ j < i+2, a j ≠ m) →
    IsPrimePow ((a i).gcd m) → (a (i+1)).Coprime m → a (i+2) ≤ m

def Recurs (a : ℕ → ℕ) (p : ℕ) : Prop := ∀ n, ∃ i ≥ n, p ∣ a i

variable {a : ℕ → ℕ}

/-- A smaller eligible value has already appeared when the next term is chosen. -/
theorem occurs_before_of_eligible_lt (h : Recurrence a) {i m : ℕ}
    (hm : 2 < m) (hlt : m < a (i + 2))
    (hshared : IsPrimePow ((a i).gcd m)) (hcoprime : (a (i + 1)).Coprime m) :
    ∃ j < i + 2, a j = m := by
  by_contra! hmissing
  exact (not_le_of_gt hlt) (h.least i m hm hmissing hshared hcoprime)

/-- Distinct smaller eligible values consume distinct earlier terms. -/
theorem smaller_eligible_card_le (h : Recurrence a) {i : ℕ} (C : Finset ℕ)
    (eligible : ∀ m ∈ C, 2 < m ∧ m < a (i+2) ∧
      IsPrimePow ((a i).gcd m) ∧ (a (i+1)).Coprime m) :
    C.card ≤ i+2 := by
  have seen : C ⊆ (Finset.range (i+2)).image a := by
    intro m hm
    obtain ⟨small, large, shared, coprime⟩ := eligible m hm
    obtain ⟨j, hj, eq⟩ := occurs_before_of_eligible_lt h small large shared coprime
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, eq⟩
  exact (Finset.card_le_card seen).trans ((Finset.card_image_le).trans (Finset.card_range _).le)

/-- A smaller divisor retaining the connecting prime must already occur. -/
theorem occurs_before_of_dvd_lt (h : Recurrence a) {i m : ℕ}
    (hm : 2 < m) (hlt : m < a (i + 2)) (hdvd : m ∣ a (i + 2))
    (hshared : IsPrimePow ((a i).gcd m)) :
    ∃ j < i + 2, a j = m :=
  occurs_before_of_eligible_lt h hm hlt hshared ((h.adjacent (i + 1)).coprime_dvd_right hdvd)

/-- A smaller value with support contained in the selected term's support
has already occurred if it contains the connecting prime. -/
theorem occurs_before_of_support_subset (h : Recurrence a) {i m p : ℕ}
    (hm : 2 < m) (hlt : m < a (i + 2))
    (subset : m.primeFactors ⊆ (a (i + 2)).primeFactors)
    (hp : p.Prime) (hold : p ∣ a i) (hmdiv : p ∣ m) :
    ∃ j < i + 2, a j = m := by
  have hm0 : m ≠ 0 := by omega
  have selected (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : q ∣ a (i + 2) :=
    (Nat.mem_primeFactors.mp (subset (Nat.mem_primeFactors.mpr ⟨hq, hd, hm0⟩))).2.1
  obtain ⟨r, hr, unique⟩ := isPrimePow_iff_unique_prime_dvd.mp (h.shared i)
  have heq : p = r := unique p ⟨hp, Nat.dvd_gcd hold (selected p hp hmdiv)⟩
  apply occurs_before_of_eligible_lt h hm hlt
  · apply isPrimePow_iff_unique_prime_dvd.mpr
    refine ⟨p, ⟨hp, Nat.dvd_gcd hold hmdiv⟩, ?_⟩
    intro q hq
    have hd₁ := hq.2.trans (Nat.gcd_dvd_left _ _)
    have hd₂ := hq.2.trans (Nat.gcd_dvd_right _ _)
    exact (unique q ⟨hq.1, Nat.dvd_gcd hd₁ (selected q hq.1 hd₂)⟩).trans heq.symm
  · by_contra hc
    obtain ⟨q, hq, hd₁, hd₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hq.not_dvd_one ((h.adjacent (i + 1)).gcd_eq_one ▸
      Nat.dvd_gcd hd₁ (selected q hq hd₂))

/-- Once an exact support occurs at a larger value, every smaller value
with the same support has already occurred. -/
theorem occurs_before_of_support_eq (h : Recurrence a) {i m : ℕ}
    (hm : 2 < m) (hlt : m < a (i + 2))
    (support : m.primeFactors = (a (i + 2)).primeFactors) :
    ∃ j < i + 2, a j = m := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (h.shared i).ne_one
  have hs : p ∈ (a (i + 2)).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hd.trans (Nat.gcd_dvd_right _ _), (h.positive _).ne'⟩
  exact occurs_before_of_support_subset h hm hlt (by rw [support]) hp
    (hd.trans (Nat.gcd_dvd_left _ _)) (Nat.mem_primeFactors.mp (support.symm ▸ hs)).2.1

private theorem eventually_large (h : Recurrence a) (m : ℕ) :
    ∃ B, ∀ i ≥ B, m < a i := by
  obtain ⟨B, hB⟩ := ((Set.finite_le_nat m).preimage h.injective.injOn).bddAbove
  refine ⟨B+1, fun i hi => ?_⟩
  by_contra! hle
  have it : i ≤ B := hB hle
  omega

/-- A missing value forces its exact support to disappear from the tail. -/
theorem eventually_no_support_eq_of_missing (h : Recurrence a) {m : ℕ}
    (hm : 2 < m) (missing : ∀ j, a j ≠ m) :
    ∃ B, ∀ j ≥ B, (a j).primeFactors ≠ m.primeFactors := by
  obtain ⟨B, large⟩ := eventually_large h m
  refine ⟨B + 2, fun j hj support => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  obtain ⟨k, _, hk⟩ := occurs_before_of_support_eq h hm (large (i + 2) (by omega)) support.symm
  exact missing k hk

/-- A support is fully represented exactly when arbitrarily late selected
terms contain it and connect to their predecessor through that support. -/
theorem all_values_of_support_iff_cofinal_connections (h : Recurrence a) {m : ℕ}
    (hm : 2 < m) :
    (∀ n, 2 < n → n.primeFactors = m.primeFactors → ∃ j, a j = n) ↔
      ∀ B, ∃ i ≥ B, m.primeFactors ⊆ (a (i + 2)).primeFactors ∧
        ∃ p, p ∈ m.primeFactors ∧ p ∣ a i := by
  constructor
  · intro all B
    let C := (Finset.range (B + 2)).sup a
    have big : C + 3 < m ^ (C + 3) := Nat.lt_pow_self (by omega)
    have support : (m ^ (C + 3)).primeFactors = m.primeFactors :=
      Nat.primeFactors_pow _ (by omega)
    obtain ⟨j, hj⟩ := all _ (by omega) support
    have late : B + 2 ≤ j := by
      by_contra! hlt
      have bound : a j ≤ C := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
      omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have hs : (a (i + 2)).primeFactors = m.primeFactors := hj ▸ support
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (h.shared i).ne_one
    refine ⟨i, by omega, by rw [hs], p, ?_, hd.trans (Nat.gcd_dvd_left _ _)⟩
    rw [← hs]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd.trans (Nat.gcd_dvd_right _ _), (h.positive _).ne'⟩
  · intro connections n hn heq
    obtain ⟨B, large⟩ := eventually_large h n
    obtain ⟨i, hi, subset, p, hmemp, hold⟩ := connections B
    have hp := Nat.mem_primeFactors.mp (heq.symm ▸ hmemp)
    obtain ⟨j, _, hj⟩ := occurs_before_of_support_subset h hn
      (large (i + 2) (by omega)) (heq.symm ▸ subset) hp.1 hold hp.2.1
    exact ⟨j, hj⟩

/-- A missing value is ineligible at every sufficiently late step. -/
theorem eventually_ineligible_of_missing (h : Recurrence a) {m : ℕ}
    (hm : 2 < m) (missing : ∀ j, a j ≠ m) :
    ∃ B, ∀ i ≥ B, IsPrimePow ((a i).gcd m) → ¬ (a (i + 1)).Coprime m := by
  obtain ⟨B, late⟩ := eventually_large h m
  refine ⟨B, fun i hi shared coprime => ?_⟩
  obtain ⟨j, _, hj⟩ := occurs_before_of_eligible_lt h hm
    (late (i + 2) (by omega)) shared coprime
  exact missing j hj

private theorem prime_not_dvd_of_adjacent (h : Recurrence a) {p i : ℕ}
    (hp : p.Prime) (hd : p ∣ a i) : ¬ p ∣ a (i+1) := by
  intro hd'
  have one := Nat.dvd_gcd hd hd'
  rw [(h.adjacent i).gcd_eq_one] at one
  exact hp.not_dvd_one one

/-- A larger pair term certifies occurrence of a three-prime value
whenever the third prime is absent from both predecessors. -/
theorem occurs_before_if_pair_without_third (h : Recurrence a) {m p q r i : ℕ}
    (hm : 2 < m) (support : m.primeFactors = {p, q, r})
    (large : m < a (i+2)) (chosen : (a (i+2)).primeFactors = {p, q})
    (old : ¬ r ∣ a i) (next : ¬ r ∣ a (i+1)) : ∃ j < i+2, a j = m := by
  have pair_dvd (s : ℕ) (hs : s = p ∨ s = q) : s ∣ a (i+2) :=
    (Nat.mem_primeFactors.mp (chosen.symm ▸ (by simpa using hs :
      s ∈ ({p, q} : Finset ℕ)))).2.1
  have pair_of_dvd {s n : ℕ} (hs : s.Prime) (sm : s ∣ m) (sn : s ∣ n)
      (free : ¬ r ∣ n) : s = p ∨ s = q := by
    have mem : s ∈ ({p, q, r} : Finset ℕ) :=
      support ▸ Nat.mem_primeFactors.mpr ⟨hs, sm, by omega⟩
    rcases (by simpa using mem : s = p ∨ s = q ∨ s = r) with hp | hq | heq
    · exact Or.inl hp
    · exact Or.inr hq
    · exact False.elim (free (heq ▸ sn))
  have eligible : IsPrimePow ((a i).gcd m) := by
    obtain ⟨s, ⟨hs, sdvd⟩, unique⟩ :=
      isPrimePow_iff_unique_prime_dvd.mp (h.shared i)
    have hsPair : s ∈ ({p, q} : Finset ℕ) :=
      chosen ▸ Nat.mem_primeFactors.mpr
        ⟨hs, sdvd.trans (Nat.gcd_dvd_right _ _), (h.positive _).ne'⟩
    have hsm : s ∣ m := by
      apply (Nat.mem_primeFactors.mp ?_).2.1
      rw [support]
      rcases (by simpa using hsPair : s = p ∨ s = q) with eq | eq <;> simp [eq]
    refine isPrimePow_iff_unique_prime_dvd.mpr ⟨s, ⟨hs, ?_⟩, ?_⟩
    · exact Nat.dvd_gcd (sdvd.trans (Nat.gcd_dvd_left _ _)) hsm
    · intro u hu
      have ui := hu.2.trans (Nat.gcd_dvd_left _ _)
      have um := hu.2.trans (Nat.gcd_dvd_right _ _)
      exact unique u ⟨hu.1, Nat.dvd_gcd ui (pair_dvd u (pair_of_dvd hu.1 um ui old))⟩
  have coprime : (a (i+1)).Coprime m := by
    by_contra hcop
    obtain ⟨s, hs, si, sm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact (prime_not_dvd_of_adjacent h hs si) (pair_dvd s (pair_of_dvd hs sm si next))
  exact occurs_before_of_eligible_lt h hm large eligible coprime

/-- A pair term larger than a missing three-prime value must have the
third prime in exactly one of its two predecessors. -/
theorem pair_window_of_missing_lt (h : Recurrence a) {m p q r i : ℕ}
    (hm : 2 < m) (support : m.primeFactors = {p, q, r})
    (hr : r.Prime) (missing : ∀ j, a j ≠ m) (large : m < a (i+2))
    (chosen : (a (i+2)).primeFactors = {p, q}) :
    (r ∣ a i ∧ ¬ r ∣ a (i+1)) ∨ (r ∣ a (i+1) ∧ ¬ r ∣ a i) := by
  by_cases old : r ∣ a i
  · exact Or.inl ⟨old, prime_not_dvd_of_adjacent h hr old⟩
  right
  refine ⟨?_, old⟩
  by_contra next
  obtain ⟨j, _, hj⟩ := occurs_before_if_pair_without_third h hm support large chosen old next
  exact missing j hj

/-- Every sufficiently late pair term has the same predecessor constraint. -/
theorem late_pair_window_of_missing (h : Recurrence a) {m p q r : ℕ}
    (hm : 2 < m) (support : m.primeFactors = {p, q, r})
    (hr : r.Prime) (missing : ∀ j, a j ≠ m) :
    ∃ B, ∀ i ≥ B, (a (i+2)).primeFactors = {p, q} →
      (r ∣ a i ∧ ¬ r ∣ a (i+1)) ∨ (r ∣ a (i+1) ∧ ¬ r ∣ a i) := by
  obtain ⟨B, large⟩ := eventually_large h m
  exact ⟨B, fun i hi chosen =>
    pair_window_of_missing_lt h hm support hr missing (large (i+2) (by omega)) chosen⟩

/-- A finite collection of missing companion primes must all divide the
product of the two predecessors once the pair term is large enough. -/
theorem large_pair_window_collects_missing (h : Recurrence a) {p q : ℕ} (R : Finset ℕ)
    (missing : ∀ r ∈ R, r.Prime ∧ ∃ m, 2 < m ∧
      m.primeFactors = {p, q, r} ∧ ∀ j, a j ≠ m) :
    ∃ M, ∀ i, M < a (i+2) → (a (i+2)).primeFactors = {p, q} →
      R ⊆ (a i * a (i+1)).primeFactors := by
  induction R using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ => Finset.empty_subset _⟩
  | @insert r R hr ih =>
    obtain ⟨hp, m, hm, support, absent⟩ := missing r (Finset.mem_insert_self _ _)
    obtain ⟨M, rest⟩ := ih (fun s hs => missing s (Finset.mem_insert_of_mem hs))
    refine ⟨max m M, fun i large chosen s mem => ?_⟩
    rcases Finset.mem_insert.mp mem with rfl | inRest
    · refine Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.mul_ne_zero
        (h.positive _).ne' (h.positive _).ne'⟩
      rcases pair_window_of_missing_lt h hm support hp absent
          ((le_max_left _ _).trans_lt large) chosen with old | next
      · exact old.1.trans (Nat.dvd_mul_right _ _)
      · exact next.1.trans (Nat.dvd_mul_left _ _)
    · exact rest i ((le_max_right _ _).trans_lt large) chosen inRest

theorem late_pair_window_collects_missing (h : Recurrence a) {p q : ℕ} (R : Finset ℕ)
    (missing : ∀ r ∈ R, r.Prime ∧ ∃ m, 2 < m ∧
      m.primeFactors = {p, q, r} ∧ ∀ j, a j ≠ m) :
    ∃ B, ∀ i ≥ B, (a (i+2)).primeFactors = {p, q} →
      R ⊆ (a i * a (i+1)).primeFactors := by
  obtain ⟨M, covers⟩ := large_pair_window_collects_missing h R missing
  obtain ⟨B, large⟩ := eventually_large h M
  exact ⟨B, fun i hi chosen => covers i (large (i+2) (by omega)) chosen⟩

/-- Cofinal pair terms with bounded predecessor support bound the number of
distinct missing companion primes. -/
theorem missing_companions_card_le (h : Recurrence a) {p q K : ℕ} (R : Finset ℕ)
    (missing : ∀ r ∈ R, r.Prime ∧ ∃ m, 2 < m ∧
      m.primeFactors = {p, q, r} ∧ ∀ j, a j ≠ m)
    (windows : ∀ B, ∃ i ≥ B, (a (i+2)).primeFactors = {p, q} ∧
      (a i * a (i+1)).primeFactors.card ≤ K) :
    R.card ≤ K := by
  obtain ⟨B, covers⟩ := late_pair_window_collects_missing h R missing
  obtain ⟨i, hi, pair, bound⟩ := windows B
  exact (Finset.card_le_card (covers i hi pair)).trans bound

/-- A pair exit certifies occurrence of a smaller three-prime value
if the companion prime is absent from both earlier terms. -/
theorem occurs_before_of_pair_exit (h : Recurrence a) {p q r m i : ℕ}
    (hp : p.Prime) (hm : 2 < m) (support : m.primeFactors = {p, q, r})
    (large : m < a (i+2)) (old : p ∣ a i)
    (qold : ¬ q ∣ a i) (qnext : ¬ q ∣ a (i+1))
    (rold : ¬ r ∣ a i) (rnext : ¬ r ∣ a (i+1)) :
    ∃ j < i+2, a j = m := by
  have classify {u n : ℕ} (hu : u.Prime) (um : u ∣ m) (un : u ∣ n)
      (qn : ¬ q ∣ n) (rn : ¬ r ∣ n) : u = p := by
    have mem : u ∈ ({p, q, r} : Finset ℕ) :=
      support ▸ Nat.mem_primeFactors.mpr ⟨hu, um, by omega⟩
    rcases (by simpa using mem : u = p ∨ u = q ∨ u = r) with ep | eq | er
    · exact ep
    · exact False.elim (qn (eq ▸ un))
    · exact False.elim (rn (er ▸ un))
  have pm : p ∣ m := by
    apply (Nat.mem_primeFactors.mp ?_).2.1
    rw [support]
    simp
  have shared : IsPrimePow ((a i).gcd m) := by
    refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd old pm⟩, ?_⟩
    intro u hu
    exact classify hu.1 (hu.2.trans (Nat.gcd_dvd_right _ _))
      (hu.2.trans (Nat.gcd_dvd_left _ _)) qold rold
  have coprime : (a (i+1)).Coprime m := by
    by_contra hc
    obtain ⟨u, up, ui, um⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact prime_not_dvd_of_adjacent h hp old ((classify up um ui qnext rnext) ▸ ui)
  exact occurs_before_of_eligible_lt h hm large shared coprime

/-- Leaving an alternating prime pair also forces every missing
companion prime into the same predecessor window. -/
theorem large_pair_exit_collects_missing (h : Recurrence a) {p q : ℕ}
    (hp : p.Prime) (R : Finset ℕ)
    (missing : ∀ r ∈ R, r.Prime ∧ ∃ m, 2 < m ∧
      m.primeFactors = {p, q, r} ∧ ∀ j, a j ≠ m) :
    ∃ M, ∀ i, M < a (i+2) → p ∣ a i → ¬ q ∣ a i → ¬ q ∣ a (i+1) →
      R ⊆ (a i * a (i+1)).primeFactors := by
  induction R using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ _ => Finset.empty_subset _⟩
  | @insert r R hr ih =>
    obtain ⟨prime, m, hm, support, absent⟩ := missing r (Finset.mem_insert_self _ _)
    obtain ⟨M, rest⟩ := ih (fun s hs => missing s (Finset.mem_insert_of_mem hs))
    refine ⟨max m M, fun i large old qold qnext s mem => ?_⟩
    rcases Finset.mem_insert.mp mem with same | inRest
    · subst s
      refine Nat.mem_primeFactors.mpr ⟨prime, ?_, Nat.mul_ne_zero
        (h.positive _).ne' (h.positive _).ne'⟩
      by_cases rold : r ∣ a i
      · exact rold.trans (Nat.dvd_mul_right _ _)
      by_cases rnext : r ∣ a (i+1)
      · exact rnext.trans (Nat.dvd_mul_left _ _)
      obtain ⟨j, _, hj⟩ := occurs_before_of_pair_exit h hp hm support
        ((le_max_left _ _).trans_lt large) old qold qnext rold rnext
      exact False.elim (absent j hj)
    · exact rest i ((le_max_right _ _).trans_lt large) old qold qnext inRest

private theorem gcd_power {x p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (hd : p ∣ x) :
    IsPrimePow (x.gcd (p^e)) := by
  apply (hp.isPrimePow.pow he).dvd (Nat.gcd_dvd_right _ _)
  intro one
  have common := Nat.dvd_gcd hd (dvd_pow_self p he)
  rw [one] at common
  exact hp.not_dvd_one common

/-- The first unused prime factor pairs with the connecting prime to give an
eligible upper bound. -/
theorem le_mul_fresh_prime (h : Recurrence a) {p q i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpold : p ∣ a i)
    (fresh : ∀ j < i + 2, ¬ q ∣ a j) : a (i + 2) ≤ p * q := by
  have above : 2 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have unused : ∀ j < i + 2, a j ≠ p * q := by
    intro j hj heq
    exact fresh j hj (heq ▸ dvd_mul_left q p)
  have oldq := hq.coprime_iff_not_dvd.mpr (fresh i (by omega))
  have midq := (hq.coprime_iff_not_dvd.mpr (fresh (i+1) (by omega))).symm
  have midp := (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_of_adjacent h hp hpold)).symm
  refine h.least i _ above unused ?_ (midp.mul_right midq)
  rw [oldq.gcd_mul_right_cancel_right]
  simpa using gcd_power hp (e := 1) (by decide) hpold

/-- A new prime arrives as part of a semiprime, and new primes arrive in order. -/
theorem fresh_prime_arrival (h : Recurrence a) {p q i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpold : p ∣ a i) (hpnext : p ∣ a (i + 2))
    (hqnext : q ∣ a (i + 2)) (fresh : ∀ j < i + 2, ¬ q ∣ a j) :
    a (i + 2) = p * q ∧
      ∀ r : ℕ, r.Prime → (∀ j < i + 2, ¬ r ∣ a j) → q ≤ r := by
  have hne : p ≠ q := by
    rintro rfl
    exact fresh i (by omega) hpold
  have hdvd := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpnext hqnext
  have heq := le_antisymm (le_mul_fresh_prime h hp hq hpold fresh)
    (Nat.le_of_dvd (h.positive _) hdvd)
  refine ⟨heq, fun r hr hrnew => ?_⟩
  have hle := le_mul_fresh_prime h hp hr hpold hrnew
  rw [heq] at hle
  exact Nat.le_of_mul_le_mul_left hle hp.pos

/-- A new prime attaches to the smallest prime divisor of the older term. -/
theorem fresh_prime_arrival_minFac (h : Recurrence a) {q i : ℕ}
    (hq : q.Prime) (hqnext : q ∣ a (i + 2))
    (fresh : ∀ j < i + 2, ¬ q ∣ a j) :
    a (i + 2) = (a i).minFac * q := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (h.shared i).ne_one
  have hold := hd.trans (Nat.gcd_dvd_left _ _)
  have hnext := hd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨value, _⟩ := fresh_prime_arrival h hp hq hold hnext hqnext fresh
  have nonunit : a i ≠ 1 := fun eq => hp.not_dvd_one (eq ▸ hold)
  have bound := le_mul_fresh_prime h (Nat.minFac_prime nonunit) hq
    (Nat.minFac_dvd (a i)) fresh
  have least := Nat.minFac_le_of_dvd hp.two_le hold
  exact le_antisymm bound (value ▸ Nat.mul_le_mul_right q least)

/-- The first appearance of a prime certifies smaller earlier multiples
whose only possible shared prime is the smallest factor of the older term. -/
theorem occurs_before_fresh_prime (h : Recurrence a) {q e k i : ℕ}
    (hq : q.Prime) (hqnext : q ∣ a (i + 2))
    (fresh : ∀ j < i + 2, ¬ q ∣ a j)
    (he : e ≠ 0) (coprime : (a i * a (i + 1)).Coprime k)
    (small : 2 < (a i).minFac ^ e * k)
    (lt : (a i).minFac ^ e * k < (a i).minFac * q) :
    ∃ j < i + 2, a j = (a i).minFac ^ e * k := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (h.shared i).ne_one
  have hold := hd.trans (Nat.gcd_dvd_left _ _)
  have nonunit : a i ≠ 1 := fun eq => hp.not_dvd_one (eq ▸ hold)
  have prime := Nat.minFac_prime nonunit
  have min_dvd := Nat.minFac_dvd (a i)
  have old := coprime.coprime_dvd_left (Nat.dvd_mul_right (a i) (a (i + 1)))
  have mid := coprime.coprime_dvd_left (Nat.dvd_mul_left (a (i + 1)) (a i))
  refine occurs_before_of_eligible_lt h small ?_ ?_ ?_
  · rw [fresh_prime_arrival_minFac h hq hqnext fresh]
    exact lt
  · rw [old.symm.gcd_mul_right_cancel_right]
    exact gcd_power prime he min_dvd
  · exact (((h.adjacent i).symm.coprime_dvd_right min_dvd).pow_right e).mul_right mid

/-- A prime already present cannot exceed a fresh prime unless it occurs
in one of the initial terms. -/
theorem old_prime_le_of_fresh (h : Recurrence a) {p q i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpa : p ∣ a i)
    (fresh : ∀ j ≤ i, ¬ q ∣ a j) : p ≤ max (max (a 0) (a 1)) q := by
  let seen : ∃ j, p ∣ a j := ⟨i, hpa⟩
  let j := Nat.find seen
  have hj : j ≤ i := Nat.find_min' seen hpa
  have hdiv : p ∣ a j := Nat.find_spec seen
  have hjnew : ∀ l < j, ¬ p ∣ a l := fun l hl => Nat.find_min seen hl
  obtain h0 | h1 | h2 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  · rw [h0] at hdiv
    exact (Nat.le_of_dvd (h.positive _) hdiv).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rw [h1] at hdiv
    exact (Nat.le_of_dvd (h.positive _) hdiv).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨k, hk⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    obtain ⟨r, hr, hrgcd⟩ := Nat.exists_prime_and_dvd (h.shared k).ne_one
    obtain ⟨_, hleast⟩ := fresh_prime_arrival h hr hp
      (hrgcd.trans (Nat.gcd_dvd_left _ _)) (hrgcd.trans (Nat.gcd_dvd_right _ _))
      (hk ▸ hdiv) (hk ▸ hjnew)
    exact (hleast q hq (fun l hl => fresh l (by omega))).trans (le_max_right _ _)

/-- A fresh prime bounds the next term by a product involving the initial
terms and that prime alone. -/
theorem le_fresh_prime_mul_max (h : Recurrence a) {q i : ℕ} (hq : q.Prime)
    (fresh : ∀ j < i + 2, ¬ q ∣ a j) :
    a (i + 2) ≤ max (max (a 0) (a 1)) q * q := by
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd (h.shared i).ne_one
  have hpi := hpgcd.trans (Nat.gcd_dvd_left _ _)
  exact (le_mul_fresh_prime h hp hq hpi fresh).trans
    (Nat.mul_le_mul_right q (old_prime_le_of_fresh h hp hq hpi
      (fun j hj => fresh j (by omega))))

/-- One recurring prime forces every prime to recur. -/
theorem all_primes_recur_of_one (h : Recurrence a) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (recur : Recurs a p) : Recurs a q := by
  unfold Recurs
  by_contra! missing
  obtain ⟨B, hB⟩ := missing
  let e := (∑ j ∈ Finset.range B, a j) + 2
  let m := p^e * q
  have ep : 0 < e := by dsimp [e]; omega
  have bound : e < m := (Nat.lt_pow_self hp.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ hq.pos)
  have qdvd : q ∣ m := dvd_mul_left q (p^e)
  have fresh : ∀ j, a j ≠ m := by
    intro j eq
    by_cases hj : j < B
    · have le : a j ≤ ∑ j ∈ Finset.range B, a j :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
      change a j ≤ e-2 at le
      omega
    · exact hB j (by omega) (eq ▸ qdvd)
  obtain ⟨N, hN⟩ := eventually_large h m
  obtain ⟨k, hk, pk⟩ := recur (max B N)
  have qk : (a k).Coprime q := (hq.coprime_iff_not_dvd.mpr (hB k (le_trans (le_max_left ..) hk))).symm
  have qk' : (a (k+1)).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (hB (k+1) (by omega))).symm
  have pk' : (a (k+1)).Coprime (p^e) :=
    ((hp.coprime_iff_not_dvd.mpr (prime_not_dvd_of_adjacent h hp pk)).pow_left e).symm
  have shared' : IsPrimePow ((a k).gcd m) := by
    dsimp [m]
    rw [qk.symm.gcd_mul_right_cancel_right (p^e)]
    exact gcd_power hp (by omega) pk
  have small := h.least k m (by omega) (fun j _ => fresh j) shared' (pk'.mul_right qk')
  exact (not_lt_of_ge small) (hN (k+2) (by omega))

/-- The factor 2 must recur, so the recurrence has arbitrarily late multiples of every prime. -/
theorem two_recurs (h : Recurrence a) : Recurs a 2 := by
  unfold Recurs
  by_contra! missing
  obtain ⟨B, hB⟩ := missing
  have none (p : ℕ) (hp : p.Prime) : ¬ Recurs a p := by
    intro recurrence
    obtain ⟨i, hi, hd⟩ := all_primes_recur_of_one h hp Nat.prime_two recurrence B
    exact hB i hi hd
  let M := (∑ j ∈ Finset.range B, a j) + 2
  have small_primes : ∃ T, ∀ i ≥ T, ∀ p ≤ M, p.Prime → ¬ p ∣ a i := by
    classical
    have find_bound (p : ℕ) : ∃ T, ∀ i ≥ T, p.Prime → ¬ p ∣ a i := by
      by_cases prime : p.Prime
      · have absent := none p prime
        unfold Recurs at absent
        push Not at absent
        obtain ⟨T, hT⟩ := absent
        exact ⟨T, fun i hi _ => hT i hi⟩
      · exact ⟨0, fun _ _ hp => (prime hp).elim⟩
    choose bound hb using find_bound
    let T := ∑ p ∈ Finset.range (M+1), bound p
    refine ⟨T, fun i hi p hp prime => ?_⟩
    have le : bound p ≤ T :=
      Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact hb p i (le.trans hi) prime
  obtain ⟨T, hT⟩ := small_primes
  obtain ⟨U, hU⟩ := eventually_large h 1
  let i := max (max B T) U
  have iB : B ≤ i := le_trans (le_max_left ..) (le_max_left ..)
  have iT : T ≤ i := le_trans (le_max_right ..) (le_max_left ..)
  have iU : U ≤ i := le_max_right .. 
  let q := (a i).minFac
  have hq : q.Prime := Nat.minFac_prime (by have := hU i iU; omega)
  have qdvd : q ∣ a i := Nat.minFac_dvd _
  have qM : M < q := by
    by_contra! small
    exact hT i iT q small hq qdvd
  have even_unused {r : ℕ} (large : M < r) : ∀ j, a j ≠ r*2 := by
    intro j eq
    by_cases hj : j < B
    · have le : a j ≤ ∑ j ∈ Finset.range B, a j :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
      change a j ≤ M-2 at le
      omega
    · exact hB j (by omega) (eq ▸ dvd_mul_left 2 r)
  have le1 : a (i+2) ≤ q*2 := by
    have cx := (Nat.prime_two.coprime_iff_not_dvd.mpr (hB i iB)).symm
    have cy := (Nat.prime_two.coprime_iff_not_dvd.mpr (hB (i+1) (by omega))).symm
    have cyq := (hq.coprime_iff_not_dvd.mpr (prime_not_dvd_of_adjacent h hq qdvd)).symm
    have shared : IsPrimePow ((a i).gcd (q*2)) := by
      rw [cx.symm.gcd_mul_right_cancel_right q, Nat.gcd_eq_right qdvd]
      exact hq.isPrimePow
    exact h.least i _ (by have := hq.two_le; omega) (fun j _ => even_unused qM j)
      shared (cyq.mul_right cy)
  obtain ⟨r, hr, dvd⟩ := Nat.exists_prime_and_dvd (h.shared i).ne_one
  have hrx := dvd.trans (Nat.gcd_dvd_left _ _)
  have hry := dvd.trans (Nat.gcd_dvd_right _ _)
  have qr : q ≤ r := Nat.minFac_le_of_dvd hr.two_le hrx
  have eq1 : a (i+2) = r := by
    obtain ⟨c, eq⟩ := hry
    have cp : 0 < c := by
      by_contra! hz
      have := h.positive (i+2)
      simp [show c = 0 by omega] at eq
      omega
    have cle : c ≤ 2 := by
      by_contra! hc
      have mult := Nat.mul_le_mul_left r (show 3 ≤ c by omega)
      nlinarith only [eq, le1, qr, hr.two_le, mult]
    have cne : c ≠ 2 := by
      intro two
      rw [two] at eq
      exact hB (i+2) (by omega) (eq ▸ dvd_mul_left 2 r)
    rw [eq, show c = 1 by omega, mul_one]
  have rM := qM.trans_le qr
  have le2 : a (i+4) ≤ r*2 := by
    have cy := (Nat.prime_two.coprime_iff_not_dvd.mpr (hB (i+3) (by omega))).symm
    have cyq := (hr.coprime_iff_not_dvd.mpr
      (prime_not_dvd_of_adjacent h hr (i := i+2) (by simp [eq1]))).symm
    simpa [eq1] using h.least (i+2) (r*2) (by have := hr.two_le; omega)
      (fun j _ => even_unused rM j) (by simpa [eq1] using hr.isPrimePow) (cyq.mul_right cy)
  have dvd2 : r ∣ a (i+4) := by
    have pp := h.shared (i+2)
    rw [eq1] at pp
    have factor := (Nat.dvd_prime hr).mp (Nat.gcd_dvd_left r (a (i+4)))
    exact (factor.resolve_left pp.ne_one).symm ▸ Nat.gcd_dvd_right r (a (i+4))
  obtain ⟨c, eq⟩ := dvd2
  have cp : 0 < c := by
    by_contra! hz
    have := h.positive (i+4)
    simp [show c = 0 by omega] at eq
    omega
  have cle : c ≤ 2 := by
    by_contra! hc
    have mult := Nat.mul_le_mul_left r (show 3 ≤ c by omega)
    nlinarith only [eq, le2, hr.two_le, mult]
  have cne : c ≠ 2 := by
    intro two
    rw [two] at eq
    exact hB (i+4) (by omega) (eq ▸ dvd_mul_left 2 r)
  have same : a (i+4) = a (i+2) := by rw [eq, eq1, show c = 1 by omega, mul_one]
  have := h.injective same
  omega

theorem prime_power_occurs (h : Recurrence a) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (large : 2 < p^e) : ∃ i, a i = p^e := by
  by_contra! missing
  obtain ⟨B, hB⟩ := eventually_large h (p^e)
  obtain ⟨i, hi, dvd⟩ := all_primes_recur_of_one h Nat.prime_two hp (two_recurs h) B
  have coprime : (a (i+1)).Coprime (p^e) :=
    ((hp.coprime_iff_not_dvd.mpr (prime_not_dvd_of_adjacent h hp dvd)).pow_left e).symm
  have small := h.least i _ large (fun j _ => missing j) (gcd_power hp he dvd) coprime
  exact (not_lt_of_ge small) (hB (i+2) (by omega))

private theorem late_prime_power (h : Recurrence a) {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ i ≥ B, ∃ e > 0, a i = p^e := by
  let e := (∑ j ∈ Finset.range B, a j) + 2
  have large : e < p^e := Nat.lt_pow_self hp.one_lt
  have ep : 0 < e := by dsimp [e]; omega
  have e2 : 2 ≤ e := by dsimp [e]; omega
  obtain ⟨i, hi⟩ := prime_power_occurs h hp ep.ne' (by omega)
  refine ⟨i, ?_, e, ep, hi⟩
  by_contra! iB
  have le : a i ≤ ∑ j ∈ Finset.range B, a j :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr iB)
  change a i ≤ e-2 at le
  omega

/-- Every fixed pair has arbitrarily late exits from alternating
divisibility to a term containing neither prime. -/
theorem pair_exits_cofinal (h : Recurrence a) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (distinct : p ≠ q) :
    ∀ B, ∃ i ≥ B,
      ((p ∣ a i ∧ ¬ q ∣ a i) ∨ (q ∣ a i ∧ ¬ p ∣ a i)) ∧
      ¬ p ∣ a (i+1) ∧ ¬ q ∣ a (i+1) := by
  intro B
  obtain ⟨j, jB, e, positive, aj⟩ := late_prime_power h hp B
  have hit : p ∣ a j := by rw [aj]; exact dvd_pow_self p positive.ne'
  have qfree : ¬ q ∣ a j := by
    rw [aj]
    intro divides
    exact distinct (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow divides)).resolve_left hq.ne_one).symm
  obtain ⟨s, greater, hs⟩ := Nat.exists_infinite_primes (max p q + 1)
  obtain ⟨u, uj, k, _, au⟩ := late_prime_power h hs j
  have free {v : ℕ} (hv : v.Prime) (small : v < s) : ¬ v ∣ a u := by
    rw [au]
    intro divides
    have eq := ((Nat.dvd_prime hs).mp (hv.dvd_of_dvd_pow divides)).resolve_left hv.ne_one
    omega
  have exit : ∃ n, j ≤ n ∧ ¬ p ∣ a n ∧ ¬ q ∣ a n :=
    ⟨u, uj, free hp (by omega), free hq (by omega)⟩
  let t := Nat.find exit
  have ht := Nat.find_spec exit
  change j ≤ t ∧ ¬ p ∣ a t ∧ ¬ q ∣ a t at ht
  have jt : j < t := by
    by_contra! le
    have eq : t = j := by omega
    exact ht.2.1 (eq.symm ▸ hit)
  have visited (n : ℕ) (jn : j ≤ n) (nt : n < t) : p ∣ a n ∨ q ∣ a n := by
    by_contra! none
    have le : t ≤ n := Nat.find_min' exit ⟨jn, none⟩
    omega
  let i := t-1
  have nxt : i+1 = t := by dsimp [i]; omega
  have ji : j ≤ i := by dsimp [i]; omega
  have it : i < t := by dsimp [i]; omega
  have one : ¬ (p ∣ a i ∧ q ∣ a i) := by
    rintro ⟨ip, iq⟩
    by_cases start : i = j
    · exact qfree (start ▸ iq)
    have predecessor : i-1+1 = i := by omega
    rcases visited (i-1) (by omega) (by omega) with pp | pq
    · exact prime_not_dvd_of_adjacent h hp pp (predecessor.symm ▸ ip)
    · exact prime_not_dvd_of_adjacent h hq pq (predecessor.symm ▸ iq)
  refine ⟨i, jB.trans ji, ?_, nxt.symm ▸ ht.2⟩
  rcases visited i ji it with ip | iq
  · exact Or.inl ⟨ip, fun iq => one ⟨ip, iq⟩⟩
  · exact Or.inr ⟨iq, fun ip => one ⟨ip, iq⟩⟩

/-- An absent prime can be paired with any prime in the older term to
certify that smaller values have already occurred. -/
theorem occurs_before_of_absent_prime_pair (h : Recurrence a) {p q e f i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (he : e ≠ 0) (small : 2 < p^e*q^f)
    (large : p^e*q^f < a (i+2)) (pdiv : p ∣ a i)
    (qfree : ¬ q ∣ a i) (qnext : ¬ q ∣ a (i+1)) :
    ∃ j < i+2, a j = p^e*q^f := by
  have compatible := ((hp.coprime_iff_not_dvd.mpr
    (prime_not_dvd_of_adjacent h hp pdiv)).pow_left e).symm.mul_right
      ((hq.coprime_iff_not_dvd.mpr qnext).pow_left f).symm
  have gcd : IsPrimePow ((a i).gcd (p^e*q^f)) := by
    rw [((hq.coprime_iff_not_dvd.mpr qfree).pow_left f).gcd_mul_right_cancel_right (p^e)]
    exact gcd_power hp he pdiv
  exact occurs_before_of_eligible_lt h small large gcd compatible

private theorem next_support_of_missing (h : Recurrence a) {p q e f i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (he : e ≠ 0) (large : 2 < p^e*q^f)
    (missing : ∀ j, a j ≠ p^e*q^f) (late : p^e*q^f < a (i+2))
    (pdiv : p ∣ a i) (qfree : ¬ q ∣ a i) : q ∣ a (i+1) := by
  by_contra qnext
  obtain ⟨j, _, hj⟩ := occurs_before_of_absent_prime_pair h hp hq he large late pdiv qfree qnext
  exact missing j hj

/-- All values with exactly two prime factors in their support occur in the greedy tail. -/
theorem two_prime_value_occurs (h : Recurrence a) {p q e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (different : p ≠ q) (he : e ≠ 0) (hf : f ≠ 0) :
    ∃ i, a i = p^e*q^f := by
  by_contra! missing
  have pp : 1 < p^e := one_lt_pow₀ hp.one_lt he
  have qp : 1 < q^f := one_lt_pow₀ hq.one_lt hf
  have mul_lower := Nat.mul_le_mul (show 2 ≤ p^e by omega) (show 2 ≤ q^f by omega)
  have large : 2 < p^e*q^f := by omega
  obtain ⟨B, hB⟩ := eventually_large h (p^e*q^f)
  obtain ⟨i, iB, k, hk, ai⟩ := late_prime_power h hp B
  have qfree : ¬ q ∣ a i := by
    rw [ai]
    intro dvd
    exact different (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow dvd)).resolve_left hq.ne_one).symm
  let single := fun j => (p ∣ a j ∧ ¬ q ∣ a j) ∨ (q ∣ a j ∧ ¬ p ∣ a j)
  have first : single i := Or.inl ⟨by rw [ai]; exact dvd_pow_self p hk.ne', qfree⟩
  have step {j} (hj : i ≤ j) (prior : single j) : single (j+1) := by
    have later := hB (j+2) (by omega)
    rcases prior with ⟨pdiv, qfree⟩ | ⟨qdiv, pfree⟩
    · exact Or.inr ⟨next_support_of_missing h hp hq he large missing later pdiv qfree,
        prime_not_dvd_of_adjacent h hp pdiv⟩
    · refine Or.inl ⟨?_, prime_not_dvd_of_adjacent h hq qdiv⟩
      rw [Nat.mul_comm] at missing later large
      exact next_support_of_missing h hq hp hf large missing later qdiv pfree
  have all : ∀ j ≥ i, single j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact first
    | succ j hj prior => exact step hj prior
  obtain ⟨r, hrange, hr⟩ := Nat.exists_infinite_primes (max p q + 1)
  obtain ⟨j, ji, l, _, aj⟩ := late_prime_power h hr i
  have not_dvd {x} (prime : x.Prime) (lt : x < r) : ¬ x ∣ a j := by
    rw [aj]
    intro dvd
    have eq := ((Nat.dvd_prime hr).mp (prime.dvd_of_dvd_pow dvd)).resolve_left prime.ne_one
    omega
  rcases all j ji with hit | hit
  · exact not_dvd hp (by omega) hit.1
  · exact not_dvd hq (by omega) hit.1

open OMA.S_oeis_a256224 (f)
open OMA.R_oeis_a256224_R1 (adm_nonempty inv a_inj)

private noncomputable def term (n : ℕ) : ℕ := (f n).headD 0

private def eligible (l : List ℕ) : Set ℕ :=
  {m | m ∉ l ∧ IsPrimePow (Nat.gcd (l.getD 1 0) m) ∧ Nat.gcd (l.getD 0 0) m = 1}

private theorem length_f (n : ℕ) : (f n).length = n+3 := (inv n).2.2.2.1

private theorem term_cons (n : ℕ) : f (n+1) = term (n+1) :: f n := by
  rw [term, f, List.headD_cons]

private theorem head_as_getD (n : ℕ) : (f n).getD 0 0 = term n := by
  cases n with
  | zero => rfl
  | succ n => rw [term_cons]; rfl

private theorem second_as_term (n : ℕ) : (f (n+1)).getD 1 0 = term n := by
  rw [term_cons]
  change (f n).getD 0 0 = _
  exact head_as_getD n

private theorem term_step (n : ℕ) : term (n+1) = sInf (eligible (f n)) := by
  rw [term, f, List.headD_cons]
  rfl

private theorem current_eligible (n : ℕ) : term (n+1) ∈ eligible (f n) := by
  obtain ⟨_, _, _, _, _, previous, coprime⟩ := inv n
  rw [term_step]
  exact Nat.sInf_mem (adm_nonempty (f n) previous coprime)

private theorem mem_terms {m n : ℕ} (mem : m ∈ f n) :
    m = 1 ∨ m = 2 ∨ ∃ j ≤ n, term j = m := by
  induction n with
  | zero =>
    simp [f] at mem
    rcases mem with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨0, by omega, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  | succ n ih =>
    rw [term_cons] at mem
    rcases List.mem_cons.mp mem with rfl | older
    · exact Or.inr (Or.inr ⟨n+1, by omega, rfl⟩)
    · rcases ih older with one | two | ⟨j, hj, eq⟩
      · exact Or.inl one
      · exact Or.inr (Or.inl two)
      · exact Or.inr (Or.inr ⟨j, by omega, eq⟩)

private theorem term_at_later {n k : ℕ} (h : n ≤ k) :
    ((f k).reverse)[n+2]? = some (term n) := by
  induction k, h using Nat.le_induction with
  | base =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [term_cons, List.reverse_cons, List.getElem?_append_right]
      · simp [List.length_reverse, length_f]
      · simp [List.length_reverse, length_f]
  | succ k le ih =>
    rw [term_cons, List.reverse_cons, List.getElem?_append_left]
    · exact ih
    · simp [List.length_reverse, length_f]; omega

private theorem value_of_term (n : ℕ) : OMA.S_oeis_a256224.a (n+3) = term n := by
  rw [OMA.S_oeis_a256224.a, List.getD_eq_getElem?_getD]
  simp [term_at_later (show n ≤ n+3 by omega)]

private theorem term_injective : Function.Injective term := by
  intro i j eq
  have indexed : OMA.S_oeis_a256224.a (i+3) = OMA.S_oeis_a256224.a (j+3) := by
    simpa only [value_of_term] using eq
  have := a_inj (by omega) (by omega) indexed
  omega

private theorem recurrence : Recurrence term := by
  refine ⟨term_injective, fun i => by
    have lower := (inv i).2.2.2.2.1
    rw [head_as_getD] at lower
    omega, ?_, ?_, ?_⟩
  · intro i
    have hi := (current_eligible i).2.2
    simpa only [head_as_getD] using hi
  · intro i
    have hi := (current_eligible (i+1)).2.1
    simpa only [second_as_term] using hi
  · intro i m large fresh share coprime
    rw [term_step]
    apply Nat.sInf_le (s := eligible (f (i+1)))
    change m ∉ f (i+1) ∧ IsPrimePow (((f (i+1)).getD 1 0).gcd m) ∧
      ((f (i+1)).getD 0 0).gcd m = 1
    rw [second_as_term, head_as_getD]
    refine ⟨?_, share, coprime⟩
    intro mem
    rcases mem_terms mem with one | two | ⟨j, hj, eq⟩
    · omega
    · omega
    · exact fresh j (by omega) eq

private theorem term_one_le_four : term 1 ≤ 4 := by
  have mem : 4 ∈ eligible (f 0) := by
    change 4 ∉ [3, 2, 1] ∧ IsPrimePow 2 ∧ (1 : ℕ) = 1
    exact ⟨by decide, Nat.prime_two.isPrimePow, rfl⟩
  rw [term_step 0]
  exact Nat.sInf_le mem

/-- The selected sequence term is at most the square of any still absent
prime greater than the initial terms. -/
theorem sequence_le_fresh_prime_sq {q i : ℕ} (hq : q.Prime) (hq4 : 4 ≤ q)
    (fresh : ∀ j < i + 2, ¬ q ∣ OMA.S_oeis_a256224.a (j + 3)) :
    OMA.S_oeis_a256224.a (i + 5) ≤ q ^ 2 := by
  have t0 : term 0 = 3 := rfl
  have h := le_fresh_prime_mul_max recurrence (i := i) hq
    (fun j hj => by simpa only [value_of_term] using fresh j hj)
  have bound : max (max (term 0) (term 1)) q = q := by
    rw [max_eq_right (max_le (by omega) (term_one_le_four.trans hq4))]
  rw [bound] at h
  convert h using 1
  · exact value_of_term (i + 2)
  · exact pow_two _

/-- The first multiple of a prime q ≥ 5 occurs by index q² + 4. -/
theorem sequence_prime_factor_by_square {q : ℕ} (hq : q.Prime) (hq4 : 4 ≤ q) :
    ∃ n ≥ 3, n ≤ q ^ 2 + 4 ∧ q ∣ OMA.S_oeis_a256224.a n := by
  by_contra! missing
  have maps : Set.MapsTo (fun i => term (i + 2))
      (Finset.range (q ^ 2 + 1) : Set ℕ) (Finset.Icc 1 (q ^ 2) : Set ℕ) := by
    intro i hi
    have him := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    apply Finset.mem_coe.mpr
    rw [Finset.mem_Icc]
    refine ⟨recurrence.positive _, ?_⟩
    change term (i + 2) ≤ q ^ 2
    rw [← value_of_term]
    exact sequence_le_fresh_prime_sq hq hq4 (fun j hj => missing (j+3) (by omega) (by omega))
  have inj : (Finset.range (q ^ 2 + 1) : Set ℕ).InjOn (fun i => term (i + 2)) := by
    intro i _ j _ eq
    have same := recurrence.injective eq
    omega
  have cards := Finset.card_le_card_of_injOn _ maps inj
  simp at cards

private theorem term_prime_le_nth (n p : ℕ) (hp : p.Prime) (hd : p ∣ term n) :
    p ≤ Nat.nth Nat.Prime (max n 1) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain h0 | h1 | h2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    · subst n
      simpa only [Nat.zero_max, Nat.nth_prime_one_eq_three] using Nat.le_of_dvd (by decide : 0 < 3) hd
    · subst n
      have hle := (Nat.le_of_dvd (recurrence.positive _) hd).trans term_one_le_four
      have hne : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      simp only [max_self, Nat.nth_prime_one_eq_three]
      omega
    · by_cases seen : ∃ j < n, p ∣ term j
      · obtain ⟨j, hj, hjp⟩ := seen
        exact (ih j hj p hp hjp).trans (mono.monotone (max_le_max_right _ hj.le))
      · push Not at seen
        obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n-2, by omega⟩
        obtain ⟨r, hr, hg⟩ := Nat.exists_prime_and_dvd (recurrence.shared i).ne_one
        obtain ⟨_, least⟩ := fresh_prime_arrival recurrence hr hp
          (hg.trans (Nat.gcd_dvd_left _ _)) (hg.trans (Nat.gcd_dvd_right _ _)) hd seen
        rw [max_eq_left (show 1 ≤ i+2 by omega)]
        apply least _ (Nat.prime_nth_prime _)
        intro j hj hjd
        have hle := ih j hj _ (Nat.prime_nth_prime _) hjd
        exact (not_le_of_gt (mono (by omega : max j 1 < i + 2))) hle

/-- Each selected term is at most the square of the correspondingly indexed
prime, counting primes from index zero. -/
theorem sequence_le_nth_prime_sq (i : ℕ) :
    OMA.S_oeis_a256224.a (i + 5) ≤ Nat.nth Nat.Prime (i + 2) ^ 2 := by
  let q := Nat.nth Nat.Prime (i + 2)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have fresh (j : ℕ) (hj : j < i + 2) : ¬ q ∣ OMA.S_oeis_a256224.a (j + 3) := by
    rw [value_of_term]
    intro hd
    exact (not_le_of_gt (mono (by omega : max j 1 < i+2)))
      (term_prime_le_nth j q (Nat.prime_nth_prime _) hd)
  exact sequence_le_fresh_prime_sq (Nat.prime_nth_prime _)
    ((by omega : 4 ≤ (i+2)+2).trans (Nat.add_two_le_nth_prime _)) fresh

/-- Missing companions of a fixed pair give a product lower bound on
the predecessor window of a sufficiently large pair term. -/
theorem sequence_missing_companion_product_le {p q : ℕ} (R : Finset ℕ)
    (missing : ∀ r ∈ R, r.Prime ∧ ∃ m, 2 < m ∧
      m.primeFactors = {p, q, r} ∧ ∀ j ≥ 1, OMA.S_oeis_a256224.a j ≠ m) :
    ∃ M, ∀ i ≥ 2, M < OMA.S_oeis_a256224.a (i+5) →
      (OMA.S_oeis_a256224.a (i+5)).primeFactors = {p, q} →
      (∏ r ∈ R, r) ≤ (Nat.nth Nat.Prime i)^2 * (Nat.nth Nat.Prime (i+1))^2 := by
  have tail_missing : ∀ r ∈ R, r.Prime ∧ ∃ m, 2 < m ∧
      m.primeFactors = {p, q, r} ∧ ∀ j, term j ≠ m := by
    intro r hr
    obtain ⟨prime, m, hm, support, absent⟩ := missing r hr
    exact ⟨prime, m, hm, support, fun j => value_of_term j ▸ absent (j+3) (by omega)⟩
  obtain ⟨M, covers⟩ := large_pair_window_collects_missing recurrence R tail_missing
  refine ⟨M, fun i hi large chosen => ?_⟩
  rw [show i+5 = (i+2)+3 by omega, value_of_term] at large chosen
  let window := term i * term (i+1)
  have divides : (∏ r ∈ R, r) ∣ window :=
    (Finset.prod_dvd_prod_of_subset R window.primeFactors id (covers i large chosen)).trans
      window.prod_primeFactors_dvd
  have bound (j : ℕ) (hj : 2 ≤ j) : term j ≤ (Nat.nth Nat.Prime j)^2 := by
    have known := sequence_le_nth_prime_sq (j-2)
    rwa [show j-2+5 = j+3 by omega, show j-2+2 = j by omega, value_of_term] at known
  exact (Nat.le_of_dvd (Nat.mul_pos (recurrence.positive _) (recurrence.positive _)) divides).trans
    (Nat.mul_le_mul (bound i hi) (bound (i+1) (by omega)))

/-- The actual A256224 sequence contains every prime power. -/
theorem sequence_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ n ≥ 1, OMA.S_oeis_a256224.a n = p^e := by
  by_cases large : 2 < p^e
  · obtain ⟨n, hn⟩ := prime_power_occurs recurrence hp (by rintro rfl; simp at large) large
    exact ⟨n+3, by omega, (value_of_term n).trans hn⟩
  · have positive := pow_pos hp.pos e
    have values : p^e = 1 ∨ p^e = 2 := by omega
    rcases values with one | two
    · exact ⟨1, by decide, by rw [one]; rfl⟩
    · exact ⟨2, by decide, by rw [two]; rfl⟩

/-- The actual A256224 sequence contains each value supported on two primes. -/
theorem sequence_two_prime_value {p q e g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (different : p ≠ q) (he : e ≠ 0) (hg : g ≠ 0) :
    ∃ n ≥ 1, OMA.S_oeis_a256224.a n = p^e*q^g := by
  obtain ⟨n, hn⟩ := two_prime_value_occurs recurrence hp hq different he hg
  exact ⟨n+3, by omega, (value_of_term n).trans hn⟩

/-- A cardinality formulation of the verified portion of the surjectivity claim. -/
theorem sequence_of_at_most_two_primes {m : ℕ} (hm : 0 < m) (small : m.primeFactors.card ≤ 2) :
    ∃ n ≥ 1, OMA.S_oeis_a256224.a n = m := by
  have reconstruct : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm)
  rcases Nat.lt_trichotomy m.primeFactors.card 1 with empty | one | two
  · have eq := Finset.card_eq_zero.mp (show m.primeFactors.card = 0 by omega)
    rw [eq, Finset.prod_empty] at reconstruct
    exact ⟨1, by decide, reconstruct⟩
  · obtain ⟨p, eq⟩ := Finset.card_eq_one.mp one
    have p_mem : p ∈ m.primeFactors := by simp [eq]
    rw [eq, Finset.prod_singleton] at reconstruct
    obtain ⟨i, hi, value⟩ := sequence_prime_power (Nat.prime_of_mem_primeFactors p_mem) (m.factorization p)
    exact ⟨i, hi, value.trans reconstruct⟩
  · obtain ⟨p, q, distinct, eq⟩ :=
      Finset.card_eq_two.mp (show m.primeFactors.card = 2 by omega)
    have p_mem : p ∈ m.primeFactors := by simp [eq]
    have q_mem : q ∈ m.primeFactors := by simp [eq]
    rw [eq, Finset.prod_pair distinct] at reconstruct
    obtain ⟨i, hi, value⟩ := sequence_two_prime_value (Nat.prime_of_mem_primeFactors p_mem)
      (Nat.prime_of_mem_primeFactors q_mem) distinct
      (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using p_mem)
      (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using q_mem)
    exact ⟨i, hi, value.trans reconstruct⟩

/-- The existing tail obligation reduces to values with at least three prime divisors. -/
theorem tail_iff_at_least_three_primes : OMA.R_oeis_a256224_R1.H2 ↔
    ∀ m : ℕ, 100 < m → 3 ≤ m.primeFactors.card → ∃ n ≥ 1, OMA.S_oeis_a256224.a n = m := by
  constructor
  · intro tail m large _
    exact tail m large
  · intro tail m large
    by_cases small : m.primeFactors.card ≤ 2
    · exact sequence_of_at_most_two_primes (by omega) small
    · exact tail m large (by omega)

#print axioms fresh_prime_arrival
#print axioms fresh_prime_arrival_minFac
#print axioms occurs_before_fresh_prime
#print axioms sequence_prime_factor_by_square
#print axioms sequence_le_nth_prime_sq
#print axioms sequence_prime_power
#print axioms sequence_of_at_most_two_primes
#print axioms sequence_two_prime_value
#print axioms tail_iff_at_least_three_primes

end A256224Audit

#print axioms A256224Audit.eventually_no_support_eq_of_missing
#print axioms A256224Audit.all_values_of_support_iff_cofinal_connections
#print axioms A256224Audit.late_pair_window_of_missing
#print axioms A256224Audit.occurs_before_if_pair_without_third
#print axioms A256224Audit.large_pair_window_collects_missing
#print axioms A256224Audit.late_pair_window_collects_missing
#print axioms A256224Audit.missing_companions_card_le
#print axioms A256224Audit.sequence_missing_companion_product_le
#print axioms A256224Audit.large_pair_exit_collects_missing
#print axioms A256224Audit.pair_exits_cofinal

#print axioms A256224Audit.occurs_before_of_pair_exit
#print axioms A256224Audit.smaller_eligible_card_le
#print axioms A256224Audit.occurs_before_of_absent_prime_pair
