import OMAStatements.S_oeis_a386311
import OMAStatements.S_oeis_a352743

/-!
The smallest-prime variant of A386311 and the integrality conjecture A352743.
The nth-prime and product indexing follow @para1lel's reduction (PR #255543).
We compare *finite prefixes*, including the first bad index. Neither imported
conjecture is assumed. The reciprocal maximization also appears in the OEIS
comment but is omitted from the formal statement.
-/

namespace FirstFailure
open OMA.S_oeis_a386311

noncomputable def P (m : ℕ) := Nat.nth Nat.Prime m

lemma prime (m : ℕ) : (P m).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m

lemma increasing (m : ℕ) : P m < P (m+1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)

lemma minimal (m : ℕ) {q : ℕ} (hq : q.Prime) (h : P m < q) : P (m+1) ≤ q := by
  by_contra! e
  exact h.not_ge (Nat.le_nth_of_lt_nth_succ e hq)

/-- The only possible cancellation against the gap is a factor of two. -/
theorem admissible {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    q-p ∣ b*(q+p) ↔ q-p ∣ 2*b := by
  have hc : (q-p).Coprime p := (Nat.coprime_sub_self_left h.le).mpr
    ((Nat.coprime_primes hq hp).mpr h.ne')
  have e : b*(q+p) = b*(q-p) + 2*b*p := by
    conv => lhs; rw [show q+p = (q-p)+2*p by omega]
    ring
  rw [e, Nat.dvd_add_right (dvd_mul_left (q-p) b)]
  exact ⟨hc.dvd_of_dvd_mul_right, fun hd => dvd_mul_of_dvd_left hd _⟩

def Matches (m : ℕ) : Prop :=
  (f m).1 = P m ∧ ((f m).2 : ℚ) = A352743 m

def Integral (m : ℕ) : Prop :=
  ∃ z : ℤ, OMA.S_oeis_a352743.a m = (z : ℚ)

lemma initial : Matches 0 := by
  simp [Matches, f, P, A352743, Nat.nth_prime_zero_eq_two]

lemma product_step (m : ℕ) : A352743 (m+1) =
    A352743 m * (((P (m+1) + P m : ℕ) : ℚ) / ((P (m+1) - P m : ℕ) : ℚ)) := by
  rw [Nat.cast_add, Nat.cast_sub (increasing m).le]
  exact Finset.prod_Icc_succ_top (Nat.succ_pos m) _

lemma quotient {x y : ℕ} (hy : 0 < y) :
    (∃ z : ℤ, (x : ℚ) / y = z) ↔ y ∣ x := by
  have hy' : (y : ℚ) ≠ 0 := by positivity
  simp only [div_eq_iff hy']
  constructor
  · rintro ⟨z, h⟩
    have e : (x : ℤ) = z*y := by exact_mod_cast h
    exact Int.natCast_dvd_natCast.mp ⟨z, by rw [e, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem product_test {m : ℕ} (hm : Matches m) :
    Integral (m+1) ↔ P (m+1) - P m ∣ 2*(f m).2 := by
  change (∃ z : ℤ, A352743 (m+1) = z) ↔ _
  rw [product_step, ← hm.2, ← mul_div_assoc, ← Nat.cast_mul,
    quotient (Nat.sub_pos_of_lt (increasing m))]
  exact admissible (prime m) (prime _) (increasing m)

lemma choose {m b : ℕ} :
    (step (P m, b)).1 = P (m+1) ↔ P (m+1) - P m ∣ 2*b := by
  let S := {q : ℕ | q.Prime ∧ P m < q ∧ (q-P m) ∣ b*(q+P m)}
  change sInf S = _ ↔ _
  rw [← admissible (prime m) (prime _) (increasing m)]
  constructor
  · intro h
    have hex : S.Nonempty := by
      by_contra e
      rw [Set.not_nonempty_iff_eq_empty.mp e, Nat.sInf_empty] at h
      exact (prime _).ne_zero h.symm
    have hs := Nat.sInf_mem hex
    rw [h] at hs
    exact hs.2.2
  · intro hd
    have h : P (m+1) ∈ S := ⟨prime _, increasing m, hd⟩
    have hs := Nat.sInf_mem (show S.Nonempty from ⟨_, h⟩)
    exact le_antisymm (Nat.sInf_le h) (minimal m hs.1 hs.2.1)

theorem first_step {m : ℕ} (hm : Matches m) :
    (f (m+1)).1 = P (m+1) ↔ Integral (m+1) := by
  rw [product_test hm, f, ← Prod.eta (f m), hm.1]
  exact choose

theorem advance {m : ℕ} (hm : Matches m) (h : Integral (m+1)) : Matches (m+1) := by
  have ha := (first_step hm).mpr h
  refine ⟨ha, ?_⟩
  have hdiv := (admissible (prime m) (prime _) (increasing m)).mpr ((product_test hm).mp h)
  have he : (f (m+1)).2 = (f m).2 * ((f (m+1)).1 + (f m).1) /
      ((f (m+1)).1 - (f m).1) := rfl
  rw [he, ha, hm.1, product_step, ← hm.2, ← mul_div_assoc, ← Nat.cast_mul,
      Nat.cast_div hdiv (by exact_mod_cast (Nat.sub_pos_of_lt (increasing m)).ne')]

/-- At every cutoff, all three prefix tests have the same outcome. -/
theorem prefixes (n : ℕ) :
    ((∀ m ≤ n, (f m).1 = P m) ↔ ∀ m ≤ n, Matches m) ∧
    ((∀ m ≤ n, Matches m) ↔ ∀ m ≤ n, Integral m) := by
  have hi {m : ℕ} (h : Matches m) : Integral m :=
    ⟨(f m).2, by rw [Int.cast_natCast]; exact h.2.symm⟩
  induction n with
  | zero => simp [initial, initial.1, hi initial]
  | succ n ih =>
    have split (U : ℕ → Prop) : (∀ m ≤ n+1, U m) ↔ (∀ m ≤ n, U m) ∧ U (n+1) := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩
      · rintro ⟨ha,hb⟩ i hi
        rcases hi.eq_or_lt with rfl|e
        · exact hb
        exact ha i (by omega)
    simp only [split]
    exact ⟨⟨fun ⟨ha,hb⟩ => by
              have hc := ih.1.mp ha
              exact ⟨hc, advance (hc n le_rfl) ((first_step (hc n le_rfl)).mp hb)⟩,
            fun ⟨ha,hb⟩ => ⟨ih.1.mpr ha, hb.1⟩⟩,
           ⟨fun ⟨ha,hb⟩ => ⟨ih.2.mp ha, hi hb⟩,
            fun ⟨ha,hb⟩ => by
              have hc := ih.2.mpr ha
              exact ⟨hc, advance (hc n le_rfl) hb⟩⟩⟩

/-- A test using only the preceding rational numerator. It needs no computation
of the greedy sequence and no assumption on denominators later in the orbit. -/
theorem criterion : (type_of% @OMA.S_oeis_a386311.main) ↔
    ∀ m, P (m+1)-P m ∣ 2*(A352743 m).num.natAbs := by
  change (∀ n, Matches n) ↔ _
  constructor
  · intro h m
    have hm := h m
    have hn := (product_test hm).mp ((first_step hm).mp (h (m+1)).1)
    simpa [← hm.2] using hn
  · intro h m
    induction m with
    | zero => exact initial
    | succ m ih =>
      apply advance ih
      apply (product_test ih).mpr
      simpa [← ih.2] using h m

theorem equivalent : (type_of% @OMA.S_oeis_a386311.main) ↔
    (type_of% @OMA.S_oeis_a352743.main) := by
  change (∀ n, Matches n) ↔ ∀ n, Integral n
  exact ⟨fun h n => (prefixes n).2.mp (fun m _ => h m) n le_rfl,
    fun h n => (prefixes n).2.mpr (fun m _ => h m) n le_rfl⟩

/-- Integers k > b for which p * (k+b)/(k-b) is prime, with exact division. -/
def reciprocal (p b : ℕ) : Set ℕ :=
  {k | b < k ∧ ∃ q : ℕ, q.Prime ∧ q*(k-b) = p*(k+b)}

lemma rearrange {p b q k : ℕ} (h : p < q) (hk : b < k) :
    q*(k-b) = p*(k+b) ↔ (q-p)*k = b*(q+p) := by
  rw [Nat.mul_sub, Nat.sub_mul, mul_add, mul_add b, mul_comm b q, mul_comm b p]
  have := Nat.mul_le_mul_left q hk.le
  have := Nat.mul_le_mul_right k h.le
  omega

lemma larger_prime {p b j r : ℕ} (hp : 0 < p) (hb : 0 < b) (hj : b < j)
    (er : r*(j-b) = p*(j+b)) : p < r := by
  by_contra! h
  have hh := Nat.mul_le_mul_right (j-b) h
  rw [er] at hh
  exact (Nat.mul_lt_mul_of_pos_left (show j-b < j+b by omega) hp).not_ge hh

/-- All reciprocal candidates can be found by factoring just 2b.
The complementary factors give the prime increment d and the slope t. -/
theorem candidates {p b j : ℕ} (hp : p.Prime) (hb : 0 < b) :
    j ∈ reciprocal p b ↔
      ∃ d t : ℕ, d*t = 2*b ∧ (p+d).Prime ∧ j = b+p*t := by
  constructor
  · rintro ⟨hj, q, hq, er⟩
    have hl := larger_prime hp.pos hb hj er
    have e := (rearrange hl hj).mp er
    obtain ⟨t, ht⟩ := (admissible hp hq hl).mp (show q-p ∣ b*(q+p) from ⟨j, e.symm⟩)
    refine ⟨q-p, t, ht.symm, by rwa [Nat.add_sub_of_le hl.le], ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hl)
    rw [e, mul_add (q-p), mul_left_comm (q-p) p, ← ht, Nat.sub_mul]
    have := Nat.mul_le_mul_right b hl.le
    rw [show p*(2*b) = 2*(p*b) by ring, mul_add b, mul_comm b q, mul_comm b p]
    omega
  · rintro ⟨d, t, e, hq, rfl⟩
    have hd : 0 < d := by by_contra! h; simp [show d = 0 by omega] at e; omega
    have ht : 0 < t := by by_contra! h; simp [show t = 0 by omega] at e; omega
    have hj : b < b+p*t := Nat.lt_add_of_pos_right (Nat.mul_pos hp.pos ht)
    refine ⟨hj, p+d, hq, (rearrange (by omega : p < p+d) hj).mpr ?_⟩
    rw [Nat.add_sub_cancel_left, mul_add d, mul_left_comm d p, e]
    ring

/-- Whenever the reciprocal set is nonempty, even if a prime gets skipped,
the greedy rule gives its largest element. -/
theorem largest {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (hex : (reciprocal p b).Nonempty) :
    IsGreatest (reciprocal p b) (step (p,b)).2 := by
  let S := {r : ℕ | r.Prime ∧ p < r ∧ r-p ∣ b*(r+p)}
  obtain ⟨j, hj, r, hr, er⟩ := hex
  have hlr := larger_prime hp hb hj er
  have hs : S.Nonempty := ⟨r, hr, hlr, j, ((rearrange hlr hj).mp er).symm⟩
  let q := (step (p,b)).1
  have hq : q ∈ S := Nat.sInf_mem hs
  have hl : p < q := hq.2.1
  let k := (step (p,b)).2
  have he : (q-p)*k = b*(q+p) := by
    have hh : k = b*((step (p,b)).1+p) / ((step (p,b)).1-p) := rfl
    rw [hh]
    exact Nat.mul_div_cancel' hq.2.2
  have hbk : b < k := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (q-p) h
    rw [he, mul_comm (q-p)] at hh
    exact (Nat.mul_lt_mul_of_pos_left (show q-p < q+p by omega) hb).not_ge hh
  refine ⟨⟨hbk, q, hq.1, (rearrange hl hbk).mpr he⟩, ?_⟩
  rintro j ⟨hj, r, hr, er⟩
  change r*(j-b) = p*(j+b) at er
  have hpr := larger_prime hp hb hj er
  have hrS : r ∈ S := ⟨hr, hpr, j, ((rearrange hpr hj).mp er).symm⟩
  have hqr : q ≤ r := Nat.sInf_le hrS
  have hh := Nat.mul_le_mul_right (j-b) hqr
  rw [er, Nat.mul_sub, mul_add] at hh
  change j ≤ k
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hl)
  rw [he, Nat.sub_mul, mul_add b, mul_comm b q, mul_comm b p]
  omega

end FirstFailure
#print axioms FirstFailure.candidates
#print axioms FirstFailure.equivalent
#print axioms FirstFailure.prefixes
#print axioms FirstFailure.largest
#print axioms FirstFailure.criterion
