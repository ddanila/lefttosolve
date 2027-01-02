import OMAReductions.R_oeis_a394657_R1_H2_R1_H2_R1

-- Step oeis-a394657.R1.H2.R1.H2.R1.H1
-- Credit: @ddanila
-- Source: https://oeis.org/A394657 and https://oeis.org/A393798
-- The earlier Lean proofs to n = 10300 use the chain walk credited to @mkahugu.
-- See https://github.com/lefttosolve2/open-math-agents/pull/356597
-- The root desk records larger numerical checks by @dtcrb and @paul-schappert.
-- Here we verify the greedy construction by induction on the marked numbers.
-- For each possible gap one shift handles all the surviving predecessors.
-- Unordered representations may use the same summand twice.

namespace SmoothJumps

open OMA.S_oeis_a394657

/-- Subtract one set of bit positions from another. -/
def clear (a b : ℕ) : ℕ := a ^^^ (a &&& b)

theorem clear_bit {a b i : ℕ} :
    (clear a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i ≠ true := by
  rw [clear, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem subset_bit {a b i : ℕ} (h : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have e := congrArg (fun x : ℕ => x.testBit i) h
  simpa [Nat.testBit_and, ha] using e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5ee6bb64f47a8995f7b5fcab2ad23822caa101ab/proofs/oeis-a247225.R1.H2.R2.H3.R1.H1.lean#L76-L103 (via LTS Wiki)
-- Adapt @huurou's geometric series lemma to stripes of arbitrary length.
private theorem geom_bits {p : ℕ} (hp : 0 < p) (n m : ℕ) (hm : m < p*n) :
    (∑ j ∈ Finset.range n, ((2:ℕ)^p)^j).testBit m = true ↔ p ∣ m := by
  induction n generalizing m with
  | zero => simp at hm
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _
      (Nat.one_lt_pow hp.ne' (by decide : 1 < (2:ℕ)))]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hd
        by_contra h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
        omega
    · rw [Nat.mul_succ] at hm
      rw [ih (m-p) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl p)]

def stripe (N d : ℕ) : ℕ := (2^(d * (N/d + 1)) - 1) / (2^d - 1)

theorem stripe_iff {d m N : ℕ} (hd : 0 < d) (hm : m < N) :
    (stripe N d).testBit m = true ↔ d ∣ m := by
  have h : 1 < (2:ℕ)^d := Nat.one_lt_pow hd.ne' (by decide)
  rw [stripe, Nat.pow_mul, ← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]
  apply geom_bits hd
  have hx := Nat.mod_add_div N d
  have hr := Nat.mod_lt N hd
  rw [Nat.mul_succ]
  omega

/-- For d = 2 through k+1 mark d², d²+d, ... -/
def cross (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cross N k ||| (stripe N (k+2) <<< ((k+2)*(k+2)))

theorem crossed {m N : ℕ} (hm : m < N) (k : ℕ) :
    (cross N k).testBit m = true ↔ ∃ d : ℕ, 2 ≤ d ∧ d ≤ k+1 ∧ d*d ≤ m ∧ d ∣ m := by
  induction k with
  | zero =>
    rw [cross, Nat.zero_testBit]
    constructor
    · simp
    · rintro ⟨d, hd, he, _⟩
      omega
  | succ k ih =>
    rw [cross, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, stripe_iff (by omega) (by omega)]
    constructor
    · rintro (⟨d, hd, he, hsq, hdv⟩ | ⟨hsq, hdv⟩)
      · exact ⟨d, hd, by omega, hsq, hdv⟩
      · exact ⟨k+2, by omega, by omega, hsq,
          (Nat.dvd_sub_iff_left hsq (dvd_mul_right _ _)).mp hdv⟩
    · rintro ⟨d, hd, he, hsq, hdv⟩
      rcases (show d ≤ k+1 ∨ d = k+2 by omega) with h | rfl
      · exact Or.inl ⟨d, hd, h, hsq, hdv⟩
      · exact Or.inr ⟨hsq, (Nat.dvd_sub_iff_left hsq (dvd_mul_right _ _)).mpr hdv⟩

def sieve (N k : ℕ) : ℕ := clear (2^N - 1) (3 ||| cross N k)

theorem sieve_iff {k m N : ℕ} (hl : N < (k+2)*(k+2)) (hm : m < N) :
    (sieve N k).testBit m = true ↔ m.Prime := by
  have e : Nat.testBit 3 m = decide (m < 2) := Nat.testBit_two_pow_sub_one 2 m
  rw [sieve, clear_bit, Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
    Nat.testBit_or, ne_eq, Bool.or_eq_true, e, decide_eq_true_eq, crossed hm, Nat.prime_def_le_sqrt]
  constructor
  · intro h
    have h2 : ¬ m < 2 := fun hh => h.2 (.inl hh)
    refine ⟨by omega, fun d hd he hdv => ?_⟩
    have hs : m.sqrt < k+2 := Nat.sqrt_lt.mpr (by omega)
    exact h.2 (.inr ⟨d, hd, by omega, Nat.le_sqrt.mp he, hdv⟩)
  · rintro ⟨h, p⟩
    refine ⟨hm, ?_⟩
    rintro (e' | ⟨d, hd, _, he, hdv⟩)
    · omega
    · exact p d hd (Nat.le_sqrt.mpr he) hdv

/-- All 3-smooth gaps below 2^b, in order. -/
def gaps (b : ℕ) : List ℕ :=
  (((List.range b).flatMap fun a =>
    (List.range b).map fun c => 2^a * 3^c).filter fun d => d < 2^b).insertionSort (· ≤ ·)

theorem gaps_mem {b d : ℕ} : d ∈ gaps b ↔ d < 2^b ∧ is3Smooth d := by
  rw [gaps, List.mem_insertionSort, List.mem_filter, decide_eq_true_eq, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, _, h⟩, hlt⟩
    obtain ⟨c, _, hc⟩ := List.mem_map.mp h
    exact ⟨hlt, a, c, hc.symm⟩
  · rintro ⟨h, a, c, rfl⟩
    have ha : 2^a < (2:ℕ)^b := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) h
    have hc : 2^c < (2:ℕ)^b := lt_of_le_of_lt ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) c).trans
      (Nat.le_mul_of_pos_left _ (by positivity))) h
    refine ⟨⟨a, List.mem_range.mpr ?_, List.mem_map.mpr ⟨c, List.mem_range.mpr ?_, rfl⟩⟩, h⟩
    · exact lt_of_not_ge fun hh => (not_le_of_gt ha) (Nat.pow_le_pow_right (by decide) hh)
    · exact lt_of_not_ge fun hh => (not_le_of_gt hc) (Nat.pow_le_pow_right (by decide) hh)

theorem gaps_sorted (b : ℕ) : (gaps b).Pairwise (· ≤ ·) := by
  exact List.pairwise_insertionSort _ _

/-- S is a set of candidate predecessors. After processing gap d, remove
    p from S whenever p+d is prime. Only the first successful jump can count. -/
def jump (P : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 4
  | d :: ds, S => (S <<< d) ||| jump P ds (clear S (P >>> d))

theorem jump_spec {P G q : ℕ} (ds : List ℕ) (S : ℕ)
    (hs : ∀ p : ℕ, S.testBit p = true → G.testBit p = true)
    (hd : ∀ d ∈ ds, is3Smooth d)
    (ho : ds.Pairwise (· ≤ ·))
    (hr : ∀ p d e : ℕ, S.testBit p = true → d ∈ ds → is3Smooth e →
      e < d → P.testBit (e+p) = true → e ∈ ds)
    (hq : (jump P ds S).testBit q = true) :
    q = 2 ∨ ∃ p : ℕ, G.testBit p = true ∧ p < q ∧ is3Smooth (q-p) ∧
      ∀ e : ℕ, is3Smooth e → e < q-p → P.testBit (e+p) ≠ true := by
  induction ds generalizing S with
  | nil =>
    change ((2:ℕ)^2).testBit q = true at hq
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hq
    exact Or.inl hq.symm
  | cons d ds ih =>
    rw [jump, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hq
    obtain ⟨ho, hot⟩ := List.pairwise_cons.mp ho
    rcases hq with ⟨hle, hit⟩ | nxt
    · have hsd := hd d (by simp)
      have hd0 : 0 < d := by
        obtain ⟨a, c, rfl⟩ := hsd
        positivity
      refine Or.inr ⟨q-d, hs _ hit, by omega, by rwa [show q-(q-d) = d by omega], ?_⟩
      intro e he hlt heq
      rcases List.mem_cons.mp (hr _ d _ hit (by simp) he (by omega) heq) with h | h
      · omega
      · have := ho _ h
        omega
    · apply ih _ _ _ hot _ nxt
      · exact fun p hp => hs _ (clear_bit.mp hp).1
      · exact fun j hj => hd _ (List.mem_cons_of_mem _ hj)
      · intro p v e hp hv he hlt hh
        obtain ⟨hp', hno⟩ := clear_bit.mp hp
        rw [Nat.testBit_shiftRight] at hno
        rcases List.mem_cons.mp (hr p v e hp' (List.mem_cons_of_mem _ hv) he hlt hh) with rfl | h
        · exact False.elim (hno hh)
        · exact h

/-- No positive witness is trusted. The two inclusions together certify
    primality, the base case and a strictly smaller valid predecessor. -/
def valid (P G b : ℕ) : Prop := G &&& P = G ∧ G &&& jump P (gaps b) G = G

theorem marked {N k P G b : ℕ} (hN : N < (k+2)*(k+2)) (hP : P = sieve N k)
    (h : valid P G b) (q : ℕ) (hq : q < N) (hg : G.testBit q = true) : InGrimm q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have prime : q.Prime := (sieve_iff hN hq).mp (hP ▸ subset_bit h.1 hg)
    rcases jump_spec (G := G) (gaps b) G (fun _ hx => hx)
        (fun _ hd => (gaps_mem.mp hd).2) (gaps_sorted b)
        (fun _ _ _ _ hd he lt _ => gaps_mem.mpr ⟨lt.trans (gaps_mem.mp hd).1, he⟩)
        (subset_bit h.2 hg) with rfl | ⟨p, hp, hpq, hs, first⟩
    · exact .start
    · refine .step p q (ih p hpq (by omega) hp) prime hpq hs ?_
      intro r hpr hrq hr hsm
      apply first (r-p) hsm (by omega)
      rw [Nat.sub_add_cancel hpr.le, hP]
      exact (sieve_iff hN (hrq.trans hq)).mpr hr

/-- Set of sums with the small summand restricted to the given list. -/
def sums (G : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (G <<< p) ||| sums G ps

theorem sum_bit {G m : ℕ} (l : List ℕ) :
    (sums G l).testBit m = true ↔ ∃ p ∈ l, p ≤ m ∧ G.testBit (m-p) = true := by
  induction l with
  | nil => simp [sums]
  | cons p ps ih =>
    rw [sums, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, h⟩)
      · exact ⟨p, .inl rfl, hp⟩
      · exact ⟨q, .inr hq, h⟩
    · rintro ⟨q, rfl | hq, h⟩
      · exact .inl h
      · exact .inr ⟨q, hq, h⟩

def evens (N : ℕ) := clear (stripe N 2) (2^6 - 1)

theorem target_bit {n N : ℕ} (lo : 3 ≤ n) (hi : 2*n < N) :
    (evens N).testBit (2*n) = true := by
  rw [evens, clear_bit, stripe_iff (by decide) hi, Nat.testBit_two_pow_sub_one,
    ne_eq, decide_eq_true_eq]
  exact ⟨dvd_mul_right _ _, by omega⟩

theorem reach {N k G b : ℕ} (hN : N < (k+2)*(k+2)) (hv : valid (sieve N k) G b)
    {l : List ℕ} {u : ℕ} (hl : ∀ p ∈ l, p ≤ u ∧ G.testBit p = true)
    (hc : evens N &&& sums G l = evens N)
    (n : ℕ) (lo : 3 ≤ n) (hi : 2*n < N) :
    ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2*n ∧ p ≤ u := by
  obtain ⟨p, hp, ple, hq⟩ := (sum_bit l).mp (subset_bit hc (target_bit lo hi))
  exact ⟨p, 2*n-p, marked hN rfl hv _ (by omega) (hl p hp).2,
    marked hN rfl hv _ (by omega) hq, Nat.add_sub_of_le ple, (hl p hp).1⟩

/-- Along this deterministic chain an actual term cannot lie strictly between
    a predecessor and its first successful jump, even on a different derivation. -/
theorem first_le (r : ℕ) (hr : InGrimm r) :
    ∀ p : ℕ, InGrimm p → p < r → ∀ d : ℕ,
    (∀ a : ℕ, p < a → a < d → a.Prime → ¬ is3Smooth (a - p)) → d ≤ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro p hp hpr d hfirst
    cases hr with
    | start =>
      cases hp with
      | start => omega
      | step _ _ _ pp _ _ _ => have := pp.two_le; omega
    | step v r hv pr hvr sr first =>
      rcases lt_trichotomy p v with h | rfl | h
      · exact le_trans (ih v hvr hv p hp h d hfirst) hvr.le
      · exact le_of_not_gt fun h => hfirst _ hpr h pr sr
      · exact (not_le_of_gt hpr (ih p hpr hp v hv h r first)).elim

theorem initialSegment {N k P G b : ℕ} (hN : N < (k+2)*(k+2)) (hP : P = sieve N k)
    (h : valid P G b) (z : ℕ) (hz : z < N) (hg : G.testBit z = true)
    (r : ℕ) (hr : r ≤ z) (hc : InGrimm r) : G.testBit r = true := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rcases hr.eq_or_lt with rfl | hr
    · exact hg
    rcases jump_spec (G := G) (gaps b) G (fun _ hx => hx)
        (fun _ hd => (gaps_mem.mp hd).2) (gaps_sorted b)
        (fun _ _ _ _ hd he lt _ => gaps_mem.mpr ⟨lt.trans (gaps_mem.mp hd).1, he⟩)
        (subset_bit h.2 hg) with rfl | ⟨p, hp, hpz, _, first⟩
    · cases hc with
      | start => omega
      | step _ _ _ pp _ _ _ => have := pp.two_le; omega
    · refine ih p hpz (by omega) hp ?_
      apply le_of_not_gt
      intro hpr
      refine (not_le_of_gt hr) (first_le r hc p (marked hN hP h _ (by omega) hp) hpr z ?_)
      intro a hpa haz ha hsm
      apply first (a-p) hsm (by omega)
      rw [Nat.sub_add_cancel hpa.le, hP]
      exact (sieve_iff hN (haz.trans hz)).mpr ha

def chain : ℕ := 0x208a00020020a00000220000000200000000000000000000000000200200200000000000000000000000228200208800000008000808000000000000000a20000000000000800800020020808200008000800800800808208000000000000200000000000000000220808000000000000208200000200200000000000220020200020000028800800820800000800000a08000200000208000000000000000000000008820208000820000000000000000020200200020000000000000000000000000000000000000000000000000000000000000000000000000000000020020000028808000a00008220000000000000000028220020000808000000000000000008208820000800000008a00000000000200020800800000000a00008008000208000800820020000800808000800020020200028808200020a00020000020000a00020000028220000000000000000000000028228000000000000000000000008000228200008800800000000000a08008000220208200000000000000000000000000200000000000000000228000008820800000000000020000800020208000800028008000a00000000000000020000800000000820208000008008000800828820020020200208000000000008000820000800000000000020a20000a00020200000000000000000000000000000000000000000000000000000200000000220000800028000820000800000008800a00000000000000000200000200200200028800000000000800020220020800000000000800000000808008800808800020020000000200008220020800000000000000000000000000800000820808200020000000020020020200000000000200000000000000000000000000000000000228808000820000000000000800000000000020800000000000020800000008008208000800000000000000000000000000000008228000000000008228820020000000000020028000008800820200200008000008008820000000028008000000000000000000000008008220200200208800020800000828000008000000000000000000000000008000000008200000000000000000000000200008800800020000000020808208000a00008000208800000000000020820000820028008800000000000020000000000020028000800000808000a20000020800000000800000000000800800a00000000000000000000000000000000000000000000000000000220808008000200000000000000028000a00208000220020800800020000800000800000008220208a20020028220200000000220000000020800020200000000000220000000200008228800a00200020000000000000800000800808800000000000800000008208000800028000220020208000008208800a00200028000000000000000000000008800000000a20208000000000000000a20800000000000020800000000a08000808220a00000228000008820800800800000a00200020000000220a08800000008a00208a00000000220800000000000800a08000008000800000000000020820000000000028000208000000000000000000000008000800020000020000000000000000000000000020028800000800000008820208000000008200008000000008a00000220000020220200000000000000000000000000000000000000000000000208808228000000000000220a20000820000000000000000020020800800820000000000000000000000000000000000000000800820020020020200000000000000000000000208820200000000000000000000000200020000a20000020020200228000000000000000000000000000000000008200008820800000000800820020000800808000800000000000a00008220820a00008008008000200020000020800000800000008220000000028200000000200008000800000000000000000000000000000000000000020220000800800800000000000000000000000000000000000820000000020028000008000808208000808000800020000000000020028200000000000200020a00000000000000000000000208000000000008000200200020800000000000808000000000000200000220000800820000020800808000800020a20208008828008820800820000028200000200008000000008000808220000a00020800000000800000008000000000000000000000000000000000000000000000000000000000000000000000008808000200008000820208800000a00020000800000008000008820208828008208800a08a20000000220a00000000208000800000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208008000000008000800020000000220828000800800000000000000000828800000000000020028000800000820020200200000000000000020a08220028208800000000820200000000208000200200000000000200220000000000020020808000808208000800000808000200000000000008800a00200000000000208000000000000000828800000000000020020020200008a00020020000808828008200000200020800000000000800028000000000000000000000008000008208000008820020020a00208800000000000000000000000000a08220808000800a00008000200020208800020020000000000020208820000000000020800a08000000008200000200000200000000220000000000000a08000000000008800800020020000808800000000000820000000000000000000000000000000000000000808000000000000000008000000000000000000000000008800028208000800828008000000000000000000000000008808000000008200020020000000220020228820808200020000000208800820200220000000000020020800820808220020000028808200200200020820208800000000000020020a00000000228000208800000008800000000000000000000000000000000000000000000000a00200008208200000220000020000800000800020a20200000000000000000200008008000808a20020028220800000000000a00008000000008200000200028200000000208000008820000000028008220000000000020000808a00020000000000028800020000000000020000a00200020820200000200200020028000208000000008800808a28008008000200000000220000800a00000220800a00028008208800800a08000200000000200020000800000000000000000808800028000200000000000200020800800800000000000020020020000000220020020020000000000020a00008828000008000000000008008220808800000008200008000000000000000000000008000800028800020820208800020000000000000800000000808a20020000a00008800800020200008800808200020000000000028000200028008220000000000000000000000000028008000800800000000800a00020020028000008800000000800000008800000000000a20820208800000000800020200200028008000200008220020028000208220820020000808008800020a00000228008000800000000800000000800000000000000000000000000000008828008008000000000000000000000000000000000008208008000800800000820020820a08000820228a00008008820000000000020000020200200020800020020800828800000a00008200020000000000000828220000800000000000000000820000000000000a28000000000000000008000000008220800000000000000000000000800808000000000000200000000000000020028000a20000020000000200000000000200220000808000200200200028820028000200228000220820800800020000000200028820000020200200020020000000020000028220000000000020800000000000000000000000000000000000000020020020200020800000800000800000008800000a00028200000000000000020020a08208800020800800a00020228820000800020208220000820000000020000000000028800a08000808000000008000808200020000020820228000800020828000000008208820000a00208800000000800a00000000000000000000000000000000000000000000000000000000000000020820208000200000000208220000028000208000000000000000000000000008000200000000000220000a08200000220000000000028008000808208000228a00000000000008000800028008000000008820820028220000800000000820208208800000000000a28000000000008808820028800000800820000800000808000000000000200000208000808800800000000808220020020000800820800020020a08800020200020000820800000000000a08000008000808220020200000000200000000000200208800020000000208800028000808008000000000008808808208220808200000000000200200008228000000000000000a20a08200008000800000800020020020808000000000000000000000008800000000000000000a00000000000000000200008000000000000000008a00000208000220000800a00000000000000020020208a00008a20000000000000000000000000000000000020800a00228820000000200020808200000000200000200020000020000000020208200000000220800000000000000000a08000220020800000800000000000800000008820808808000008200208000000000000208220000028a00008820808200200008a08808220000000020020020800000808000000000008800020000820200008008208220000820020020820200020820000020808208808200000000220020220000800a20000000000000000020020220200020028008000800000000000a20208000008228220000020000020800000008000008000800820028208000208000000008800000828820208200208800000000800800a00020020200000200000200200000220800000000800000808000820a08008000008000008008008200000200020000020220800800808200200000000000200000000220020020000800a00000208800800800800000000000020808200020000000000020800a08000828200020000000000020000800000008220800a00008000008820800808000000000000000800000000a00020028008000008a20000000000000808000000000008220000000000000000000000000000000000000000000000000000000000000000000000000000000020000000020800020000a08000000008800800a08008220020808008820028000208820020000020000a00020020800a08800000008000000008808200200000208008208800000a20028000820000000000020a00008800000000a00000200028008200208800820200200000220800020800800000800020a00200028800000000a08000000000000000000000008800000a00028008000008800020208220800820808220220208000820028800000a00000000000008800820200200000000000008800000000000020020200020000020000000228000000000008220020020000800808000008000008000000000000000820000000020800000000000800a00220808008200008a00000200200208000000000000000800000008000008808820200000208800000008800a08220020028220208000800028220000a08000200020800020000020000a00020020028000000000000208820000828000200020000000000028200208000008000000008800808200220808208820020000000208808000800a08200020220000000020028000a00000220000020800800820028200020000800808000220a00028800020000000000020220000800000820000020000820828000820208200020000020a08000800020220808800000000800000000000000000a00000000208820200008000008000000000008008000008200020028220a08800820200000000000000020a00000200020220800000a20000000000000000020220800000008828008800000000000020a20800a20808208000000008000200000208200028200200000228800020020000808800000000000820828008220000808008000800a00000000220020808200000000000200208000000000000220028228800000808000220a00008008008000820a08a00020000820808000820028000008a20800000a00008208820000000000000000000000000000000000020200020028000800800a00020000020000a00008228000800828008200020800000828208a00000000000008800a08a08800020220000028800000a00008220000000000000820800020200000228008000820808220800000800800800828220020000000000028a20200000000208000a00020028008800a08820800000000800a20000020220208008820020000000200020000000208800820020200008800000000000a08220000000020208000808000220808200008000a20a00200000220000800828808228820808a00000200220200020000000020a08808000000000000220808008200008208008220a00000208800000000a00220820228000808a00020208800000800020000a20a00020000028a00200020000020020808a20800000000a00020000000000000a20000000000000000020028820000820820000800000a20000028800000000828228200008808808220800808008008228800800828808228800000800020000000000000828008a20000000000020020a08220020208000800020000020820208228800020800800820028220020808208000208220000808000008a00008a20000028800a00200000220220808820800020000808220028208800800a20828200020a08000820000a00208808808008a20208820020020220208820808220000000228800000a20a08200028228800800a20028208820800a08000228a20208828828208a20a08a28ac

def small : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 139, 151, 157, 163, 167, 173, 179, 181, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 307, 311, 313, 317, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 421, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 521, 523, 547, 599, 617, 647, 683, 797, 887]

theorem certificate : valid (sieve 41201 202) chain 9 := by
  unfold valid
  decide +kernel

theorem small_ok : ∀ p ∈ small, p ≤ 887 ∧ chain.testBit p = true := by
  have hh : small.all (fun p => decide (p ≤ 887) && chain.testBit p) = true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hh

theorem allEven : evens 41201 &&& sums chain small = evens 41201 := by
  decide +kernel

theorem bound (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 20600) :
    ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2*n ∧ p ≤ 887 :=
  reach (by decide : 41201 < (202+2)*(202+2)) certificate small_ok allEven n lo (by omega)

theorem exact_at (r : ℕ) (hr : r ≤ 41189) : chain.testBit r = true ↔ InGrimm r :=
  ⟨marked (by decide : 41201 < (202+2)*(202+2)) rfl certificate r (by omega),
   initialSegment (by decide : 41201 < (202+2)*(202+2)) rfl certificate 41189 (by decide) (by decide +kernel) r hr⟩

theorem sharp (p q : ℕ) (hp : InGrimm p) (hq : InGrimm q)
    (h : p+q = 2*13808) : 887 ≤ p := by
  have none : (sums chain ((List.range 887).filter chain.testBit)).testBit (2*13808) ≠ true := by
    decide +kernel
  apply le_of_not_gt
  intro hlt
  apply none
  apply (sum_bit _).mpr
  exact ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, (exact_at _ (by omega)).mpr hp⟩,
    by omega, by rw [show 2*13808-p = q by omega]; exact (exact_at _ (by omega)).mpr hq⟩

/-- The worst target on this interval is 27616 = 887 + 26729.
    Even when the permitted pair can depend on n, 887 cannot be reduced. -/
theorem least : IsLeast {B : ℕ | ∀ n : ℕ, 10300 < n → n ≤ 20600 →
    ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2*n ∧ p ≤ B} 887 := by
  constructor
  · intro n hn h
    exact bound n (by omega) h
  · intro B hB
    obtain ⟨p, q, hp, hq, hv, hl⟩ := hB 13808 (by decide) (by decide)
    exact (sharp p q hp hq hv).trans hl

end SmoothJumps

theorem OMA.solution : OMA.R_oeis_a394657_R1_H2_R1_H2_R1.H1 := by
  intro n hn h
  obtain ⟨p, q, hp, hq, hv, -⟩ := SmoothJumps.least.1 n hn h
  exact ⟨p, q, hp, hq, hv⟩
