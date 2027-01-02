import Mathlib

/-! OEIS A082871, both factorials at least 2. Also a uniform weighted theorem. -/

namespace FactorialSquares

def upper : ℕ → ℕ
  | 0 => 0
  | n+1 => upper n + if n ≤ 23 then (if n.Prime then 1 else 0)
                    else (if n.gcd 25852016738884976640000 = 1 then 1 else 0)

lemma upper_bound (n : ℕ) : Nat.primeCounting' n ≤ upper n := by
  induction n with
  | zero => simp [Nat.primeCounting', upper]
  | succ n ih =>
    rw [Nat.primeCounting', Nat.count_succ, upper]
    apply Nat.add_le_add ih
    by_cases hn : n ≤ 23
    · simp [hn]
    by_cases hp : n.Prime
    · have hc : n.gcd 25852016738884976640000 = 1 := by
        change Nat.Coprime n (23 : ℕ).factorial
        rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
        omega
      simp [hp, hn, hc]
    · simp [hp, hn]

set_option maxRecDepth 8192 in
lemma counts : Nat.primeCounting 650 ≤ 120 ∧ Nat.primeCounting 720 ≤ 130 ∧
    Nat.totient 210 = 48 := by
  exact ⟨le_trans (upper_bound 651) (by decide +kernel),
    le_trans (upper_bound 721) (by decide +kernel), by decide +kernel⟩

/-- Count at most 48 candidates in each complete block of 210 beyond the base. -/
lemma sparse {n : ℕ} (hn : 480 ≤ n) : 4 * n.primeCounting ≤ n := by
  obtain ⟨ha,hb,hc⟩ := counts
  by_cases h : n ≤ 650
  · have := Nat.monotone_primeCounting h
    omega
  by_cases h' : n ≤ 720
  · have := Nat.monotone_primeCounting h'
    omega
  have v := Nat.primeCounting_add_le (a := 210) (k := 720) (by decide)
    (by decide) (n-720)
  rw [Nat.add_sub_of_le (by omega : 720 ≤ n), hc] at v
  omega

lemma choose_lower {n k : ℕ} (hn : k * k ≤ n) (hk : 0 < k) :
    (n+k)^k < ((n+k).choose k)^2 := by
  have hc : (n+k)^k ≤ k^k * (n+k).choose k := by
    refine Nat.le_of_mul_le_mul_left (c := k.factorial) ?_ (Nat.factorial_pos k)
    rw [mul_left_comm k.factorial, ← Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.factorial_eq_prod_range_add_one, Nat.ascFactorial_eq_prod_range,
      show k^k = ∏ _i ∈ Finset.range k, k by simp,
      show (n+k)^k = ∏ _i ∈ Finset.range k, (n+k) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    have := Finset.mem_range.mp hi
    have v := Nat.mul_le_mul_right n (show i + 1 ≤ k by omega)
    rw [show n + 1 + i = n + (i + 1) by omega]
    nlinarith only [v]
  have hl := Nat.pow_lt_pow_left (show k*k < n+k by omega) hk.ne'
  rw [mul_pow] at hl
  have lt : k^k * k^k < k^k * (n+k).choose k := lt_of_lt_of_le hl hc
  have lt' := Nat.lt_of_mul_lt_mul_left lt
  exact lt_of_le_of_lt hc (by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right lt' (Nat.choose_pos (by omega)))

/-- A prime larger than twice the block length divides its product. -/
theorem large_prime {n k : ℕ} (hn : k * k ≤ n) (hk : 240 ≤ k) :
    ∃ p, Nat.Prime p ∧ 2*k < p ∧ p ∣ (n+k).choose k := by
  by_contra! h
  have hc : (n+k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have sub : ((n+k).choose k).primeFactors ⊆ (2*k).primesLE := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun hl => h p hp hl hd),hp⟩
  have r := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at r
  have u := sparse (show 480 ≤ 2*k by omega)
  have hc' : (n+k).choose k ≤ (n+k)^((n+k).choose k).primeFactors.card := by
    calc
      _ = ∏ p ∈ ((n+k).choose k).primeFactors, p ^ ((n+k).choose k).factorization p :=
        Nat.prod_primeFactors_pow_factorization hc
      _ ≤ _ := Finset.prod_le_pow_card _ _ _ (fun _ _ =>
        Nat.pow_factorization_choose_le (by omega))
  apply (choose_lower hn (by omega : 0 < k)).not_ge
  refine le_trans (Nat.pow_le_pow_left hc' 2) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end FactorialSquares

/-! A uniform obstruction for every coefficient on the larger factorial. -/

namespace FactorialSquares

lemma divisor_in_block {n k : ℕ} (hn : k * k ≤ n) (hk : 240 ≤ k) :
    ∃ p m : ℕ, Nat.Prime p ∧ 2*k < p ∧ n < m ∧ m ≤ n + k ∧ p ∣ m := by
  obtain ⟨p,hp,hk',hd⟩ := large_prime hn hk
  have hh : p ∣ (n+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  rw [Nat.ascFactorial_eq_prod_range, (Nat.prime_iff.mp hp).dvd_finsetProd_iff] at hh
  obtain ⟨i,hi,hh⟩ := hh
  have := Finset.mem_range.mp hi
  exact ⟨p,n+1+i,hp,hk',by omega,by omega,hh⟩

/-- The first multiple of p after x is even. When p² > x this fixes the parity of vₚ(x!). -/
lemma large_odd {x p m : ℕ} (hp : Nat.Prime p) (h1 : x < 2*m)
    (h2 : 2*m ≤ x+p) (h3 : x < p^2) (hd : p ∣ m) :
    Odd (x.factorial.factorization p) := by
  have h0 : 0 < x := by
    have hm : 0 < m := by omega
    have := Nat.le_of_dvd hm hd
    omega
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow h0.ne' h3)]
  simp only [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  obtain ⟨q,hq⟩ := hd
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q=0 by omega, mul_zero] at hq
    omega
  have h : (2*(q-1)+1+1)*p = 2*m := by
    rw [show 2*(q-1)+1+1 = 2*q by omega, hq]
    ring
  have hdiv : x/p = 2*(q-1)+1 := by
    apply Nat.div_eq_of_lt_le
    · rw [add_mul, one_mul] at h
      omega
    · omega
  exact ⟨q-1,hdiv⟩

/-- There is a prime at which x! has odd valuation, dividing the quotient y!/x!. -/
theorem obstruction (x y : ℕ) (hx : 115200 ≤ x)
    (h : x + 2 * (x/2).sqrt ≤ y) :
    ∃ p, Nat.Prime p ∧ Odd (x.factorial.factorization p) ∧
      p ∣ (x+1).ascFactorial (y-x) := by
  let n := x/2
  let k := n.sqrt
  have hn : k*k ≤ n := Nat.sqrt_le n
  have hk : 240 ≤ k := Nat.le_sqrt.mpr (by unfold n; omega)
  obtain ⟨p,m,hp,hl,hm,hu,hd⟩ := divisor_in_block hn hk
  have hv : n < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hx' : x ≤ 2*n+1 := by unfold n; omega
  have hx'' : 2*n ≤ x := by unfold n; omega
  have hs : x < p^2 := by
    have := Nat.mul_self_le_mul_self (show 2*k+1 ≤ p by omega)
    nlinarith only [this, hv, hx', show 240*240 ≤ k*k from Nat.mul_self_le_mul_self hk]
  change x + 2*k ≤ y at h
  refine ⟨p, hp, large_odd hp (m := m) (by omega) (by omega) hs hd, ?_⟩
  apply dvd_trans (show p ∣ 2*m from dvd_mul_of_dvd_right hd _)
  rw [Nat.ascFactorial_eq_prod_range]
  have hmem : 2*m-x-1 ∈ Finset.range (y-x) := Finset.mem_range.mpr (by omega)
  have := Finset.dvd_prod_of_mem (fun i => x+1+i) hmem
  rwa [show x+1+(2*m-x-1) = 2*m by omega] at this

lemma must_divide {x Q p : ℕ} (odd : Odd (x.factorial.factorization p))
    (sq : IsSquare (x.factorial * (1+Q))) : p ∣ 1+Q := by
  by_contra h
  obtain ⟨z,hz⟩ := sq
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, mul_zero] at hz
    exact (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (by omega)) hz
  have hh := congrArg (fun t : ℕ => t.factorization p) hz
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (by omega : 1+Q ≠ 0),
    Nat.factorization_mul hz0 hz0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h] at hh
  exact (by rw [Nat.odd_iff] at odd; omega : False)

/-- Uniform in the natural multiplier a, including zero. -/
theorem long_gap (x y a : ℕ) (hx : 115200 ≤ x) (h : x + 2 * (x/2).sqrt ≤ y) :
    ¬ IsSquare (x.factorial + a*y.factorial) := by
  obtain ⟨p,hp,ho,hd⟩ := obstruction x y hx h
  intro sq
  have fac : x.factorial * (x+1).ascFactorial (y-x) = y.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le (by omega : x ≤ y)]
  have he : x.factorial * (1+a*(x+1).ascFactorial (y-x)) =
      x.factorial + a*y.factorial := by rw [← fac]; ring
  rw [← he] at sq
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd a)).mp
    (must_divide ho sq))

end FactorialSquares

namespace FactorialSquares

/-- 4(x+1) is small compared with a dyadic scale far below √x. -/
lemma dyadic (k : ℕ) (hk : 240 ≤ k) :
    4*(k+1)^2 ≤ 2^(k/4) := by
  have large (l : ℕ) (hl : 60 ≤ l) : 64*(l+1)^2 ≤ 2^l := by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l hl ih =>
      rw [pow_succ 2 l]
      nlinarith [Nat.mul_self_le_mul_self hl]
  refine le_trans ?_ (large (k/4) (by omega))
  have h := Nat.pow_le_pow_left (show k+1 ≤ 4*(k/4+1) by omega) 2
  nlinarith only [h]

/-- At a short distance, even an exponential coefficient cannot compensate
    for the product of the primes between x/2 and x. -/
lemma short_bound (x y a : ℕ) (hx : 115200 ≤ x)
    (hy : x ≤ y) (hs : y < x + 2 * (x/2).sqrt)
    (ha : a ≤ 2^(x/4)) :
    1+a*(x+1).ascFactorial (y-x) < 2^(x/2) := by
  let n := x/2
  let k := n.sqrt
  let e := k/4
  have hn : k*k ≤ n := Nat.sqrt_le n
  have hk : 240 ≤ k := Nat.le_sqrt.mpr (by unfold n; omega)
  have he : 60 ≤ e := by unfold e; omega
  have he' : 4*e ≤ k := by unfold e; omega
  change y < x + 2*k at hs
  have hx' : x ≤ 2*n+1 := by unfold n; omega
  have hv : n < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have small : y ≤ 2^e := by
    refine le_trans ?_ (dyadic k hk)
    nlinarith
  have span : x/4 + e*(y-x) + 2 ≤ x/2 := by
    have d := Nat.mul_le_mul_left e (show y-x+1 ≤ 2*k by omega)
    have b := Nat.mul_le_mul_right k he'
    have r : x/4 = n/2 := by unfold n; omega
    change x/4 + e*(y-x) + 2 ≤ n
    nlinarith [show 2*(n/2) ≤ n by omega]
  have low : (x+1).ascFactorial (y-x) ≤ 2^(e*(y-x)) := by
    refine le_trans (Nat.ascFactorial_le_pow_add x (y-x)) ?_
    rw [Nat.add_sub_of_le hy, pow_mul]
    exact Nat.pow_le_pow_left small _
  have pp := Nat.mul_le_mul ha low
  rw [← pow_add] at pp
  have ub := Nat.pow_le_pow_right (by decide : 0 < 2) span
  rw [pow_add _ _ 2] at ub
  have : 0 < 2^(x/4+e*(y-x)) := by positivity
  omega

end FactorialSquares

-- Credit: @physbuzz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.lean
-- Only the valuation rule, Bertrand cutoff and small cases are needed.
namespace FactorialSquares

lemma once_dvd {p x : ℕ} (hp : p.Prime) (hlo : p ≤ x) (hhi : x < 2*p) :
    x.factorial.factorization p = 1 := by
  have s : x < p ^ 2 := by nlinarith [hp.two_le, Nat.mul_le_mul_right p hp.two_le]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega : x ≠ 0) s)]
  simp only [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [Nat.mul_comm] using hhi)

lemma not_large {x y p : ℕ} (hp : p.Prime) (hlo : p ≤ x) (hhi : x < 2*p)
    (hxy : x ≤ y) (sq : IsSquare (x.factorial+y.factorial)) : y < 2*p := by
  by_contra! hy
  have divx : p ∣ x.factorial := Nat.dvd_factorial hp.pos hlo
  have divy : p ∣ y.factorial := Nat.dvd_factorial hp.pos (hlo.trans hxy)
  obtain ⟨z,hz⟩ := sq
  have dp : p ∣ z*z := hz ▸ dvd_add divx divy
  have dz : p ∣ z := (hp.dvd_mul.mp dp).elim id id
  have dd : p^2 ∣ x.factorial+y.factorial := by simpa [hz,pow_two] using mul_dvd_mul dz dz
  have yy : p^2 ∣ y.factorial := by
    have hp' : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    exact (show p^2 ∣ p.factorial * p.factorial by simpa [pow_two] using mul_dvd_mul hp' hp').trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add p p).trans (Nat.factorial_dvd_factorial (by omega)))
  have ddx : p^2 ∣ x.factorial := (Nat.dvd_add_iff_left yy).mpr dd
  have v := (hp.pow_dvd_iff_le_factorization x.factorial_ne_zero).mp ddx
  rw [once_dvd hp hlo hhi] at v
  omega

lemma bertrand_bound {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) (sq : IsSquare (x.factorial+y.factorial)) : y < 2*x := by
  obtain ⟨p,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (x/2) (by omega)
  have t := not_large hp (by omega : p ≤ x) (by omega : x < 2*p) hxy sq
  omega

lemma small {x y : ℕ} (lo : 2 ≤ x) (hi : x ≤ 10) (le : x ≤ y)
    (sq : IsSquare (x.factorial+y.factorial)) : (x=2 ∧ y=2) ∨ (x=4 ∧ y=5) := by
  have b := bertrand_bound lo le sq
  have lim : y < 20 := by omega
  have checked : ∀ a : Fin 11, ∀ b : Fin 20, 2 ≤ a.val → a.val ≤ b.val →
      IsSquare (a.val.factorial+b.val.factorial) → (a.val=2 ∧ b.val=2) ∨ (a.val=4 ∧ b.val=5) := by
    decide +kernel
  exact checked ⟨x,by omega⟩ ⟨y,lim⟩ lo le sq

end FactorialSquares

/-! Two existing finite checks for the interior of A082871. -/

namespace FactorialSquares

-- Credit: @ehsanmok
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.H2.R1.lean
private def PL : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]
private def cands (x : ℕ) : List ℕ := PL.filter fun p => Nat.ble p x && Nat.blt x (2*p)

private def tst (c : List ℕ) (A : ℕ) : Bool := c.any fun p => !Nat.beq ((1+A) % p) 0

private def loop (c : List ℕ) (x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, k, A => tst c A && loop c x f (k+1) ((x+1+k)*A)

lemma loop_spec (c : List ℕ) (x : ℕ) : ∀ f k, loop c x f k ((x+1).ascFactorial k) = true →
    ∀ j, j < f → tst c ((x+1).ascFactorial (k+j)) = true := by
  intro f
  induction f with
  | zero => intro k _ j hj; omega
  | succ f ih =>
    intro k h j hj
    simp only [loop, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have h2 := h.2
      rw [← Nat.ascFactorial_succ] at h2
      have h3 := ih (k+1) h2 j (by omega)
      rwa [show k + (j+1) = k+1+j by omega]

lemma PL_prime : ∀ p ∈ PL, p.Prime := by decide +kernel

lemma fin_all : ∀ x < 400, 11 ≤ x → loop (cands x) x x 0 1 = true := by decide +kernel

lemma finite_part {x y : ℕ} (lo : 11 ≤ x) (hi : x < 400) (le : x ≤ y) (lt : y < 2*x) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ ¬ p ∣ 1+(x+1).ascFactorial (y-x) := by
  have h0 := fin_all x hi lo
  have h := loop_spec (cands x) x x 0 (by simpa using h0) (y-x) (by omega)
  rw [Nat.zero_add] at h
  unfold tst at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hc⟩ := h
  unfold cands at hp
  rw [List.mem_filter] at hp
  obtain ⟨hpl, hr⟩ := hp
  rw [Bool.and_eq_true] at hr
  have r1 : p ≤ x := Nat.le_of_ble_eq_true hr.1
  have r2 : x < 2*p := Nat.le_of_ble_eq_true hr.2
  refine ⟨p, PL_prime p hpl, r1, r2, fun hd => ?_⟩
  rw [Nat.mod_eq_zero_of_dvd hd] at hc
  simp at hc

lemma dvd_asc {x y n : ℕ} (h1 : x < n) (h2 : n ≤ y) : n ∣ (x+1).ascFactorial (y-x) := by
  rw [Nat.ascFactorial_eq_prod_range]
  have : n = x + 1 + (n - x - 1) := by omega
  rw [this]
  exact Finset.dvd_prod_of_mem (fun i => x + 1 + i) (Finset.mem_range.mpr (by omega))

lemma asc_mono (n : ℕ) {k l : ℕ} (h : k ≤ l) : (n+1).ascFactorial k ≤ (n+1).ascFactorial l := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Nat.ascFactorial_mul_ascFactorial]
  have hpos : 0 < (n+1+k).ascFactorial j := by
    rw [show n+1+k = (n+k)+1 by omega]
    exact Nat.ascFactorial_pos _ _
  exact Nat.le_mul_of_pos_right _ hpos

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.H2.R1.H2.R1.lean
lemma segment {start prime x : ℕ} (hp : prime.Prime) (ple : prime ≤ 2 * start)
    (bits : (Nat.log 2 (2 * prime) + 1) * (2 * prime - 1 - 2 * start) + 2 ≤ start)
    (lo : 2 * start ≤ x) (hi : x < 2 * prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  refine ⟨prime, hp, ple.trans lo, hi, ?_⟩
  let width := 2 * prime - 1 - x
  let digit := Nat.log 2 (2 * prime) + 1
  have end_le : x + width ≤ 2 * prime := by dsimp [width]; omega
  have width_le : width ≤ 2 * prime - 1 - 2 * start := by dsimp [width]; omega
  have index_le : digit * width + 2 ≤ x / 2 := by
    have := Nat.mul_le_mul_left digit width_le
    change digit * (2 * prime - 1 - 2 * start) + 2 ≤ start at bits
    omega
  have bound : (x+1).ascFactorial width ≤ 2^(digit * width) := by
    calc (x+1).ascFactorial width ≤ (x+width)^width := Nat.ascFactorial_le_pow_add x width
         _ ≤ (2^digit)^width := Nat.pow_le_pow_left (end_le.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le) _
         _ = _ := (pow_mul (2 : ℕ) digit width).symm
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) index_le
  rw [pow_add] at grow
  have pos : 0 < 2^(digit * width) := by positivity
  change 1 + (x+1).ascFactorial width < 2^(x/2)
  omega

lemma trial_prime {p : ℕ} (test : 2 ≤ p ∧
    (List.range (p.sqrt-1)).all (fun k => decide (p % (k+2) ≠ 0)) = true) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨test.1, ?_⟩
  intro divisor lo hi divides
  have check := List.all_eq_true.mp test.2 (divisor-2) (List.mem_range.mpr (by omega))
  have residue := of_decide_eq_true check
  change p % (divisor-2+2) ≠ 0 at residue
  rw [show divisor-2+2 = divisor by omega, Nat.mod_eq_zero_of_dvd divides] at residue
  exact residue rfl

private lemma chain_cover {x cap : ℕ} (tail : List ℕ) : ∀ start : ℕ,
    ((start :: (tail ++ [cap])).IsChain (fun a b =>
      (2 ≤ b ∧ (List.range (b.sqrt-1)).all (fun k => decide (b % (k+2) ≠ 0)) = true) ∧ b ≤ 2*a ∧
      (Nat.log 2 (2*b) + 1) * (2*b-1-2*a) + 2 ≤ a)) →
    2*start ≤ x → x < 2*cap →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  induction tail with
  | nil =>
    intro start links lo hi
    have edge := (List.isChain_cons_cons.mp links).1
    exact segment (trial_prime edge.1) edge.2.1 edge.2.2 lo hi
  | cons next rest ih =>
    intro start links lo hi
    obtain ⟨edge, rest_links⟩ := List.isChain_cons_cons.mp links
    by_cases before : x < 2*next
    · exact segment (trial_prime edge.1) edge.2.1 edge.2.2 lo before
    · exact ih next rest_links (by omega) hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma initial {x : ℕ} (lo : 400 ≤ x) (hi : x / 2 < 60184) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  apply chain_cover (cap := 60649)
    [211,223,233,241,251,263,271,283,293,307,317,331,347,359,373,389,401,421,439,
     461,479,503,523,547,571,593,619,647,673,701,733,761,787,823,859,887,919,953,
     991,1031,1069,1109,1153,1201,1249,1301,1327,1381,1433,1493,1553,1613,1669,
     1733,1801,1873,1951,2029,2099,2179,2251,2333,2423,2503,2593,2693,2797,2903,
     3011,3121,3229,3347,3469,3593,3727,3863,4007,4139,4283,4423,4567,4729,4889,
     5059,5237,5419,5591,5791,5987,6199,6397,6619,6841,7079,7331,7591,7853,8123,
     8389,8669,8951,9241,9547,9859,10181,10513,10861,11213,11587,11971,12347,
     12757,13177,13613,14057,14519,14983,15473,15973,16453,16963,17491,18013,
     18553,19121,19717,20333,20963,21617,22291,22973,23689,24421,25183,25969,
     26777,27611,28463,29347,30259,31193,32159,33091,34061,35059,36083,37139,
     38231,39343,40499,41687,42901,44159,45439,46771,48131,49547,51001,52501,
     54037,55621,57251,58921] 200
  · decide +kernel
  · exact lo
  · omega

end FactorialSquares

-- Credit: @xor2k
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/proofs/oeis-a082871.R1.H2.R1.H1.lean
-- Adapted to use the prime product as a standalone lemma.
/-!
Step oeis-a082871.R1.H2.R1.H1: for x at least 400 the primes in (x/2, x] have product at least 2^(x/2).
Credit: @xor2k
For x at least 300000: Chebyshev's argument with (30k)! k! / ((15k)! (10k)! (6k)!), which divides
lcm(1..30k) and is divisible by every prime in (5k, 30k], combined with Stirling bounds.
For 400 to 300000: a kernel-checked ladder of intervals with explicit prime products.
-/

namespace OMA.StepCheb30

def SP : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

def Fl : ℕ := 77292199065995824023208153902258878824166263934455710809030567704432479355775926730329178956150930367858218069907061933662864766699285659981357812398078195686942676233568689644196329360999791260133114254950545987552299242775074862671572593985441201040890792224489021536847930153955159914907780169522810594858493983770863931954181575297671966786130234165070689263502044596479973799812691397910152252557002897686618080987335185829624772693132227011721437092439971523662449551386125013698128948623656975688591266992412477525598181140395806414280149303981455373086877118032771671074506292411890897058881834677893620209813128676908843279153752011749197015051068059729693162548373104991025993492917619704822245653568993499297565173053665110279093566090548922097284116308299748891678472281856596640386151732178045327932148474025248212076645229456891123453376001278378931298611910107251015696570549972285899246777240104274078434990060208940911957377582052091560656794606292290851376587468912960676837972155933157373790385499352547715870174231009932223515035926760346723934085054099082420797142940996490048588775627595497842403361737932800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def sp (n : ℕ) : Bool := (Nat.blt n 548 && SP.any (fun p => Nat.beq p n)) || Nat.beq (Nat.gcd n Fl) 1

def fv (n : ℕ) : ℕ := cond (sp n) n 1

def blk : ℕ → ℕ → ℕ
  | 0, m => fv m
  | d+1, m => blk d m * blk d (m + 2^(d+1))

def tile : ℕ → List ℕ → ℕ
  | _, [] => 1
  | s, d :: ds => blk d s * tile (s + 2^(d+1)) ds

def tend : ℕ → List ℕ → ℕ
  | s, [] => s
  | s, d :: ds => tend (s + 2^(d+1)) ds

def rok (a b s : ℕ) (ds : List ℕ) : Bool :=
  Nat.blt a 300304 && Nat.ble 3 s && Nat.ble (b/2+1) s && Nat.ble (tend s ds) (a+1) &&
    Nat.ble (2^(b/2)) (tile s ds)

def chain : ℕ → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | c, [] => Nat.ble 300000 c
  | c, (a, b, s, ds) :: r => Nat.beq a c && rok a b s ds && chain (b+1) r

def LAD : List (ℕ × ℕ × ℕ × List ℕ) := [(400, 460, 231, [6, 4, 2, 0]), (461, 537, 269, [6, 5]), (538, 620, 311, [6, 5, 4, 1]), (621, 733, 367, [6, 5, 4, 3, 2, 1, 0]), (734, 860, 431, [7, 4, 3]), (861, 1005, 503, [7, 5, 4, 1, 0]), (1006, 1172, 587, [7, 6, 4, 1]), (1173, 1365, 683, [7, 6, 5, 4, 2, 0]), (1366, 1592, 797, [8, 4, 3, 2, 0]), (1593, 1873, 937, [8, 6, 3]), (1874, 2186, 1095, [8, 7, 2, 1]), (2187, 2565, 1283, [8, 7, 6, 2]), (2566, 2996, 1499, [9, 4, 2, 1]), (2997, 3505, 1753, [9, 6, 5, 3, 2, 1]), (3506, 4104, 2053, [9, 7, 6, 4, 2, 1, 0]), (4105, 4823, 2413, [9, 8, 6, 3, 2, 1]), (4824, 5664, 2833, [9, 8, 7, 6, 5, 2]), (5665, 6685, 3343, [10, 7, 3, 0]), (6686, 7844, 3923, [10, 8, 6, 5, 2, 1]), (7845, 9241, 4621, [10, 9, 6, 3, 2]), (9242, 10898, 5451, [10, 9, 8, 6, 5, 3]), (10899, 12825, 6413, [11, 7, 6, 1, 0]), (12826, 15130, 7567, [11, 9, 6, 2, 1]), (15131, 17807, 8905, [11, 10, 5, 3, 0]), (17808, 20956, 10479, [11, 10, 9, 6, 4, 0]), (20957, 24693, 12347, [12, 7, 6, 4, 0]), (24694, 29184, 14593, [12, 9, 8, 7, 5, 4, 3, 1, 0]), (29185, 34439, 17221, [12, 10, 9, 8, 6, 4, 3, 2, 1]), (34440, 40690, 20347, [12, 11, 9, 8, 7, 2, 1, 0]), (40691, 47833, 23917, [13, 7, 6, 1, 0]), (47834, 56400, 28201, [13, 10, 9, 6, 4, 3, 0]), (56401, 66511, 33257, [13, 11, 10, 8, 5, 4, 2]), (66512, 78432, 39217, [13, 12, 10, 8, 6, 4]), (78433, 92557, 46279, [13, 12, 11, 10, 9, 7, 6, 3, 2, 0]), (92558, 109222, 54613, [14, 11, 9, 4, 3, 2, 0]), (109223, 128963, 64483, [14, 12, 10, 9, 8, 6, 5, 1]), (128964, 152204, 76103, [14, 13, 10, 9, 8, 5, 4, 3, 2, 1, 0]), (152205, 179901, 89951, [14, 13, 12, 11, 8, 7, 4, 2, 1, 0]), (179902, 212412, 106207, [15, 11, 10, 9, 8, 7, 6, 5, 4]), (212413, 250857, 125429, [15, 13, 11, 8, 7, 6, 5, 2]), (250858, 296244, 148123, [15, 14, 11, 7, 5, 3]), (296245, 349641, 174821, [15, 14, 13, 11, 10, 8, 5, 3])]

theorem SP_prime : ∀ p ∈ SP, p.Prime := by decide +kernel

theorem Fl_eq : Fl = Nat.factorial 547 := by decide +kernel

theorem chain_ok : chain 400 LAD = true := by decide +kernel

def g (lo hi : ℕ) : ℕ := ∏ p ∈ (Finset.Ioc lo hi).filter Nat.Prime, p

theorem g_pos (lo hi : ℕ) : 1 ≤ g lo hi := by
  unfold g
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Finset.mem_filter.mp hp).2.ne_zero)

theorem g_mul {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) : g lo mid * g mid hi = g lo hi := by
  unfold g
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter]
  exact Finset.prod_Ioc_consecutive _ h1 h2

theorem g_mono {lo hi lo' hi' : ℕ} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : g lo' hi' ≤ g lo hi := by
  unfold g
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_lt.le

theorem sp_prime {n : ℕ} (h : sp n = true) (h2 : 2 ≤ n) (h3 : n < 300304) : n.Prime := by
  unfold sp at h
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨_, h⟩ | h
  · rw [List.any_eq_true] at h
    obtain ⟨p, hp, he⟩ := h
    have : p = n := Nat.eq_of_beq_eq_true he
    exact this ▸ SP_prime p hp
  · have hg : Nat.gcd n Fl = 1 := Nat.eq_of_beq_eq_true h
    by_contra hn
    have hm := Nat.minFac_sq_le_self (by omega) hn
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hlt : Nat.minFac n ≤ 547 := by
      by_contra hc
      have : 548 ^ 2 ≤ Nat.minFac n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have d1 : Nat.minFac n ∣ Fl := Fl_eq ▸ Nat.dvd_factorial hmp.pos hlt
    have d2 : Nat.minFac n ∣ Nat.gcd n Fl := Nat.dvd_gcd (Nat.minFac_dvd n) d1
    rw [hg] at d2
    exact hmp.one_lt.ne' (Nat.dvd_one.mp d2)

theorem fv_le {n : ℕ} (h1 : 1 ≤ n) (h3 : n < 300304) : fv n ≤ g (n-1) (n+1) := by
  unfold fv
  cases hs : sp n
  · exact g_pos _ _
  · simp only [cond_true]
    by_cases h2 : 2 ≤ n
    · have hp := sp_prime hs h2 h3
      unfold g
      apply Finset.single_le_prod' (f := fun p => p)
      · intro p hp'
        exact (Finset.mem_filter.mp hp').2.one_lt.le
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hp⟩
    · have : n = 1 := by omega
      subst this
      exact g_pos _ _

theorem blk_le : ∀ d m : ℕ, 1 ≤ m → m - 1 + 2^(d+1) ≤ 300304 → blk d m ≤ g (m-1) (m-1+2^(d+1)) := by
  intro d
  induction d with
  | zero =>
    intro m h1 h2
    simp only [blk, zero_add, pow_one]
    have := fv_le h1 (by omega)
    rwa [show m - 1 + 2 = m + 1 by omega]
  | succ d ih =>
    intro m h1 h2
    have e : 2^(d+1+1) = 2^(d+1) + 2^(d+1) := by rw [pow_succ]; ring
    have p1 : 1 ≤ 2^(d+1) := Nat.one_le_two_pow
    simp only [blk]
    have a1 := ih m h1 (by omega)
    have a2 := ih (m + 2^(d+1)) (by omega) (by omega)
    rw [show m + 2^(d+1) - 1 = m - 1 + 2^(d+1) by omega] at a2
    calc blk d m * blk d (m + 2^(d+1))
        ≤ g (m-1) (m-1+2^(d+1)) * g (m-1+2^(d+1)) (m-1+2^(d+1)+2^(d+1)) := Nat.mul_le_mul a1 a2
      _ = g (m-1) (m-1+2^(d+1+1)) := by
        rw [g_mul (by omega) (by omega)]
        congr 1
        omega

theorem tend_ge : ∀ (ds : List ℕ) (s : ℕ), s ≤ tend s ds := by
  intro ds
  induction ds with
  | nil => intro s; simp [tend]
  | cons d ds ih =>
    intro s
    simp only [tend]
    have p1 : 1 ≤ 2^(d+1) := Nat.one_le_two_pow
    have := ih (s + 2^(d+1))
    omega

theorem tile_le : ∀ (ds : List ℕ) (s : ℕ), 1 ≤ s → tend s ds ≤ 300304 →
    tile s ds ≤ g (s-1) (tend s ds - 1) := by
  intro ds
  induction ds with
  | nil => intro s _ _; simp only [tile]; exact g_pos _ _
  | cons d ds ih =>
    intro s h1 h2
    simp only [tile, tend] at h2 ⊢
    have p1 : 1 ≤ 2^(d+1) := Nat.one_le_two_pow
    have t1 := tend_ge ds (s + 2^(d+1))
    have a1 := blk_le d s h1 (by omega)
    have a2 := ih (s + 2^(d+1)) (by omega) h2
    calc blk d s * tile (s + 2^(d+1)) ds
        ≤ g (s-1) (s-1+2^(d+1)) * g (s + 2^(d+1) - 1) (tend (s + 2^(d+1)) ds - 1) :=
          Nat.mul_le_mul a1 a2
      _ = g (s-1) (tend (s + 2^(d+1)) ds - 1) := by
        rw [show s + 2^(d+1) - 1 = s - 1 + 2^(d+1) by omega]
        exact g_mul (by omega) (by omega)

theorem chain_spec : ∀ (L : List (ℕ × ℕ × ℕ × List ℕ)) (c : ℕ), chain c L = true →
    ∀ x, c ≤ x → x < 300000 → 2^(x/2) ≤ g (x/2) x := by
  intro L
  induction L with
  | nil =>
    intro c h x hx1 hx2
    simp only [chain] at h
    have := Nat.le_of_ble_eq_true h
    omega
  | cons r L ih =>
    obtain ⟨a, b, s, ds⟩ := r
    intro c h x hx1 hx2
    simp only [chain, rok, Bool.and_eq_true] at h
    obtain ⟨⟨hac, ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩⟩, hr⟩ := h
    have hac' : a = c := Nat.eq_of_beq_eq_true hac
    have r1' : a + 1 ≤ 300304 := Nat.le_of_ble_eq_true r1
    have r2' : 3 ≤ s := Nat.le_of_ble_eq_true r2
    have r3' : b/2+1 ≤ s := Nat.le_of_ble_eq_true r3
    have r4' : tend s ds ≤ a+1 := Nat.le_of_ble_eq_true r4
    have r5' : 2^(b/2) ≤ tile s ds := Nat.le_of_ble_eq_true r5
    by_cases hxb : x ≤ b
    · have t := tile_le ds s (by omega) (by omega)
      have m := g_mono (lo := x/2) (hi := x) (lo' := s-1) (hi' := tend s ds - 1) (by omega) (by omega)
      have pw : 2^(x/2) ≤ 2^(b/2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact ih (b+1) hr x (by omega) hx2

theorem finite_range (x : ℕ) (h1 : 400 ≤ x) (h2 : x < 300000) : 2^(x/2) ≤ g (x/2) x :=
  chain_spec LAD 400 chain_ok x h1 h2

def A (k : ℕ) : ℕ := (30*k).factorial * k.factorial
def B (k : ℕ) : ℕ := (15*k).factorial * (10*k).factorial * (6*k).factorial
def N (k : ℕ) : ℕ := A k / B k

theorem A_ne (k : ℕ) : A k ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
theorem B_ne (k : ℕ) : B k ≠ 0 :=
  Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)

theorem divr (c d k q : ℕ) (hd : 0 < d) (h : c * d = 30) : c*k/q = 30*k/q/d := by
  rw [Nat.div_div_eq_div_mul, ← h, show c * d * k = d * (c * k) by ring,
    show q * d = d * q by ring, Nat.mul_div_mul_left _ _ hd]

theorem fac_eq {p : ℕ} (hp : p.Prime) (k c : ℕ) (hc : c ≤ 30) :
    (c*k).factorial.factorization p = ∑ i ∈ Finset.Ico 1 (Nat.log p (30*k) + 1), c*k / p^i :=
  Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.mul_le_mul_right k hc)))

theorem vA {p : ℕ} (hp : p.Prime) (k : ℕ) : (A k).factorization p =
    ∑ i ∈ Finset.Ico 1 (Nat.log p (30*k) + 1), (30*k/p^i + 30*k/p^i/30) := by
  unfold A
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply,
    fac_eq hp k 30 le_rfl, show k.factorial = (1*k).factorial by rw [one_mul], fac_eq hp k 1 (by norm_num),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [divr 1 30 k _ (by norm_num) (by norm_num)]

theorem vB {p : ℕ} (hp : p.Prime) (k : ℕ) : (B k).factorization p =
    ∑ i ∈ Finset.Ico 1 (Nat.log p (30*k) + 1), (30*k/p^i/2 + 30*k/p^i/3 + 30*k/p^i/5) := by
  unfold B
  rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply,
    fac_eq hp k 15 (by norm_num), fac_eq hp k 10 (by norm_num), fac_eq hp k 6 (by norm_num),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [divr 15 2 k _ (by norm_num) (by norm_num), divr 10 3 k _ (by norm_num) (by norm_num),
    divr 6 5 k _ (by norm_num) (by norm_num)]

theorem vB_le_vA {p : ℕ} (hp : p.Prime) (k : ℕ) : (B k).factorization p ≤ (A k).factorization p := by
  rw [vA hp, vB hp]
  exact Finset.sum_le_sum fun i _ => by omega

theorem vA_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (A k).factorization p ≤ (B k).factorization p + Nat.log p (30*k) := by
  rw [vA hp, vB hp]
  calc _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p (30*k) + 1), (30*k/p^i/2 + 30*k/p^i/3 + 30*k/p^i/5 + 1) :=
        Finset.sum_le_sum fun i _ => by omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem B_dvd_A (k : ℕ) : B k ∣ A k :=
  (Nat.factorization_prime_le_iff_dvd (B_ne k) (A_ne k)).mp fun _ hp => vB_le_vA hp k

theorem N_ne (k : ℕ) : N k ≠ 0 := by
  unfold N
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (A_ne k)) (B_dvd_A k))
    (Nat.pos_of_ne_zero (B_ne k))).ne'

theorem vN {p : ℕ} (k : ℕ) : (N k).factorization p = (A k).factorization p - (B k).factorization p := by
  unfold N
  rw [Nat.factorization_div (B_dvd_A k)]
  rfl

theorem N_dvd_lcm (k : ℕ) : N k ∣ Nat.lcmUpto (30*k) := by
  refine (Nat.factorization_prime_le_iff_dvd (N_ne k) (Nat.lcmUpto_ne_zero _)).mp fun p hp => ?_
  rw [vN, Nat.factorization_lcmUpto _ hp]
  have := vA_le hp k
  omega

theorem vN_pos {p k : ℕ} (hp : p.Prime) (h1 : 5*k < p) (h2 : p ≤ 30*k) : 1 ≤ (N k).factorization p := by
  rw [vN]
  have hlog : 1 ≤ Nat.log p (30*k) := Nat.le_log_of_pow_le hp.one_lt (by simpa using h2)
  have key : (B k).factorization p < (A k).factorization p := by
    rw [vA hp, vB hp]
    apply Finset.sum_lt_sum
    · intro i _; omega
    · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      rw [pow_one]
      have t1 : 1 ≤ 30*k/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have t2 : 30*k/p ≤ 5 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))
      omega
  omega

theorem g_dvd_N {k : ℕ} : g (5*k) (30*k) ∣ N k := by
  unfold g
  apply Finset.prod_primes_dvd
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.prime
  · intro a ha
    obtain ⟨hm, hpa⟩ := Finset.mem_filter.mp ha
    have hm' := Finset.mem_Ioc.mp hm
    exact (hpa.dvd_iff_one_le_factorization (N_ne k)).mpr (vN_pos hpa hm'.1 hm'.2)

theorem theta_nat (n : ℕ) :
    Chebyshev.theta n = ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log p := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]

theorem log_g0 (n : ℕ) : Real.log (g 0 n) = Chebyshev.theta n := by
  rw [theta_nat]
  unfold g
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

theorem log_g {lo hi : ℕ} (h : lo ≤ hi) :
    Real.log (g lo hi) = Chebyshev.theta hi - Chebyshev.theta lo := by
  have e := g_mul (Nat.zero_le lo) h
  rw [← log_g0, ← log_g0, ← e, Nat.cast_mul, Real.log_mul]
  · ring
  · exact_mod_cast (Nat.one_le_iff_ne_zero.mp (g_pos 0 lo))
  · exact_mod_cast (Nat.one_le_iff_ne_zero.mp (g_pos lo hi))

theorem lf_lo {n : ℕ} (hn : n ≠ 0) :
    (n:ℝ) * Real.log n - n + Real.log n / 2 ≤ Real.log n.factorial := by
  have h := Stirling.le_log_factorial_stirling hn
  have : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have : (1:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have := Real.log_nonneg this
    linarith
  linarith

theorem lf_hi {n : ℕ} (hn : n ≠ 0) :
    Real.log n.factorial ≤ (n:ℝ) * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (m+1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at h1
  have hpos := Stirling.stirlingSeq'_pos m
  have h2 := Real.log_le_log hpos h1
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h2
  have hm : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  rw [Real.log_mul (by norm_num) hm.ne', Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
  push_cast at h2 ⊢
  nlinarith

theorem logN_eq (k : ℕ) : Real.log (N k) = Real.log (30*k).factorial + Real.log k.factorial
    - Real.log (15*k).factorial - Real.log (10*k).factorial - Real.log (6*k).factorial := by
  have e : (N k : ℝ) * (B k : ℝ) = (A k : ℝ) := by
    unfold N; exact_mod_cast Nat.div_mul_cancel (B_dvd_A k)
  have hN : (N k : ℝ) ≠ 0 := by exact_mod_cast N_ne k
  have hB : (B k : ℝ) ≠ 0 := by exact_mod_cast B_ne k
  have l := congrArg Real.log e
  rw [Real.log_mul hN hB] at l
  unfold A B at l
  push_cast at l
  have f1 : ((30*k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f3 : ((15*k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f4 : ((10*k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f5 : ((6*k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [Real.log_mul f1 f2, Real.log_mul (mul_ne_zero f3 f4) f5, Real.log_mul f3 f4] at l
  linarith

noncomputable def Lc : ℝ := 30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6

theorem logck (c k : ℕ) (hc : c ≠ 0) (hk : k ≠ 0) :
    Real.log ((c*k : ℕ) : ℝ) = Real.log c + Real.log k := by
  push_cast
  exact Real.log_mul (by exact_mod_cast hc) (by exact_mod_cast hk)

theorem lo_c (c k : ℕ) (hc : c ≠ 0) (hk : k ≠ 0) :
    (c:ℝ) * k * (Real.log c + Real.log k) - c * k + (Real.log c + Real.log k) / 2
      ≤ Real.log (c*k).factorial := by
  have h := lf_lo (Nat.mul_ne_zero hc hk)
  rw [logck c k hc hk] at h
  push_cast at h
  linarith

theorem hi_c (c k : ℕ) (hc : c ≠ 0) (hk : k ≠ 0) :
    Real.log (c*k).factorial ≤
      (c:ℝ) * k * (Real.log c + Real.log k) - c * k + (Real.log c + Real.log k) / 2 + 1 := by
  have h := lf_hi (Nat.mul_ne_zero hc hk)
  rw [logck c k hc hk] at h
  push_cast at h
  linarith

theorem logN_lo {k : ℕ} (hk : k ≠ 0) :
    k * Lc - Real.log 30 / 2 - Real.log k / 2 - 3 ≤ Real.log (N k) := by
  rw [logN_eq]
  have a1 := lo_c 30 k (by norm_num) hk
  have a2 := lf_lo hk
  have b1 := hi_c 15 k (by norm_num) hk
  have b2 := hi_c 10 k (by norm_num) hk
  have b3 := hi_c 6 k (by norm_num) hk
  have e1 : Real.log 30 = Real.log 2 + Real.log 15 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e2 : Real.log 15 + Real.log 10 + Real.log 6 = Real.log 30 + Real.log 30 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold Lc
  push_cast at a1 b1 b2 b3
  nlinarith

theorem logN_hi {k : ℕ} (hk : k ≠ 0) : Real.log (N k) ≤ k * Lc + 2 := by
  rw [logN_eq]
  have a1 := hi_c 30 k (by norm_num) hk
  have a2 := lf_hi hk
  have b1 := lo_c 15 k (by norm_num) hk
  have b2 := lo_c 10 k (by norm_num) hk
  have b3 := lo_c 6 k (by norm_num) hk
  have e2 : Real.log 15 + Real.log 10 + Real.log 6 = Real.log 30 + Real.log 30 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l30 : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  have lk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  unfold Lc
  push_cast at a1 b1 b2 b3
  nlinarith

theorem theta_up {k : ℕ} (hk : k ≠ 0) :
    Chebyshev.theta (30*k : ℕ) ≤ Chebyshev.theta (5*k : ℕ) + k * Lc + 2 := by
  have h1 : g (5*k) (30*k) ≤ N k := Nat.le_of_dvd (Nat.pos_of_ne_zero (N_ne k)) g_dvd_N
  have h2 : Real.log (g (5*k) (30*k)) ≤ Real.log (N k) :=
    Real.log_le_log (by exact_mod_cast g_pos _ _) (by exact_mod_cast h1)
  rw [log_g (by omega)] at h2
  have := logN_hi hk
  linarith

theorem psi_lo (k : ℕ) : Real.log (N k) ≤ Chebyshev.psi (30*k : ℕ) := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (N_ne k))
    (by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) (N_dvd_lcm k))

theorem Lc_eq : Lc = 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold Lc
  rw [h30, h15, h10, h6]
  ring

theorem Lc_lo : 27.637 ≤ Lc := by
  rw [Lc_eq]
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_three_gt_d9
  have l5 : 65 * Real.log 2 ≤ 28 * Real.log 5 := by
    have := Real.log_le_log (by norm_num) (show (2:ℝ)^65 ≤ 5^28 by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  linarith

theorem root_le (X : ℝ) (hX : 300000 ≤ X) :
    X ^ (3⁻¹ : ℝ) ≤ X ^ (2⁻¹ : ℝ) / 7 ∧ X ^ (5⁻¹ : ℝ) ≤ X ^ (2⁻¹ : ℝ) / 30 := by
  have h0 : 0 ≤ X := by linarith
  have s2 : (X ^ (2⁻¹ : ℝ)) ^ 2 = X := by exact_mod_cast Real.rpow_inv_natCast_pow h0 (n := 2) (by norm_num)
  have s3 : (X ^ (3⁻¹ : ℝ)) ^ 3 = X := by exact_mod_cast Real.rpow_inv_natCast_pow h0 (n := 3) (by norm_num)
  have s5 : (X ^ (5⁻¹ : ℝ)) ^ 5 = X := by exact_mod_cast Real.rpow_inv_natCast_pow h0 (n := 5) (by norm_num)
  have p2 : 0 ≤ X ^ (2⁻¹ : ℝ) := Real.rpow_nonneg h0 _
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity)
    have e1 : (X ^ (3⁻¹ : ℝ)) ^ 6 = X ^ 2 := by
      rw [show (X ^ (3⁻¹ : ℝ)) ^ 6 = ((X ^ (3⁻¹ : ℝ)) ^ 3) ^ 2 by ring, s3]
    have e2 : (X ^ (2⁻¹ : ℝ) / 7) ^ 6 = X ^ 3 / 117649 := by
      rw [show (X ^ (2⁻¹ : ℝ) / 7) ^ 6 = ((X ^ (2⁻¹ : ℝ)) ^ 2) ^ 3 / 117649 by ring, s2]
    rw [e1, e2]
    have : X ^ 2 * 117649 ≤ X ^ 2 * X := by nlinarith
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  · apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
    have e1 : (X ^ (5⁻¹ : ℝ)) ^ 10 = X ^ 2 := by
      rw [show (X ^ (5⁻¹ : ℝ)) ^ 10 = ((X ^ (5⁻¹ : ℝ)) ^ 5) ^ 2 by ring, s5]
    have e2 : (X ^ (2⁻¹ : ℝ) / 30) ^ 10 = X ^ 5 / 590490000000000 := by
      rw [show (X ^ (2⁻¹ : ℝ) / 30) ^ 10 = ((X ^ (2⁻¹ : ℝ)) ^ 2) ^ 5 / 590490000000000 by ring, s2]
    rw [e1, e2, le_div_iff₀ (by norm_num)]
    have h3 : 590490000000000 ≤ X ^ 3 := by nlinarith
    have : X ^ 2 * 590490000000000 ≤ X ^ 2 * X ^ 3 := by
      apply mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith

theorem theta_big (x : ℕ) (hx : 300000 ≤ x) :
    (x/2 : ℕ) * Real.log 2 ≤ Chebyshev.theta x - Chebyshev.theta (x/2 : ℕ) := by
  set n := x / 30 with hn
  set h := x / 2 with hh
  set m1 := h / 30 + 1 with hm1
  set m2 := m1 / 6 + 1 with hm2
  set m3 := m2 / 6 + 1 with hm3
  have n1 : n ≠ 0 := by omega
  have u0 : Chebyshev.theta h ≤ Chebyshev.theta (30*m1 : ℕ) :=
    Chebyshev.theta_mono (by exact_mod_cast (show h ≤ 30*m1 by omega))
  have u1 := theta_up (k := m1) (by omega)
  have u2 : Chebyshev.theta (5*m1 : ℕ) ≤ Chebyshev.theta (30*m2 : ℕ) :=
    Chebyshev.theta_mono (by exact_mod_cast (show 5*m1 ≤ 30*m2 by omega))
  have u3 := theta_up (k := m2) (by omega)
  have u4 : Chebyshev.theta (5*m2 : ℕ) ≤ Chebyshev.theta (30*m3 : ℕ) :=
    Chebyshev.theta_mono (by exact_mod_cast (show 5*m2 ≤ 30*m3 by omega))
  have u5 := theta_up (k := m3) (by omega)
  have u6 := Chebyshev.theta_le_log4_mul_x (x := ((5*m3 : ℕ) : ℝ)) (by positivity)
  have l0 : Chebyshev.theta (30*n : ℕ) ≤ Chebyshev.theta x :=
    Chebyshev.theta_mono (by exact_mod_cast (show 30*n ≤ x by omega))
  have l1 := psi_lo n
  have l2 := logN_lo n1
  have hX0 : (300000:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hyX : ((30*n : ℕ) : ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 30*n ≤ x by omega)
  have hy0 : 0 ≤ ((30*n : ℕ) : ℝ) := by positivity
  have l3 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi ((30*n : ℕ) : ℝ)
  have q2 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hy0 (2⁻¹ : ℝ))
  have q3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hy0 (3⁻¹ : ℝ))
  have q5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hy0 (5⁻¹ : ℝ))
  have r2 : ((30*n : ℕ) : ℝ) ^ (2⁻¹ : ℝ) ≤ (x:ℝ) ^ (2⁻¹ : ℝ) := Real.rpow_le_rpow hy0 hyX (by norm_num)
  have r3 : ((30*n : ℕ) : ℝ) ^ (3⁻¹ : ℝ) ≤ (x:ℝ) ^ (3⁻¹ : ℝ) := Real.rpow_le_rpow hy0 hyX (by norm_num)
  have r5 : ((30*n : ℕ) : ℝ) ^ (5⁻¹ : ℝ) ≤ (x:ℝ) ^ (5⁻¹ : ℝ) := Real.rpow_le_rpow hy0 hyX (by norm_num)
  obtain ⟨r3', r5'⟩ := root_le (x:ℝ) hX0
  have s0 : 0 ≤ (x:ℝ) ^ (2⁻¹ : ℝ) := Real.rpow_nonneg (by linarith) _
  have s2 : ((x:ℝ) ^ (2⁻¹ : ℝ)) ^ 2 = (x:ℝ) := by
    exact_mod_cast Real.rpow_inv_natCast_pow (by linarith : (0:ℝ) ≤ (x:ℝ)) (n := 2) (by norm_num)
  set s := (x:ℝ) ^ (2⁻¹ : ℝ) with hs
  have s547 : 547 ≤ s := by nlinarith
  have lt2 := Real.log_two_lt_d9
  have gt2 := Real.log_two_gt_d9
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have log30 : Real.log 30 ≤ 5 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (show (30:ℝ) ≤ 2^5 by norm_num)
    rw [Real.log_pow] at this
    exact_mod_cast this
  have hC : Real.log 4 + 4 ≤ 5.3863 := by linarith
  have ln1 : Real.log (n:ℝ) ≤ Real.log (x:ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero n1) (by exact_mod_cast (show n ≤ x by omega))
  have ln2 : Real.log (x:ℝ) = 2 * Real.log s := by rw [← s2, Real.log_pow]; norm_num
  have ln3 : Real.log (s / 64) ≤ s / 64 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have ln4 : Real.log (s / 64) = Real.log s - 6 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have E : Chebyshev.psi ((30*n : ℕ) : ℝ) - Chebyshev.theta ((30*n : ℕ) : ℝ) ≤ 5.3863 * (s + s/7 + s/30) := by
    have a2 : (Real.log 4 + 4) * ((30*n : ℕ) : ℝ) ^ (2⁻¹ : ℝ) ≤ 5.3863 * s :=
      mul_le_mul hC r2 (Real.rpow_nonneg hy0 _) (by norm_num)
    have a3 : (Real.log 4 + 4) * ((30*n : ℕ) : ℝ) ^ (3⁻¹ : ℝ) ≤ 5.3863 * (s/7) :=
      mul_le_mul hC (r3.trans r3') (Real.rpow_nonneg hy0 _) (by norm_num)
    have a5 : (Real.log 4 + 4) * ((30*n : ℕ) : ℝ) ^ (5⁻¹ : ℝ) ≤ 5.3863 * (s/30) :=
      mul_le_mul hC (r5.trans r5') (Real.rpow_nonneg hy0 _) (by norm_num)
    linarith
  have i1 : (x:ℝ) ≤ 30 * (n:ℝ) + 29 := by exact_mod_cast (show x ≤ 30*n + 29 by omega)
  have i2 : 60 * (m1:ℝ) ≤ (x:ℝ) + 60 := by exact_mod_cast (show 60*m1 ≤ x + 60 by omega)
  have i3 : 6 * (m2:ℝ) ≤ m1 + 6 := by exact_mod_cast (show 6*m2 ≤ m1 + 6 by omega)
  have i4 : 6 * (m3:ℝ) ≤ m2 + 6 := by exact_mod_cast (show 6*m3 ≤ m2 + 6 by omega)
  have i5 : 2 * (h:ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 2*h ≤ x by omega)
  have hL := Lc_lo
  have D : 29 * (x:ℝ) / 2160 - 4.34 ≤ (n:ℝ) - m1 - m2 - m3 := by linarith
  have DL : (29 * (x:ℝ) / 2160 - 4.34) * 27.637 ≤ ((n:ℝ) - m1 - m2 - m3) * Lc :=
    mul_le_mul D hL (by norm_num) (by linarith)
  have M3 : (m3:ℝ) * Real.log 2 ≤ ((x:ℝ) / 2160 + 2) * 0.6931471808 :=
    mul_le_mul (by linarith) lt2.le (by linarith) (by positivity)
  have H : (h:ℝ) * Real.log 2 ≤ ((x:ℝ) / 2) * 0.6931471808 :=
    mul_le_mul (by linarith) lt2.le (by linarith) (by positivity)
  have T : Chebyshev.theta (30*n : ℕ) ≥ (n:ℝ) * Lc - Real.log 30 / 2 - Real.log n / 2 - 3
      - 5.3863 * (s + s/7 + s/30) := by linarith
  have U : Chebyshev.theta h ≤ ((m1:ℝ) + m2 + m3) * Lc + 6 + 10 * (m3 * Real.log 2) := by
    push_cast at u0 u1 u2 u3 u4 u5 u6
    rw [log4] at u6
    linarith
  have F : (x:ℝ) = s * s := by rw [← s2]; ring
  have Q : 547 * s ≤ (x:ℝ) := by rw [F]; exact mul_le_mul_of_nonneg_right s547 s0
  linarith

theorem big_range (x : ℕ) (hx : 300000 ≤ x) : 2^(x/2) ≤ g (x/2) x := by
  have t := theta_big x hx
  rw [← log_g (by omega), ← Real.log_pow] at t
  have := (Real.log_le_log_iff (by positivity) (by exact_mod_cast g_pos _ _)).mp t
  exact_mod_cast this
end OMA.StepCheb30

theorem FactorialSquares.prime_product (x : ℕ) (hx : 400 ≤ x) :
    2 ^ (x/2) ≤ ∏ p ∈ (Finset.Ioc (x/2) x).filter Nat.Prime, p := by
  by_cases h : x < 300000
  · exact OMA.StepCheb30.finite_range x hx h
  · exact OMA.StepCheb30.big_range x (by omega)

namespace FactorialSquares

/-- The primes p in (x/2,x] must all divide the second factor. -/
lemma primes_dvd {x Q : ℕ} (sq : IsSquare (x.factorial * (1+Q))) :
    (∏ p ∈ (Finset.Ioc (x/2) x).filter Nat.Prime, p) ∣ 1+Q := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
    apply must_divide _ sq
    rw [once_dvd hp' hu (by omega)]
    exact odd_one

lemma required {x Q : ℕ} (hx : 400 ≤ x) (sq : IsSquare (x.factorial * (1+Q))) :
    2^(x/2) ≤ 1+Q :=
  le_trans (prime_product x hx) (Nat.le_of_dvd (by omega) (primes_dvd sq))

lemma factor {x y a : ℕ} (h : x ≤ y) (sq : IsSquare (x.factorial+a*y.factorial)) :
    IsSquare (x.factorial * (1+a*(x+1).ascFactorial (y-x))) := by
  have fac : x.factorial * (x+1).ascFactorial (y-x) = y.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le h]
  rwa [mul_add,mul_one,mul_left_comm _ a,fac]

/-- Every natural coefficient up to the stated exponential bound is excluded. -/
theorem weighted (x y a : ℕ) (hx : 115200 ≤ x) (h : x ≤ y) (ha : a ≤ 2^(x/4)) :
    ¬ IsSquare (x.factorial+a*y.factorial) := by
  by_cases hl : x + 2 * (x/2).sqrt ≤ y
  · exact long_gap x y a hx hl
  intro sq
  exact (short_bound x y a hx h (by omega) ha).not_ge
    (required (by omega) (factor h sq))

lemma no_large {x y : ℕ} (hx : 11 ≤ x) (h : x ≤ y) :
    ¬ IsSquare (x.factorial+y.factorial) := by
  by_cases hg : 115200 ≤ x
  · simpa only [one_mul] using weighted x y 1 hg h (Nat.one_le_iff_ne_zero.mpr (by positivity))
  intro sq
  have hs : IsSquare (x.factorial * (1+(x+1).ascFactorial (y-x))) := by
    rw [mul_add, mul_one, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le h]
    exact sq
  by_cases he : x < 400
  · obtain ⟨p,hp,lo,hi,fail⟩ :=
      finite_part hx he h (bertrand_bound (by omega) h sq)
    apply fail
    apply must_divide _ hs
    rw [once_dvd hp lo hi]
    exact odd_one
  have he' : 400 ≤ x := by omega
  obtain ⟨p,hp,lo,hi,hb⟩ := initial he' (by omega)
  have hy := not_large hp lo hi h sq
  have hl := asc_mono x (show y-x ≤ 2*p-1-x by omega)
  exact hb.not_ge ((required he' hs).trans (Nat.add_le_add_left hl _))

/-- The entire interior, independent of the boundary theorem on factorials plus one. -/
theorem interior (x y : ℕ) (lo : 2 ≤ x) (hi : x ≤ y) :
    IsSquare (x.factorial+y.factorial) ↔ (x=2 ∧ y=2) ∨ (x=4 ∧ y=5) := by
  constructor
  · intro sq
    by_cases h : x ≤ 10
    · exact small lo h hi sq
    · exact (no_large (by omega) hi sq).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

end FactorialSquares

#print axioms FactorialSquares.large_prime
#print axioms FactorialSquares.long_gap
#print axioms FactorialSquares.weighted
#print axioms FactorialSquares.interior
