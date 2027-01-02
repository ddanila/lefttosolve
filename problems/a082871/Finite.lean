import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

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
