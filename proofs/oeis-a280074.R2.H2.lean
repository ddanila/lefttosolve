import OMAReductions.R_oeis_a280074_R2
import Mathlib

/-!
OEIS A280074. Credit: @ddanila.

For p^8 dividing t+d and q^8 dividing t, the residue of t+d modulo
m = p^8 q^8 is w*d, where w is zero modulo p^8 and one modulo q^8.
The Euclidean recursion only proposes w. Both congruences are checked.
For each gap in 1..7 we scan the residue plus at most 131 further
multiples of m. Each candidate must be far from a multiple of 256
or far from multiples of every permitted third prime's eighth power.
-/

namespace Eight
private def inv (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, x, y, b, c =>
    if y = 0 then b
    else inv m fuel y (x%y) c ((b + m - ((x/y)*c)%m)%m)
private def ps : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def far (x m : ℕ) : Bool := decide (7 < x%m ∧ x%m + 7 < m)

private def scan (p q m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, x =>
    if 15629706728408103441375 < x then true else
    (far x 256 || ps.all fun r => r == p || r == q || far x (r^8)) &&
      scan p q m fuel (x+m)

private def test (p q : ℕ) : Bool :=
  if p = q ∨ p < 17 ∨ q < 17 then true else
  let a := p^8
  let b := q^8
  let w := a * inv b 128 b a 0 1
  w % a == 0 && w % b == 1 &&
  [1,2,3,4,5,6,7].all fun d => scan p q (a*b) 132 ((w*d)%(a*b))

set_option maxHeartbeats 4000000 in
private theorem first_half :
    ((ps.take 45).all fun p => ps.all fun q => test p q) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem second_half :
    ((ps.drop 45).all fun p => ps.all fun q => test p q) = true := by decide +kernel

private theorem all_ok : (ps.all fun p => ps.all fun q => test p q) = true := by
  have h : ((ps.take 45 ++ ps.drop 45).all fun p => ps.all fun q => test p q) = true := by
    rw [List.all_append, first_half, second_half]
    rfl
  rwa [List.take_append_drop] at h

private theorem listed {p : ℕ} (h : p.Prime) (lb : 5 ≤ p) (ub : p ≤ 500) : p ∈ ps := by
  have check : ((List.range 501).filter fun n => decide (5 ≤ n ∧ n.Prime)) = ps := by
    decide +kernel
  rw [← check]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨lb, h⟩⟩

private theorem scan_ok {p q r m : ℕ} (hr : r ∈ ps) (rp : r ≠ p) (rq : r ≠ q)
    (j f x : ℕ) (lt : j < f) (hi : x+m*j ≤ 15629706728408103441375)
    (h : scan p q m f x = true) :
    far (x+m*j) 256 = true ∨ far (x+m*j) (r^8) = true := by
  induction j generalizing f x with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      simp only [mul_zero, add_zero] at hi ⊢
      rw [scan, if_neg hi.not_gt, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.1 with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [rp,rq] using List.all_eq_true.mp h r hr)
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      have eq : x+m*(j+1) = x+m+m*j := by ring
      rw [eq] at hi ⊢
      rw [scan, if_neg (by omega), Bool.and_eq_true] at h
      exact ih f (x+m) (by omega) hi h.2

theorem checked :
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → r ≠ p → r ≠ q →
    17 ≤ p → 17 ≤ q → 5 ≤ r → p ≤ 500 → q ≤ 500 → r ≤ 500 →
  ∀ t d : ℕ, 1 ≤ d → d ≤ 7 → t+d ≤ 15629706728408103441375 →
    p^8 ∣ t+d → q^8 ∣ t →
    (7 < (t+d)%256 ∧ (t+d)%256 + 7 < 256) ∨
    (7 < (t+d)%(r^8) ∧ (t+d)%(r^8) + 7 < r^8) := by
  intro p q r hp hq hr ne rp rq pl ql rl pu qu ru t d dl du hi ha hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_ok p (listed hp (by omega) pu)) q (listed hq (by omega) qu)
  rw [test, if_neg (by omega)] at h
  simp only [beq_iff_eq, Bool.and_eq_true] at h
  let w := p^8 * inv (q^8) 128 (q^8) (p^8) 0 1
  have a : w ≡ 0 [MOD p^8] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have b : w ≡ 1 [MOD q^8] := by
    change w % q^8 = 1 % q^8
    rw [Nat.mod_eq_of_lt (one_lt_pow₀ hq.one_lt (by decide : 8 ≠ 0))]
    exact h.1.2
  have rel : w*d ≡ t+d [MOD p^8*q^8] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (((Nat.coprime_primes hp hq).mpr ne).pow 8 8)).mp
    constructor
    · simpa only [zero_mul] using (a.mul_right d).trans (by
        rw [zero_mul]; exact (Nat.modEq_zero_iff_dvd.mpr ha).symm)
    · have h1 := b.mul_right d
      have h2 := (Nat.modEq_zero_iff_dvd.mpr hb).add_right d
      rw [one_mul] at h1
      rw [zero_add] at h2
      exact h1.trans h2.symm
  have big : 323 ≤ p*q := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have hg : 19 ≤ q := by
        by_contra! hle
        have : q = 18 := by omega
        subst q; revert hq; decide
      exact Nat.mul_le_mul pl hg
    · have hg : 19 ≤ p := by
        by_contra! hle
        have : p = 18 := by omega
        subst p; revert hp; decide
      exact Nat.mul_le_mul hg ql
  let m := p^8*q^8
  have large : 323^8 ≤ m := by unfold m; rw [← mul_pow]; exact Nat.pow_le_pow_left big 8
  have low : (t+d)/m < 132 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
    omega
  have hd : d ∈ [1,2,3,4,5,6,7] := by simp; omega
  have out := List.all_eq_true.mp h.2 d hd
  have eq : w*d % m + m*((t+d)/m) = t+d := by
    rw [show w*d % m = (t+d)%m from rel, Nat.mod_add_div]
  have pass := scan_ok (m := m) (listed hr rl ru) rp rq ((t+d)/m) 132 (w*d%m) low (by rw [eq]; exact hi) out
  rw [eq] at pass
  simpa only [far, decide_eq_true_eq] using pass

end Eight

theorem OMA.solution : OMA.R_oeis_a280074_R2.H2 := Eight.checked
