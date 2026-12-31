import OMAReductions.R_oeis_a075127_R1_H2_R1
import Mathlib

/-!
Comparison with @xiaopengu114-lang, A075127.md, 2026-12-25, sections 1–3, 5–6.
Height is a hypothesis, not a Lean theorem about local gains. The small
range is checked on the actual two branches of @lastguru-net's R1.H2.R1.
-/

open Finset
namespace SafeReview

def base (twist : Bool) (p q a : ℕ) :=
  if twist then 2 * (p^(q-1) * a^q) + 1 else 2 * a^q + 1

/-- Bisection fuel is immaterial for soundness. The two final inequalities
give the certificate, independently of the algorithm for choosing z. -/
def bisect (x q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | k+1, l, u =>
    let z := (l+u)/2
    if 2*z^q+1 < x then bisect x q k z u else bisect x q k l z

def excludes (x q : ℕ) : Bool :=
  let z := bisect x q (75/q+2) 0 (2^(75/q+1))
  decide (2*z^q+1 < x ∧ x < 2*(z+1)^q+1)

theorem excludes_sound {x q : ℕ} (h : excludes x q) (y : ℕ) : x ≠ 2*y^q+1 := by
  let z := bisect x q (75/q+2) 0 (2^(75/q+1))
  have hz : 2*z^q+1 < x ∧ x < 2*(z+1)^q+1 := of_decide_eq_true h
  rcases le_or_gt y z with hy|hy
  · have := Nat.pow_le_pow_left hy q
    omega
  · have := Nat.pow_le_pow_left (show z+1 ≤ y from hy) q
    omega

def primes := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

theorem smallPrime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hu : q < 75) :
    q ∈ primes := by
  have h : ∀ i : Fin 75, i.val.Prime → 3 ≤ i.val → i.val ∈ primes := by decide +kernel
  exact h ⟨q,hu⟩ hq hq3

def run (t : Bool) (p q : ℕ) : Bool :=
  (List.range 26).all fun a =>
    let m := base t p q a
    if a == 0 || m >= 32768 then true else
    let x := m^p
    if x >= 2^75 then true else excludes x q

def both (p : ℕ) : Bool :=
  primes.all fun q => run false p q && run true p q

set_option maxHeartbeats 2000000 in
theorem verified : ([5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).all both := by
  decide +kernel


theorem below {p q m a : ℕ} (t : Bool) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hq3 : 3 ≤ q) (ha : 1 ≤ a) (hm : m = base t p q a)
    (lt : m^p < 2^75) (y : ℕ) (hy : 2 ≤ y) : m^p ≠ 2*y^q+1 := by
  intro eq
  have ha3 : 2*a^3+1 ≤ m := by
    have h := Nat.pow_le_pow_right ha hq3
    have h' := Nat.le_mul_of_pos_left (a^q) (show 0 < p^(q-1) by positivity)
    cases t <;> simp only [base, Bool.false_eq_true, if_false, if_true] at hm <;> omega
  have hm3 : 3 ≤ m := by have := Nat.pow_le_pow_left ha 3; norm_num at this; omega
  have pp : p < 48 := by
    by_contra! h
    exact (not_lt.mpr ((show (2:ℕ)^75 ≤ 3^48 by decide).trans
      ((Nat.pow_le_pow_left hm3 48).trans (Nat.pow_le_pow_right (by omega) h)))) lt
  have qq : q < 75 := by
    by_contra! h
    have := (Nat.pow_le_pow_left hy 75).trans (Nat.pow_le_pow_right (by omega) h)
    omega
  have mm : m < 32768 := by
    by_contra! h
    have hu := (Nat.pow_le_pow_left h 5).trans (Nat.pow_le_pow_right (by omega) hp5)
    exact (not_lt.mpr ((show (2:ℕ)^75 ≤ 32768^5 by decide).trans hu)) lt
  have aa : a < 26 := by
    by_contra! h
    have : 26^3 ≤ a^3 := Nat.pow_le_pow_left h _
    omega
  have sp : p ∈ ([5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ) := by
    have h : ∀ i : Fin 48, i.val.Prime → 5 ≤ i.val →
        i.val ∈ ([5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ) := by decide +kernel
    exact h ⟨p,pp⟩ hp hp5
  have h := List.all_eq_true.mp (List.all_eq_true.mp verified p sp) q (smallPrime hq hq3 qq)
  have ht : run t p q := by cases t <;> simp_all only [Bool.and_eq_true]
  have hl := List.all_eq_true.mp ht a (List.mem_range.mpr aa)
  have hn : a ≠ 0 := by omega
  rw [← hm] at hl
  simp [hn, mm.not_ge] at hl
  replace hl := hl.resolve_left (by exact lt.not_ge)
  exact excludes_sound hl y eq

open Real in
/-- Specialization of the cover-X height comparison to A=2y^q, M=m^p=A+1.
The draft uses 13/24 at two, 5/36 at three, and R_X^* < 0.368. -/
def Height : Prop :=
  ∀ m p y q : ℕ, 3 ≤ m → Odd m → 5 ≤ p → 2 ≤ y → 3 ≤ q → m^p = 2*y^q+1 →
    (10009/100000) * log ((m:ℝ)^p - 1) <
      log ((m:ℝ)^p)/12 + 368/1000 + (1/4 + 5/36)*log 3 -
        31891/100000 + (13/24)*log 2

open Real in
theorem cutoff (H : Height) {m p y q : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hp : 5 ≤ p) (hy : 2 ≤ y) (hq : 3 ≤ q) (he : m^p = 2*y^q+1) : m^p < 2^75 := by
  have h := H m p y q hm ho hp hy hq he
  let M := (m:ℝ)^p
  have lo : (243:ℝ) ≤ M := by
    have h := (Nat.pow_le_pow_left hm 5).trans (Nat.pow_le_pow_right (by omega) hp)
    unfold M
    exact_mod_cast (show 243 ≤ m^p from h)
  have hratio : log M - log (M-1) ≤ 1/242 := by
    rw [← log_div (by linarith : M ≠ 0) (by linarith : M-1 ≠ 0)]
    have hu : M / (M-1) ≤ 243/242 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      (by linarith)
    linarith [log_le_sub_one_of_pos (show 0 < M / (M-1) from div_pos (by linarith) (by linarith))]
  have hi : log M < log ((2:ℝ)^75) := by
    unfold M at hratio ⊢
    rw [log_pow (n := 75)]
    simp only [Nat.cast_ofNat]
    linarith [log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
  have hi' := (log_lt_log_iff (by linarith : 0 < M) (by positivity)).mp hi
  unfold M at hi'
  exact_mod_cast hi'

private theorem geom (p m c : ℕ) (h : m = 2*c+1) :
    m^p = 2*c * (∑ i ∈ range p, m^i) + 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      m^(p+1) = m^p * (2*c+1) := by rw [pow_succ, ← h]
      _ = 2*c * m^p + m^p := by ring
      _ = 2*c * m^p + (2*c * (∑ i ∈ range p, m^i) + 1) :=
        congrArg (2*c * m^p + ·) ih
      _ = _ := by rw [sum_range_succ]; ring

open OMA.R_oeis_a075127_R1_H2_R1

theorem plain (H : Height) : H3 := by
  intro p q m a b hp _ hq hoq _ hp5 ha hb _ _ _ hm hg
  have hm3 : 3 ≤ m := by have := Nat.one_le_pow q a ha; omega
  have odd : Odd m := ⟨a^q,hm⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; rw [Nat.odd_iff] at hoq; omega
  have he : m^p = 2*(a*b)^q + 1 := by
    rw [geom p m _ hm,hg,mul_pow,mul_assoc]
  have hy : 2 ≤ a*b := hb.trans (Nat.le_mul_of_pos_left b ha)
  exact below false hp hp5 hq hq3 ha hm (cutoff H hm3 odd hp5 hy hq3 he) _ hy he

theorem twist (H : Height) : H4 := by
  intro p q m a b hp _ hq hoq _ hp5 ha hb _ _ _ hm hg
  have hm3 : 3 ≤ m := by
    have := Nat.mul_le_mul (Nat.one_le_pow (q-1) p hp.pos) (Nat.one_le_pow q a ha)
    omega
  have odd : Odd m := ⟨p^(q-1)*a^q,hm⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; rw [Nat.odd_iff] at hoq; omega
  have he : m^p = 2*(p*(a*b))^q + 1 := by
    have pi : p^(q-1)*p=p^q := by rw [←pow_succ,Nat.sub_add_cancel hq.pos]
    rw [geom p m _ hm,hg,mul_pow,mul_pow,← pi]
    ring
  have hy : 2 ≤ p*(a*b) :=
    (hb.trans (Nat.le_mul_of_pos_left b ha)).trans (Nat.le_mul_of_pos_left _ hp.pos)
  exact below true hp hp5 hq hq3 ha hm (cutoff H hm3 odd hp5 hy hq3 he) _ hy he

theorem sufficient (H : Height) (x : OMA.R_oeis_a075127_R1.H1) (y : H1) (z : H2) :
    type_of% @OMA.S_oeis_a075127.main :=
  OMA.R_oeis_a075127_R1.main x (OMA.R_oeis_a075127_R1_H2_R1.main y z (plain H) (twist H))

#print axioms below
#print axioms cutoff
#print axioms verified
#print axioms plain
#print axioms twist
#print axioms sufficient
end SafeReview
