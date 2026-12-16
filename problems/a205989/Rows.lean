import Parity
import Windows

namespace ShortCover.Parity

structure Row where
  factors : List ℕ
  b : ℕ
  y : ℕ
  h : ℕ
  choices : List (List ℕ)

def mask : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if p = 2 ∨ p = 5 then 1 else 2^p) ^^^ mask ps

def Row.bits (r : Row) : List ℕ :=
  r.choices.map (fun v => mask v ^^^ mask r.factors)

def Row.valid (e L K : ℕ) (r : Row) : Bool :=
  let t := r.factors.prod
  let u := t*r.b-r.h
  decide (t ∣ 3000 ∧ (r.b+1)*t ≤ 1000 ∧ r.y < t ∧ (0 < r.y ∨ 0 < r.b) ∧
    r.h < t ∧ t ∣ r.h + r.y*e*1000 ∧ r.h ≤ t*r.b) &&
  (List.range (4*(r.b+1))).all fun j =>
    let s := r.y + t*j
    decide (L*u < 100*s ∧ 100*s < K*(u+t)) == false ||
      r.choices.any (fun v => v.prod == s)

def verify (e L K : ℕ) (rows : List Row) (proof : Cert) : Bool :=
  rows.all (Row.valid e L K) && check (rows.map Row.bits) [] proof

variable {q : ℕ} (C : ℕ → ℕ)
  (bound : ∀ a, C a < 2) (one : C 1 = 0) (two : C 2 = 1) (five : C 5 = 1)
  (mul : ∀ a b : ℕ, (a*b).Coprime q → C (a*b) = (C a+C b)%2)

include bound one two five mul in
theorem factor (l : List ℕ) (hp : 0 < l.prod) (le : l.prod ≤ 4000) (co : l.prod.Coprime q) :
    eval (fun a => decide (C a = 1)) 4000 (mask l) = decide (C l.prod = 1) := by
  induction l with
  | nil => simp [mask, one]
  | cons p ps ih =>
    rw [List.prod_cons] at hp le co ⊢
    obtain ⟨cp,cs⟩ := Nat.coprime_mul_iff_left.mp co
    have pp := Nat.pos_of_mul_pos_right hp
    have sp := Nat.pos_of_mul_pos_left hp
    have pl : p ≤ 4000 := (Nat.le_mul_of_pos_right _ sp).trans le
    have sl : ps.prod ≤ 4000 := (Nat.le_mul_of_pos_left _ pp).trans le
    rw [mask, linear, ih sp sl cs, mul _ _ co]
    have h : eval (fun a => decide (C a = 1)) 4000
        (if p = 2 ∨ p = 5 then 1 else 2^p) = decide (C p = 1) := by
      split
      · next h => rcases h with rfl|rfl <;> simp [two,five]
      · exact single _ _ _ pp pl
    rw [h]
    have := bound p
    have := bound ps.prod
    rcases (show C p = 0 ∨ C p = 1 by omega) with a|a <;>
      rcases (show C ps.prod = 0 ∨ C ps.prod = 1 by omega) with b|b <;> rw [a,b] <;> decide

include bound one two five mul in
theorem exclude {N e L K : ℕ} (big : 1000 ≤ N) (hn : N ≡ 1000 [MOD 3000])
    (lo : L*N < q*100) (hi : 100*q < K*N) (top : K ≤ 400)
    (cop : Nat.Coprime 3000 q) (qr : q*e ≡ 1 [MOD 3])
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a)
    (hit : ∀ t s i : ℕ, t.Coprime q → s ≡ t*(5*10^i) [MOD q] →
      s.Coprime q ∧ C s = (C t+1)%2)
    (rows : List Row) (proof : Cert) (pass : verify e L K rows proof = true) : False := by
  rw [verify, Bool.and_eq_true, List.all_eq_true] at pass
  refine sound (fun a => decide (C a = 1)) 4000 _ ?_ [] (fun x => rfl) proof pass.2
  intro i
  rw [List.getElem?_map]
  cases h : rows[i]? with
  | none => exact ⟨1,by simp,eval_one _ _⟩
  | some r =>
    have ok := pass.1 r (List.mem_of_getElem? h)
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨dv,room,hy,nz,hh,shift,nonneg⟩,test⟩ := ok
    have ct := cop.of_dvd_left dv
    obtain ⟨s,lb,ub,sy,j,hj⟩ := decimal_window big hn lo hi ct.symm qr dv room hy nz
      hh shift nonneg tail
    obtain ⟨cs,he⟩ := hit _ _ _ ct hj
    have ht : 0 < r.factors.prod := by omega
    have us : s < 4*((r.b+1)*r.factors.prod) := by
      have := Nat.mul_le_mul_right (r.factors.prod*r.b-r.h+r.factors.prod) top
      rw [add_mul,one_mul,mul_comm r.b]
      omega
    have js : s / r.factors.prod < 4*(r.b+1) := by
      rw [Nat.div_lt_iff_lt_mul ht, mul_assoc]
      exact us
    have chk := test _ (List.mem_range.mpr js)
    have es : r.y+r.factors.prod*(s/r.factors.prod) = s := by
      rw [← sy, Nat.mod_add_div]
    simp [es, lb, ub] at chk
    obtain ⟨v,hv,eq⟩ := chk
    refine ⟨mask v ^^^ mask r.factors, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨v,hv,rfl⟩
    have ts : r.factors.prod ≤ 1000 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos r.b)).trans room
    rw [linear, factor C bound one two five mul v (by omega) (by omega) (eq.symm ▸ cs),
      factor C bound one two five mul _ ht (by omega) ct, eq, he]
    have := bound r.factors.prod
    rcases (show C r.factors.prod = 0 ∨ C r.factors.prod = 1 by omega) with a|a <;>
      rw [a] <;> decide

end ShortCover.Parity
