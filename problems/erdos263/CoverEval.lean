import CoverWord

/-! Natural arithmetic evaluator for the projective modular word test. -/
namespace CoverEval263

def word (p c t i : ℕ) := (4*(t+i)^2+(p-1)+c)%p

def pair (p c t z : ℕ) : ℕ → ℕ
  | 0 => z*p+1
  | i+1 =>
    let w := pair p c t z i
    let u := w/p
    let v := w%p
    ((u*(u+word p c t (i+1)*v))%p)*p + (word p c t i*v^2)%p

def reject (p c t j : ℕ) :=
  word p c t j == 0 && (List.range p).all fun z =>
    let w := pair p c t z j
    (w/p + word p c t (j+1)*(w%p))%p != 0

open CoverWord263
variable {p c t j : ℕ}

lemma pack (h : 1 < p) (z i : ℕ) :
    run (fun i => (word p c t i : ZMod p)) z i =
      ((↑(pair p c t z i / p):ZMod p),↑(pair p c t z i % p)) := by
  have hp : 0 < p := by omega
  have div (a b : ℕ) (l : b < p) : (a*p+b)/p = a := by
    rw [mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt l,zero_add]
  induction i with
  | zero =>
    simp only [run,pair,div _ _ h,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,
      ZMod.natCast_self,mul_zero,Nat.cast_one,zero_add]
  | succ i ih =>
    rw [run,ih,pair]
    simp only [div _ _ (Nat.mod_lt _ hp),ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,ZMod.natCast_self,mul_zero,zero_add]

theorem sound [NeZero p] (h : 1 < p) (bad : reject p c t j) :
    rejects (fun i => (word p c t i : ZMod p)) j := by
  simp only [reject,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at bad
  simp only [rejects,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne]
  refine ⟨by rw [bad.1,Nat.cast_zero],fun z hz => ?_⟩
  rw [pack h]
  have e := bad.2 z hz
  intro eq
  apply e
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  simpa only [ZMod.natCast_mod] using eq

def marked (mask c : ℕ) := (mask >>> c) % 2 == 1

def valid (p mask : ℕ) := 1 < p ∧ ∀ c < p, marked mask c → ∃ t j, reject p c t j

def check (p mask codes : ℕ) :=
  (List.range p).all fun c =>
    let w := codes >>> (14*c)
    !(marked mask c) || reject p c (w%1024) ((w/1024)%16)

theorem certify {mask codes : ℕ} (h : 1 < p) (ok : check p mask codes) : valid p mask := by
  refine ⟨h,fun c l m => ?_⟩
  have step := List.all_eq_true.mp ok c (List.mem_range.mpr l)
  simp only [m,Bool.not_true,Bool.false_or] at step
  exact ⟨_,_,step⟩

#print axioms sound
#print axioms certify
end CoverEval263
