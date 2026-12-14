import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-! Descent for the two prescribed linear forms at primes 3 modulo 4. -/
namespace A300362Descent
open OMA.S_oeis_a300362

private lemma anisotropic {p : ℕ} [Fact p.Prime] (hm : p % 4 = 3)
    (y w : ZMod p) (e : y^2 + w^2 = 0) : y = 0 ∧ w = 0 := by
  by_cases hw : w = 0
  · rw [hw, zero_pow (by decide : 2 ≠ 0), add_zero] at e
    exact ⟨eq_zero_of_pow_eq_zero e, hw⟩
  have h : IsSquare (-1 : ZMod p) := by
    refine ⟨y / w, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hw)]
    linear_combination -e
  exact False.elim (ZMod.exists_sq_eq_neg_one_iff.mp h hm)

private lemma divide {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3)
    {n x y z w A B : ℕ}
    (e : x^2 + y^2 + z^2 + w^2 = (p*n)^2)
    (a : x + 2*y = p*A) (b : z + 2*w = p*B) :
    ∃ i j k l : ℕ, x = p*i ∧ y = p*j ∧ z = p*k ∧ w = p*l ∧
      i^2 + j^2 + k^2 + l^2 = n^2 ∧ i + 2*j = A ∧ k + 2*l = B := by
  let : Fact p.Prime := ⟨hp⟩
  have cast (u v : ℕ) (h : u = p*v) : (u : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff u p).mpr ⟨v,h⟩
  have ha := cast _ _ a
  have hb := cast _ _ b
  have he := cast _ (p*n^2) (e.trans (by ring))
  push_cast at ha hb he
  have five : (5 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 5 := fun d => (show p ≠ 5 by omega) ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d)
    simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp nd
  have eq : (5 : ZMod p) * ((y : ZMod p)^2 + (w : ZMod p)^2) = 0 := by
    linear_combination he - ((x : ZMod p)-2*y)*ha - ((z : ZMod p)-2*w)*hb
  obtain ⟨hy,hw⟩ := anisotropic hm _ _ ((mul_eq_zero.mp eq).resolve_left five)
  simp [hy] at ha
  simp [hw] at hb
  obtain ⟨i,rfl⟩ := (ZMod.natCast_eq_zero_iff x p).mp ha
  obtain ⟨j,rfl⟩ := (ZMod.natCast_eq_zero_iff y p).mp hy
  obtain ⟨k,rfl⟩ := (ZMod.natCast_eq_zero_iff z p).mp hb
  obtain ⟨l,rfl⟩ := (ZMod.natCast_eq_zero_iff w p).mp hw
  refine ⟨i,j,k,l,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    linear_combination e
  · apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination a
  · apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination b

/-- Both prescribed square roots are multiples of p precisely for the
representations inherited from n. No primality restriction on n is needed. -/
theorem descent {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3)
    {n x y z w : ℕ} :
    (x^2 + y^2 + z^2 + w^2 = (p^2*n)^2 ∧ Even w ∧
      ∃ r s : ℕ, x + 2*y = (p*r)^2 ∧ z + 2*w = 3*(p*s)^2) ↔
    ∃ i j k l : ℕ, P n i j k l ∧
      x = p^2*i ∧ y = p^2*j ∧ z = p^2*k ∧ w = p^2*l := by
  constructor
  · rintro ⟨e,ev,r,s,a,b⟩
    rw [sq p, mul_assoc] at e
    rw [mul_pow, sq p, mul_assoc] at a
    rw [show 3*(p*s)^2 = p*(p*(3*s^2)) by ring] at b
    obtain ⟨u,v,t,q,rfl,rfl,rfl,rfl,e',a',b'⟩ := divide hp hm e a b
    obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,e'',a'',b''⟩ := divide hp hm e' a' b'
    have odd : ¬ Even p := by rw [Nat.even_iff]; omega
    rw [Nat.even_mul,Nat.even_mul] at ev
    refine ⟨i,j,k,l,⟨e'',⟨r,by rw [a'',sq]⟩,⟨s^2,b''⟩,⟨s,?_⟩,
      (ev.resolve_left odd).resolve_left odd⟩,by ring,by ring,by ring,by ring⟩
    rw [b'',Nat.mul_div_cancel_left _ (by decide : 0 < 3),sq]
  · rintro ⟨i,j,k,l,⟨e,⟨r,a⟩,d,⟨s,b⟩,ev⟩,rfl,rfl,rfl,rfl⟩
    have h : k + 2*l = 3*(s*s) := by rw [← b, Nat.mul_div_cancel' d]
    refine ⟨?_,ev.mul_left _,r,s,?_,?_⟩
    · linear_combination (p^2)^2 * e
    · linear_combination p^2 * a
    · linear_combination p^2 * h

open OMA.R_oeis_a300362_R1

abbrev Tuple4 := ℕ × ℕ × ℕ × ℕ

def reps (n : ℕ) : Set Tuple4 :=
  {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

def inherited (p n : ℕ) : Set Tuple4 :=
  {t | t.1^2 + t.2.1^2 + t.2.2.1^2 + t.2.2.2^2 = (p^2*n)^2 ∧ Even t.2.2.2 ∧
    ∃ r s : ℕ, t.1 + 2*t.2.1 = (p*r)^2 ∧ t.2.2.1 + 2*t.2.2.2 = 3*(p*s)^2}

/-- Exact gain in the count from allowing roots not simultaneously divisible by p. -/
theorem count {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (n : ℕ) :
    a (p^2*n) = a n + (reps (p^2*n) \ inherited p n).ncard := by
  let f : Tuple4 → Tuple4 := fun t =>
    (p^2*t.1,p^2*t.2.1,p^2*t.2.2.1,p^2*t.2.2.2)
  have im : inherited p n = f '' reps n := by
    ext ⟨x,y,z,w⟩
    constructor
    · intro h
      obtain ⟨i,j,k,l,h',rfl,rfl,rfl,rfl⟩ := (descent hp hm).mp h
      exact ⟨(i,j,k,l),h',rfl⟩
    · rintro ⟨⟨i,j,k,l⟩,h,eq⟩
      rw [← eq]
      exact (descent hp hm).mpr ⟨i,j,k,l,h,rfl,rfl,rfl,rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j,k,l⟩ ⟨x,y,z,w⟩ h
    simpa only [f, Prod.mk.injEq, mul_right_inj' (pow_pos hp.pos 2).ne'] using h
  have sub : f '' reps n ⊆ reps (p^2*n) := by
    rintro _ ⟨⟨i,j,k,l⟩,h,rfl⟩
    simpa only [reps,Set.mem_ofPred_eq,f,sq p] using scale n p i j k l h
  rw [im,add_comm]
  have e := Set.ncard_sdiff_add_ncard_of_subset sub (finite_reps _)
  rw [Set.ncard_image_of_injective _ inj] at e
  exact e.symm

end A300362Descent
