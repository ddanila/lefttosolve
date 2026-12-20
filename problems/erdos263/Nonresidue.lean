import Mathlib

/-! Prime selection for negative discriminants and for positive increments. -/
namespace Nonresidue263
open Filter ZMod

theorem two {p : ℕ} (h : p % 8 = 7) : jacobiSym 2 p = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem small {p B : ℕ} (h : p % 8 = 7) (dv : ∀ i, 0 < i → i ≤ B → i ∣ p+1)
    (n : ℕ) (hn : 0 < n) (le : n ≤ B) : jacobiSym n p = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases even : n % 2 = 0
    · have r := ih (n/2) (by omega) (by omega) (by omega)
      rw [show (n:ℤ) = 2*((n/2:ℕ):ℤ) by omega,jacobiSym.mul_left,two h,r,one_mul]
    have odd : n % 2 = 1 := by omega
    have e : (p:ℤ) ≡ -1 [ZMOD n] := Int.modEq_iff_dvd.mpr (by
      rw [show (-1:ℤ)-p = -((p:ℤ)+1) by ring]
      exact dvd_neg.mpr (by exact_mod_cast dv n hn le))
    rw [← jacobiSym.quadratic_reciprocity_if odd (show p % 2 = 1 by omega),
      jacobiSym.mod_left' e, jacobiSym.at_neg_one (Nat.odd_iff.mpr odd),χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega

theorem negative (B N : ℕ) : ∃ p > N, p.Prime ∧
    ∀ n : ℕ, 0 < n → n ≤ B → ¬ IsSquare (-(n : ZMod p)) := by
  let M := 8 * Nat.factorial B
  have pos : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have cp : (M-1).Coprime M := (Nat.coprime_self_sub_left pos).mpr (Nat.coprime_one_left _)
  obtain ⟨p,hp,prime,md⟩ := frequently_atTop.mp
    (Nat.frequently_atTop_prime_and_modEq pos.ne' cp) (N+1)
  have d : M ∣ p+1 := Nat.modEq_zero_iff_dvd.mp (by
    have e := md.add_right 1
    rw [Nat.sub_add_cancel pos] at e
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have eight : 8 ∣ p+1 := (dvd_mul_right 8 _).trans d
  have r : p % 8 = 7 := by omega
  have dv : ∀ i, 0 < i → i ≤ B → i ∣ p+1 := fun i ip il =>
    (Nat.dvd_factorial ip il).trans ((dvd_mul_left _ 8).trans d)
  refine ⟨p,hp,prime,?_⟩
  intro n hn le
  have a : jacobiSym (-1*(n:ℤ)) p = -1 := by
    rw [jacobiSym.mul_left,small r dv n hn le,mul_one,
      jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), χ₄_nat_three_mod_four (by omega)]
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one a

theorem positive (N : ℕ) : ∃ p > N, p.Prime ∧
    ¬ IsSquare (3 : ZMod p) ∧ ¬ IsSquare (6 : ZMod p) := by
  obtain ⟨p,hp,prime,md⟩ := frequently_atTop.mp
    (Nat.frequently_atTop_prime_and_modEq (by decide : 24 ≠ 0) (by decide : Nat.Coprime 7 24)) (N+1)
  change p % 24 = 7 % 24 at md
  have ep : (p:ℤ) ≡ 1 [ZMOD (3:ℕ)] := by unfold Int.ModEq; omega
  have a : jacobiSym 3 p = -1 := by
    have r := jacobiSym.quadratic_reciprocity_if (a:=3) (b:=p) (by decide) (by omega)
    rw [if_pos (by omega),jacobiSym.mod_left' ep,jacobiSym.one_left] at r
    simpa using r.symm
  have b : jacobiSym 6 p = -1 := by
    rw [show (6:ℤ)=2*3 by decide,jacobiSym.mul_left,two (by omega),a,one_mul]
  exact ⟨p,hp,prime,by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one a,
    by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one b⟩

def Safe (k y : ℕ) : Prop :=
  ∀ d z : ℤ, -3*(k:ℤ) ≤ d → d ≤ 3 → d ≠ 0 → d ≡ z^2*3 [ZMOD y] → d = 3

theorem restrictStep {y k p q : ℕ} (pd : p ∣ y) (qd : q ∣ y)
    (neg : ∀ n : ℕ, 0 < n → n ≤ 9*k → ¬ IsSquare (-(n : ZMod p)))
    (one : ¬ IsSquare (3 : ZMod q)) (two' : ¬ IsSquare (6 : ZMod q)) :
    Safe k y := by
  intro d z lo hi nz eq
  have sq (r : ℕ) (dv : r ∣ y) : IsSquare (↑(3*d) : ZMod r) := by
    have e := (ZMod.intCast_eq_intCast_iff d (z^2*3) r).mpr
      (eq.of_dvd (by exact_mod_cast dv))
    refine ⟨3*(z:ZMod r),?_⟩
    rw [Int.cast_mul,e]
    push_cast
    ring
  by_cases n : d < 0
  · have s := sq p pd
    have e : 3*d = -(((-3*d).toNat : ℕ) : ℤ) := by omega
    rw [e,Int.cast_neg,Int.cast_natCast] at s
    exact (neg _ (by omega) (by omega) s).elim
  have s := sq q qd
  have dp : 1 ≤ d := by omega
  interval_cases d
  · exact (one (by simpa using s)).elim
  · exact (two' (by norm_num at s; exact s)).elim
  · rfl

theorem patternFrom (L M r : ℕ) (mc : Nat.Coprime 3 M) (mp : 0 < M)
    (fm : 4 ∣ M) (fr : 4 ∣ r) :
    ∃ P a : ℕ, L+1 < P ∧ Nat.Coprime 3 P ∧ 4 ∣ P ∧ 4 ∣ a ∧
    ∀ x : ℕ, P ∣ x+a → M ∣ x+r ∧ ∀ k : ℕ, 1 ≤ k → k ≤ L → Safe k (x+3*k) := by
  induction L with
  | zero => exact ⟨M,r,by omega,mc,fm,fr,fun _ e => ⟨e,fun _ l h => by omega⟩⟩
  | succ L ih =>
    obtain ⟨P,a,big,cp,fp,fa,test⟩ := ih
    obtain ⟨p,hp,pr,neg⟩ := negative (9*(L+1)) (P+3)
    obtain ⟨q,hq,qr,one,two'⟩ := positive (p+3)
    have cop : P.Coprime (p*q) := Nat.Coprime.mul_right
      (pr.coprime_iff_not_dvd.mpr (fun e => by have := Nat.le_of_dvd (by omega : 0 < P) e; omega)).symm
      (qr.coprime_iff_not_dvd.mpr (fun e => by have := Nat.le_of_dvd (by omega : 0 < P) e; omega)).symm
    obtain ⟨b,l,r⟩ := Nat.chineseRemainder cop a (3*(L+1))
    have c3 := cp.mul_right (((Nat.coprime_primes Nat.prime_three pr).mpr
      (by omega)).mul_right ((Nat.coprime_primes Nat.prime_three qr).mpr (by omega)))
    have size : L+1+1 < P*(p*q) := by
      have := Nat.le_mul_of_pos_left (p*q) (by omega : 0 < P)
      have := Nat.le_mul_of_pos_right p qr.pos
      omega
    refine ⟨P*(p*q),b,size,c3,fp.trans (dvd_mul_right _ _),(l.dvd_iff fp).mpr fa,?_⟩
    intro x dx
    obtain ⟨old,prior⟩ := test x (((l.add_left x).dvd_iff (dvd_refl _)).mp
      ((dvd_mul_right _ _).trans dx))
    refine ⟨old,?_⟩
    intro k lo hi
    by_cases last : k=L+1
    · subst k
      have d := ((r.add_left x).dvd_iff (dvd_refl _)).mp ((dvd_mul_left _ _).trans dx)
      exact restrictStep ((dvd_mul_right _ _).trans d) ((dvd_mul_left _ _).trans d) neg one two'
    exact prior k lo (by omega)

#print axioms two
#print axioms small
#print axioms negative
#print axioms positive
#print axioms restrictStep
#print axioms patternFrom
end Nonresidue263
