import Mathlib

/- Vieta descent inspired by Mathlib Archive/Imo/Imo1988Q6 and
the narrower Pell argument in LTS desk note #2455199. -/
namespace Fourth

def chain (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => s
  | n+2 => s^2 * chain s (n+1) - chain s n

theorem descend (x y h : ℕ) (large : 2 ≤ h) (lt : x < y)
    (eq : x^2 + y^2 = (x*y+1)*h) :
    ∃ s n, h = s^2 ∧ x = chain s n ∧ y = chain s (n+1) := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases zero : x = 0
    · subst x
      exact ⟨y,0,by simpa using eq.symm,rfl,rfl⟩
    have pos : 1 ≤ x := by omega
    have le : y ≤ h*x := by
      by_contra! greater
      have m := Nat.mul_le_mul_right y (show h*x+1 ≤ y by omega)
      have := Nat.mul_le_mul_left h pos
      nlinarith
    let z := h*x-y
    have sum : z+y = h*x := Nat.sub_add_cancel le
    have prod : z*y+h = x^2 := by
      nlinarith [congrArg (· * y) sum]
    have smaller : z < x := by
      by_contra! ge
      nlinarith [Nat.mul_le_mul ge lt.le]
    have next : z^2+x^2 = (z*x+1)*h := by
      nlinarith [congrArg (· * z) sum]
    obtain ⟨s,n,rfl,zn,xn⟩ := ih x lt z smaller next
    exact ⟨s,n+1,rfl,xn,by rw [chain, ← xn, ← zn]; omega⟩

theorem classify {k c d : ℕ} (hk : 1 < k) (_hc : 0 < c) (order : c ≤ d)
    (fac : (k*c+1)*(k*d+1) = k^4+1) :
    ∃ s n, 2 ≤ s ∧ c = chain s n ∧ k = chain s (n+1) ∧ d = chain s (n+2) := by
  have pos : 0 < k := by omega
  have eq : k*(c*d) + (c+d) = k^3 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    nlinarith
  have div : k ∣ c+d := by
    apply (Nat.dvd_add_right (dvd_mul_right k (c*d))).mp
    rw [eq]
    exact dvd_pow_self _ (by decide)
  obtain ⟨h,hs⟩ := div
  have cd : c*d+h = k^2 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    nlinarith
  have big : 2 ≤ h := by
    by_contra! small
    have := Nat.mul_le_mul_left k (show h ≤ 1 by omega)
    nlinarith [sq_nonneg ((c:ℤ)-d), Nat.mul_self_le_mul_self (show c+d ≤ k by nlinarith)]
  have lt : c < k := by
    by_contra! ge
    nlinarith [Nat.mul_le_mul ge (ge.trans order)]
  have conic : c^2+k^2 = (c*k+1)*h := by
    nlinarith [congrArg (c * ·) hs]
  obtain ⟨s,n,rfl,cn,kn⟩ := descend c k h big lt conic
  exact ⟨s,n,by nlinarith,cn,kn,by rw [chain, ← kn, ← cn, mul_comm, ← hs]; omega⟩

theorem from_divisor {k a b : ℕ} (hk : 1 < k) (ha : 1 < a) (hb : 1 < b)
    (fac : a*b = k^4+1) (aligned : k ∣ a-1) :
    ∃ s n, 2 ≤ s ∧ 0 < n ∧ k = chain s (n+1) ∧
      min a b = k * chain s n + 1 ∧ max a b = k * chain s (n+2) + 1 := by
  obtain ⟨c,hc⟩ := aligned
  have ea : a = k*c+1 := by omega
  have eb' : k ∣ b-1 := by
    have e : k*(c*b) + (b-1) = k^4 := by
      rw [ea] at fac
      have e : k*(c*b) + b = k^4+1 := by nlinarith
      omega
    apply (Nat.dvd_add_right (dvd_mul_right k (c*b))).mp
    rw [e]
    exact dvd_pow_self _ (by decide)
  obtain ⟨d,hd⟩ := eb'
  have eb : b = k*d+1 := by omega
  have pc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at ea; omega)
  have pd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at eb; omega)
  rw [ea,eb] at fac ⊢
  rcases le_total c d with le | le
  · obtain ⟨s,n,hs,cn,kn,dn⟩ := classify hk pc le fac
    have lt := Nat.add_le_add_right (Nat.mul_le_mul_left k le) 1
    rw [min_eq_left lt, max_eq_right lt]
    exact ⟨s,n,hs,Nat.pos_of_ne_zero (by intro h; subst n; simp [chain] at cn; omega),
      kn, by rw [← cn], by rw [← dn]⟩
  · rw [mul_comm (k*c+1)] at fac
    obtain ⟨s,n,hs,dn,kn,cn⟩ := classify hk pd le fac
    have lt := Nat.add_le_add_right (Nat.mul_le_mul_left k le) 1
    rw [min_eq_right lt, max_eq_left lt]
    exact ⟨s,n,hs,Nat.pos_of_ne_zero (by intro h; subst n; simp [chain] at dn; omega),
      kn, by rw [← dn], by rw [← cn]⟩

theorem growing {s : ℕ} (hs : 2 ≤ s) : StrictMono (chain s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => simp [chain]; omega
  | succ n ih =>
    rw [chain]
    have := Nat.mul_le_mul_right (chain s (n+1)) (show 2 ≤ s^2 by nlinarith)
    omega

theorem order_case {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (div : p ∣ k^4+1) (proper : p < k^4+1)
    (pass : 3^(k^4) ≡ 1 [MOD k^4+1]) (ord : k ∣ orderOf (3 : ZMod p)) :
    ∃ s n, 2 ≤ s ∧ 0 < n ∧ k = chain s (n+1) ∧ s^3 ≤ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have eq : (3 : ZMod p)^(k^4) = 1 := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (pass.of_dvd div)
    simpa using e
  have nz : (3 : ZMod p) ≠ 0 := by
    intro ez
    rw [ez, zero_pow (by positivity)] at eq
    exact zero_ne_one eq
  have aligned := ord.trans (ZMod.orderOf_dvd_card_sub_one nz)
  obtain ⟨b,hb⟩ := div
  have big : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  obtain ⟨s,n,hs,hn,e,_,_⟩ := from_divisor hk hp.one_lt big hb.symm aligned
  refine ⟨s,n,hs,hn,e,?_⟩
  rw [e]
  have h := (growing hs).monotone (show 2 ≤ n+1 by omega)
  simpa [chain, pow_succ] using h

#print axioms from_divisor
#print axioms order_case
end Fourth
