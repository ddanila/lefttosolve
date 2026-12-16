import OMAReductions.R_oeis_a273826_R1_H2_R1_H2_R1

/-!
Use Euclidean division in ℤ[√-2]. A shortest nonzero lattice vector
divides both the prime p and the given element of norm divisible by p.
Its norm divides p², and the two extreme possibilities contradict the
choice of p. Peel off powers of two and common prime factors separately.
-/
namespace A273826Binary

private lemma nearest (x m : ℤ) (hm : 0 < m) :
    ∃ q : ℤ, 4*(x-m*q)^2 ≤ m^2 := by
  have h := Int.emod_add_mul_ediv x m
  have l := Int.emod_nonneg x hm.ne'
  have r := Int.emod_lt_of_pos x hm
  by_cases e : 2*(x%m) ≤ m
  · refine ⟨x/m,?_⟩
    rw [show x-m*(x/m) = x%m by omega]
    nlinarith
  · refine ⟨x/m+1,?_⟩
    rw [show x-m*(x/m+1) = x%m-m by rw [mul_add,mul_one]; omega]
    nlinarith

private def L (p x y a b : ℤ) : Prop :=
  p ∣ a*y-b*x ∧ p ∣ a*x+2*b*y

private lemma remL {p x y a b u v : ℤ}
    (h : L p x y a b) (g : L p x y u v) (q r : ℤ) :
    L p x y (u-(a*q-2*b*r)) (v-(a*r+b*q)) := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := h
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := g
  refine ⟨⟨e-c*q+d*r,?_⟩,⟨f-d*q-2*c*r,?_⟩⟩
  · linear_combination he - q*hc + r*hd
  · linear_combination hf - q*hd - 2*r*hc

private lemma divides {p x y a b : ℤ}
    (h : L p x y a b) (pos : 0 < a^2+2*b^2)
    (least : ∀ i j, L p x y i j → 0 < i^2+2*j^2 → a^2+2*b^2 ≤ i^2+2*j^2)
    (u v : ℤ) (g : L p x y u v) :
    ∃ q r : ℤ, u = a*q-2*b*r ∧ v = a*r+b*q := by
  obtain ⟨q,hq⟩ := nearest (a*u+2*b*v) _ pos
  obtain ⟨r,hr⟩ := nearest (a*v-b*u) _ pos
  let i := u-(a*q-2*b*r)
  let j := v-(a*r+b*q)
  have he : (a^2+2*b^2)*(i^2+2*j^2) =
      (a*u+2*b*v-(a^2+2*b^2)*q)^2+2*(a*v-b*u-(a^2+2*b^2)*r)^2 := by
    dsimp [i,j]; ring
  have hz : i^2+2*j^2 ≤ 0 := by
    by_contra! hpos
    have le := mul_le_mul_of_nonneg_left (least i j (remL h g q r) hpos) pos.le
    linarith [sq_pos_of_pos pos]
  have hi : i = 0 := by nlinarith [sq_nonneg j]
  have hj : j = 0 := by nlinarith [sq_nonneg i]
  exact ⟨q,r,sub_eq_zero.mp hi,sub_eq_zero.mp hj⟩

private lemma unit {a b : ℤ} (h : a^2+2*b^2 = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have := sq_pos_of_ne_zero hb
    nlinarith [sq_nonneg a]
  subst b
  exact ⟨by apply eq_or_eq_neg_of_sq_eq_sq; nlinarith,rfl⟩

private lemma product {a b u v q r : ℤ} (hu : u = a*q-2*b*r) (hv : v = a*r+b*q) :
    u^2+2*v^2 = (a^2+2*b^2)*(q^2+2*r^2) := by rw [hu,hv]; ring

private lemma splitPrime {p x y : ℕ} (hp : p.Prime) (hd : p ∣ x^2+2*y^2)
    (hy : ¬ p ∣ y) :
    ∃ a b c d : ℕ, a^2+2*b^2 = p ∧ x^2+2*y^2 = p*(c^2+2*d^2) := by
  have pp := hp.pos
  have py : ¬ (p:ℤ) ∣ (y:ℤ) := by exact_mod_cast hy
  have gp : L p x y p 0 := by simp [L]
  have gx : L p x y x y := by
    constructor
    · rw [mul_comm (y:ℤ),sub_self]; exact dvd_zero _
    · rw [show (x:ℤ)*x+2*y*y=(x:ℤ)^2+2*y^2 by ring]
      exact_mod_cast hd
  let S := fun n : ℤ => 0 < n ∧ ∃ a b : ℤ, L p x y a b ∧ n = a^2+2*b^2
  obtain ⟨_,⟨pos,a,b,h,rfl⟩,mi⟩ := Int.exists_least_of_bdd (P:=S)
    ⟨0,fun _ e => e.1.le⟩ ⟨(p:ℤ)^2+2*0^2,by positivity,p,0,gp,rfl⟩
  have least : ∀ i j, L p x y i j → 0 < i^2+2*j^2 → a^2+2*b^2 ≤ i^2+2*j^2 :=
    fun i j l e => mi _ ⟨e,i,j,l,rfl⟩
  obtain ⟨q,r,hq,hr⟩ := divides h pos least _ _ gp
  obtain ⟨c,d,hc,hd'⟩ := divides h pos least _ _ gx
  have eq : (p:ℤ)^2 = (a^2+2*b^2)*(q^2+2*r^2) := by simpa using product hq hr
  have dv : (a^2+2*b^2).toNat ∣ p^2 := by
    rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg pos.le]
    push_cast
    exact ⟨_,eq⟩
  obtain ⟨k,hk,hpow⟩ := (Nat.dvd_prime_pow hp).mp dv
  have he : a^2+2*b^2=(p:ℤ)^k := by
    have t := congrArg (fun z : ℕ => (z:ℤ)) hpow
    simpa [Int.toNat_of_nonneg pos.le] using t
  have ha : a^2+2*b^2 = p := by
    interval_cases k
    · rw [pow_zero] at he
      obtain ⟨h1,rfl⟩ := unit he
      exfalso
      rcases h1 with rfl|rfl <;> apply py <;> simpa using h.1
    · simpa using he
    · rw [he] at eq
      have e : q^2+2*r^2=1 := mul_left_cancel₀ (by positivity : (p:ℤ)^2 ≠ 0)
        (by rw [mul_one]; exact eq.symm)
      obtain ⟨h1,rfl⟩ := unit e
      exfalso
      rcases h1 with rfl|rfl <;> simp at hq hr <;> subst b
      · apply py; exact ⟨d,by rw [hd',hq]; ring⟩
      · apply py; exact ⟨-d,by rw [hd']; simp; rw [hq]; ring⟩
  refine ⟨a.natAbs,b.natAbs,c.natAbs,d.natAbs,?_,?_⟩
  · have e : (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=p := by rw [Int.natAbs_sq,Int.natAbs_sq,ha]
    exact_mod_cast e
  · have e : (x:ℤ)^2+2*(y:ℤ)^2=p*((c.natAbs:ℤ)^2+2*(d.natAbs:ℤ)^2) := by
      rw [Int.natAbs_sq,Int.natAbs_sq,product hc hd',ha]
    exact_mod_cast e

private def Classified (n : ℕ) : Prop :=
  (∃ g : ℕ, n = g^2 ∨ n = 2*g^2 ∨ ∃ p : ℕ, p.Prime ∧ (n = p*g^2 ∨ n = 2*p*g^2)) ∨
    ∃ b c d e : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      n = (b^2+2*c^2)*(d^2+2*e^2)

private lemma twice {n : ℕ} (h : Classified n) : Classified (2*n) := by
  rcases h with ⟨g,rfl|rfl|⟨p,hp,rfl|rfl⟩⟩|⟨b,c,d,e,hb,hc,hd,he,rfl⟩
  · exact Or.inl ⟨g,Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨2*g,Or.inl (by ring)⟩
  · exact Or.inl ⟨g,Or.inr (Or.inr ⟨p,hp,Or.inr (by ring)⟩)⟩
  · exact Or.inl ⟨2*g,Or.inr (Or.inr ⟨p,hp,Or.inl (by ring)⟩)⟩
  · exact Or.inr ⟨2*c,b,d,e,by omega,hb,hd,he,by ring⟩

private lemma scaled {n p : ℕ} (h : Classified n) (hp : 0 < p) : Classified (p^2*n) := by
  rcases h with ⟨g,rfl|rfl|⟨q,hq,rfl|rfl⟩⟩|⟨b,c,d,e,hb,hc,hd,he,rfl⟩
  · exact Or.inl ⟨p*g,Or.inl (by ring)⟩
  · exact Or.inl ⟨p*g,Or.inr (Or.inl (by ring))⟩
  · exact Or.inl ⟨p*g,Or.inr (Or.inr ⟨q,hq,Or.inl (by ring)⟩)⟩
  · exact Or.inl ⟨p*g,Or.inr (Or.inr ⟨q,hq,Or.inr (by ring)⟩)⟩
  · exact Or.inr ⟨p*b,p*c,d,e,by positivity,by positivity,hd,he,by ring⟩

private theorem classify (n : ℕ) : ∀ x y : ℕ, n=x^2+2*y^2 → Classified n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y he
    by_cases zero : y=0
    · subst y; exact Or.inl ⟨x,Or.inl (by simpa using he)⟩
    have big : 1 < n := by nlinarith [Nat.one_le_iff_ne_zero.mpr zero]
    by_cases even : 2 ∣ x
    · obtain ⟨z,rfl⟩ := even
      have eq : n=2*(y^2+2*z^2) := by rw [he]; ring
      rw [eq]
      exact twice (ih _ (by omega) y z rfl)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    rw [he] at hd
    by_cases hy : p ∣ y
    · have hx : p ∣ x := hp.dvd_of_dvd_pow
        ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) 2)).mpr hd)
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      have eq : n=p^2*(u^2+2*v^2) := by rw [he]; ring
      have pos : 0 < u^2+2*v^2 := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at eq; omega)
      have gt : 1 < p^2 := by nlinarith [hp.two_le]
      rw [eq]
      exact scaled (ih _ (by rw [eq]; exact lt_mul_of_one_lt_left pos gt) u v rfl) hp.pos
    obtain ⟨a,b,c,d,hab,hcd⟩ := splitPrime hp hd hy
    have ha : 0 < a := by
      by_contra! h
      have ha0 : a = 0 := by omega
      have h2 : 2 ∣ x^2+2*y^2 := by rw [hcd,← hab,ha0]; simp [mul_assoc]
      exact even (Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_mul_right 2 (y^2))).mpr h2))
    have hb : 0 < b := by
      by_contra! h
      have eq : a*a=p := by rw [← hab,show b=0 by omega]; simp [sq]
      have h1 := (Nat.dvd_prime hp).mp (show a ∣ p from ⟨a,eq.symm⟩)
      rcases h1 with h1|h1 <;> nlinarith [hp.two_le]
    rw [he,hcd]
    by_cases hc : c=0
    · subst c
      exact Or.inl ⟨d,Or.inr (Or.inr ⟨p,hp,Or.inr (by ring)⟩)⟩
    by_cases hd0 : d=0
    · subst d
      exact Or.inl ⟨c,Or.inr (Or.inr ⟨p,hp,Or.inl (by ring)⟩)⟩
    exact Or.inr ⟨a,b,c,d,ha,hb,by omega,by omega,by rw [hab]⟩

end A273826Binary

theorem OMA.solution : OMA.R_oeis_a273826_R1_H2_R1_H2_R1.H1 := by
  intro u v
  exact A273826Binary.classify _ u v rfl
