import CoverWord

/-! Any exact dyadic quadratic block has a coefficient-dependent length bound. -/
namespace DyadicCover263
open CoverWord263 Filter Topology HistoryDecode263 ReducedSeries263

def P (l : ℕ) (B C : ℤ) (x : ℕ) : ℤ := 2^l*(x:ℤ)^2+B*x+C
def E (l : ℕ) (B C : ℤ) : ℤ := B^2-4*2^l*C-(2^l)^2

def block (l : ℕ) (B C : ℤ) (b : ℕ → ℕ) (n L : ℕ) :=
  ∀ i ≥ n, i+2 < n+L → (b i:ℤ)^2*P l B C i + P l B C (i+2) =
    ((b i:ℤ)+b (i+1))*P l B C (i+1)

variable {l : ℕ} {B C : ℤ} {b : ℕ → ℕ} {n L p : ℕ}

lemma step (h : block l B C b n L) (i : ℕ) (a : n ≤ i) (d : i+2 < n+L) :
    (b i:ZMod p)^2*(P l B C i : ZMod p) + P l B C (i+2) =
    ((b i:ZMod p)+b (i+1))*P l B C (i+1) := by
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) (h i a d)

lemma align [NeZero p] (n : ℕ) (x : ZMod p) :
    ∃ i : ℕ, n ≤ i ∧ i < n+p ∧ (i:ZMod p) = x := by
  refine ⟨n+(x-n).val,by omega,Nat.add_lt_add_left (ZMod.val_lt _) _,?_⟩
  rw [Nat.cast_add,ZMod.natCast_zmod_val]
  ring

lemma odd [Fact p.Prime] (two : (2:ZMod p) ≠ 0) (e : (E l B C:ZMod p) = 0)
    (h : block l B C b n (p+2)) : False := by
  let A : ZMod p := 2^l
  have nz : A ≠ 0 := pow_ne_zero _ two
  obtain ⟨i,lo,hi,r⟩ := align n ((-A-(B:ZMod p))/(2*A))
  have s := (eq_div_iff (mul_ne_zero two nz)).mp r
  have eq (j : ℕ) : 4*A*(P l B C (i+j):ZMod p) =
      ((2*(j:ZMod p)-1)*A)^2-A^2 := by
    unfold E at e
    unfold P
    push_cast at e ⊢
    change (B:ZMod p)^2-4*A*C-A^2 = 0 at e
    change 4*A*(A*((i:ZMod p)+j)^2+B*((i:ZMod p)+j)+C) = _
    linear_combination ((i:ZMod p)*(2*A)+(B:ZMod p)+(4*j-1)*A)*s - e
  have m : (4:ZMod p)*A ≠ 0 := mul_ne_zero (by convert mul_ne_zero two two using 1; ring) nz
  have h0 : (P l B C i:ZMod p) = 0 := by
    apply mul_left_cancel₀ m
    simpa using eq 0
  have h1 : (P l B C (i+1):ZMod p) = 0 := by
    apply mul_left_cancel₀ m
    rw [eq,Nat.cast_one]; ring
  have st := step (p := p) h i lo (by omega)
  rw [h0,h1,mul_zero,mul_zero,zero_add] at st
  have bad : (2:ZMod p)^3*A^2 = 0 := by
    have q := eq 2
    rw [st,Nat.cast_ofNat] at q
    linear_combination -q
  exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ nz) bad

lemma normalize [Fact p.Prime] (two : (2:ZMod p) ≠ 0) {k : ℕ} {s : ℤ}
    (e : (E l B C:ZMod p)*2^k = -(s:ZMod p)*(2^l)^2)
    {t i : ℕ} (r : (i:ZMod p) = t-(B:ZMod p)/(2*2^l)) (j : ℕ) :
    (4*2^k : ZMod p)*(P l B C (i+j):ZMod p) = 2^l * Q p k s t j := by
  have nz := pow_ne_zero l two
  have a : (B:ZMod p) = (t-(i:ZMod p))*(2*2^l) := by
    apply (div_eq_iff (mul_ne_zero two nz)).mp
    rw [r]; ring
  unfold P Q
  unfold E at e
  push_cast at e ⊢
  apply mul_left_cancel₀ nz
  rw [a] at e ⊢
  linear_combination -e

theorem short (m : ℕ) (neg : Bool) (eq : E l B C = -sign neg*2^m)
    (h : block l B C b n 247) : False := by
  let k := (2*l+24*(m+1)-m)%24
  obtain ⟨p,t,j,hp,le,w⟩ := table k (Nat.mod_lt _ (by decide)) neg
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨two,period,bad⟩ := w
  have e : (E l B C:ZMod p)*2^k = -(sign neg:ZMod p)*(2^l)^2 := by
    let d := 2*l+24*(m+1)-m
    have same : (2:ZMod p)^d = 2^k := by
      conv_lhs => rw [← Nat.mod_add_div d 24,pow_add,pow_mul,period,one_pow,mul_one]
    rw [← same,eq]
    push_cast
    rw [mul_assoc,← pow_add,show m+d=l*2+24*(m+1) by omega,pow_add,pow_mul,
      pow_mul,period,one_pow,mul_one]
  obtain ⟨i,lo,hi,r⟩ := align n ((t:ZMod p)-(B:ZMod p)/(2*2^l))
  have a := normalize two e r
  let c (u : ℕ) : ZMod p := b (i+u)
  let y := Q p k (sign neg) t
  let z (u : ℕ) := c u*y u-y (u+1)
  apply impossible (c := c) (z := z) bad
  · intro u _
    unfold z y
    ring
  intro u hu
  have st := step (p := p) h (i+u) (by omega) (by omega)
  rw [add_assoc,add_assoc i u 1] at st
  have m' := congrArg (fun x : ZMod p => 4*2^k*x) st
  rw [mul_add,mul_left_comm,mul_left_comm (4*2^k) (_+_),a u,a (u+2),a (u+1)] at m'
  apply mul_left_cancel₀ (pow_ne_zero l two)
  unfold z c y
  linear_combination m'

theorem finite (l : ℕ) (B C : ℤ) :
    ∃ L, ∀ b n, ¬ block l B C b n L := by
  by_cases side : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (E l B C).natAbs
  · obtain ⟨p,hp,ne,d⟩ := side
    let : Fact p.Prime := ⟨hp⟩
    have two : (2:ZMod p) ≠ 0 := by
      have nd : ¬ p ∣ 2 := fun h => ne (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
    have z : (E l B C:ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd_natAbs.mp (by simpa using d)
    exact ⟨p+2,fun _ _ => odd two z⟩
  have nz : (E l B C).natAbs ≠ 0 := by
    intro z
    exact side ⟨3,by decide,by decide,by rw [z]; exact dvd_zero _⟩
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) nz
    (fun hp d => Classical.byContradiction fun ne => side ⟨_,hp,ne,d⟩)
  let m := (E l B C).natAbs.primeFactorsList.length
  have v : ((E l B C).natAbs:ℤ) = 2^m := by exact_mod_cast pow
  refine ⟨247,fun b n => ?_⟩
  rcases le_total (E l B C) 0 with neg|pos
  · apply short m false
    simp [sign]; omega
  · apply short m true
    simp [sign]; omega

theorem irrational (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (eq : ∀ᶠ i in atTop, (num b i:ℤ) = P l B C i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  have ep : ∀ᶠ i in atTop, (u i:ℤ) = P l B C i := by
    filter_upwards [decoded hb lim o,eq] with i hi e
    rwa [← hi.1]
  have up := ModularReturn263.monotone o.escape
    (Polynomial.C ((2:ℤ)^l)*Polynomial.X^2+Polynomial.C B*Polynomial.X+Polynomial.C C)
    (by simpa [P] using ep)
  have st := ModularReturn263.stable o (up.mono (by intro i h; omega))
  obtain ⟨n,ok⟩ := eventually_atTop.1 (ep.and st)
  obtain ⟨L,ban⟩ := finite l B C
  apply ban b n
  intro i hi _
  obtain ⟨_,x,y⟩ := o.move i
  have z := (o.move (i+1)).2.1
  rw [(ok i hi).2,one_mul] at x y
  rw [(ok (i+1) (by omega)).2,one_mul] at z
  rw [← (ok i hi).1,← (ok (i+1) (by omega)).1,← (ok (i+2) (by omega)).1]
  have e : b i^2*u i + u (i+2) = (b i+b (i+1))*u (i+1) := by
    rw [sq,mul_assoc,x,mul_add,y,add_mul,add_comm (v (i+1)),add_assoc,
      ← z]
  exact_mod_cast e

#print axioms short
#print axioms finite
#print axioms irrational
end DyadicCover263
