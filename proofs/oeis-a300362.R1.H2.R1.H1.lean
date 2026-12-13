import OMAReductions.R_oeis_a300362_R1_H2_R1
import Mathlib

/-!
Two representations at 7p² from a nontrivial representation of p as
a sum of two different squares. Keep x+2y and z+2w fixed and rotate the
complementary coordinates 2x-y and 2z-w. Both signs of the sine work.
The two-square representation for primes comes from Nat.Prime.sq_add_sq.
-/

namespace A300362Rotation
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

private lemma orient (p c s : ℤ) (hc : c ≠ 0) (hs : s ≠ 0)
    (he : c^2 + s^2 = p^2) (hp : p ≠ 0) :
    ∃ C S : ℤ, S ≠ 0 ∧ C^2 + S^2 = (p^2)^2 ∧ 5 ∣ p^2-C ∧ 5 ∣ S := by
  have table : ∀ a b t : ZMod 5, a^2+b^2=t^2 →
      ((t^2-t*a=0 ∨ t^2- -(t*a)=0) ∧ t*b=0) ∨
      ((t^2-t*b=0 ∨ t^2- -(t*b)=0) ∧ t*a=0) := by decide
  have cast : (c : ZMod 5)^2 + (s : ZMod 5)^2 = (p : ZMod 5)^2 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 5)) he
  have h := table c s p cast
  have dvd (z : ℤ) : 5 ∣ z ↔ (z : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).symm
  have eq : (p*c)^2 + (p*s)^2 = (p^2)^2 := by linear_combination p^2 * he
  rcases h with ⟨h|h,h'⟩ | ⟨h|h,h'⟩
  · exact ⟨p*c,p*s,mul_ne_zero hp hs,eq,(dvd _).mpr (by push_cast; exact h),
      (dvd _).mpr (by push_cast; exact h')⟩
  · exact ⟨-(p*c),p*s,mul_ne_zero hp hs,by rw [neg_sq,eq],(dvd _).mpr (by push_cast; exact h),
      (dvd _).mpr (by push_cast; exact h')⟩
  · exact ⟨p*s,p*c,mul_ne_zero hp hc,by rw [add_comm,eq],(dvd _).mpr (by push_cast; exact h),
      (dvd _).mpr (by push_cast; exact h')⟩
  · exact ⟨-(p*s),p*c,mul_ne_zero hp hc,by rw [neg_sq,add_comm,eq],
      (dvd _).mpr (by push_cast; exact h), (dvd _).mpr (by push_cast; exact h')⟩

private lemma bounds (N k l : ℤ) (hn : 0 < N)
    (he : (N-5*k)^2 + (5*l)^2 = N^2) :
    0 ≤ N+4*k-8*l ∧ 0 ≤ 4*N-2*k+4*l ∧ 0 ≤ 4*N-8*k-4*l ∧ 0 ≤ 4*N+4*k+2*l := by
  let u := -2*(N-5*k)-4*(5*l)
  let v := 4*(N-5*k)-2*(5*l)
  have e : u^2 + v^2 = 20*N^2 := by unfold u v; linear_combination 20 * he
  have bound (x : ℤ) (h : x^2 ≤ 20*N^2) : -9*N ≤ 2*x ∧ 2*x ≤ 9*N := by
    constructor
    · by_contra! h'
      nlinarith
    · by_contra! h'
      nlinarith
  obtain ⟨hu,hu'⟩ := bound u (by nlinarith [sq_nonneg v])
  obtain ⟨hv,hv'⟩ := bound v (by nlinarith [sq_nonneg u])
  unfold u v at *
  omega

private lemma construct (p : ℕ) (hp : 0 < p) (k l : ℤ)
    (he : ((p:ℤ)^2-5*k)^2 + (5*l)^2 = ((p:ℤ)^2)^2) :
    ∃ t : ℕ × ℕ × ℕ × ℕ, P (7*p^2) t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      (t.1 : ℤ) = (p:ℤ)^2+4*k-8*l := by
  obtain ⟨hx,hy,hz,hw⟩ := bounds ((p:ℤ)^2) k l (by positivity) he
  let x := ((p:ℤ)^2+4*k-8*l).toNat
  let y := (4*(p:ℤ)^2-2*k+4*l).toNat
  let z := (4*(p:ℤ)^2-8*k-4*l).toNat
  let w := (4*(p:ℤ)^2+4*k+2*l).toNat
  have ex : (x:ℤ) = _ := Int.toNat_of_nonneg hx
  have ey : (y:ℤ) = _ := Int.toNat_of_nonneg hy
  have ez : (z:ℤ) = _ := Int.toNat_of_nonneg hz
  have ew : (w:ℤ) = _ := Int.toNat_of_nonneg hw
  have e1 : (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2 + (w:ℤ)^2 = (7*(p:ℤ)^2)^2 := by
    rw [ex,ey,ez,ew]
    linear_combination 4 * he
  have e2 : (x:ℤ) + 2*y = (3*(p:ℤ))*(3*p) := by rw [ex,ey]; ring
  have e3 : (z:ℤ) + 2*w = 3*((2*(p:ℤ))*(2*p)) := by rw [ez,ew]; ring
  have e4 : z + 2*w = 3*((2*p)*(2*p)) := by exact_mod_cast e3
  have ev : Even (w:ℤ) := ⟨2*(p:ℤ)^2+2*k+l, by rw [ew]; ring⟩
  refine ⟨(x,y,z,w), ?_, ex⟩
  change P (7*p^2) x y z w
  refine ⟨by exact_mod_cast e1, ⟨3*p, by exact_mod_cast e2⟩, ⟨_,e4⟩,
    ⟨2*p, ?_⟩, by exact_mod_cast ev⟩
  rw [e4, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

/-- Distinct positive legs of a sum of squares give two different tuples. -/
theorem two (p a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (he : a^2+b^2=p) : 1 < OMA.S_oeis_a300362.a (7*p^2) := by
  have hp : 0 < p := by rw [← he]; positivity
  have h : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast he
  have hc : (a:ℤ)^2-(b:ℤ)^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show a^2 ≠ b^2 by rcases lt_or_gt_of_ne hab with ht|ht <;> nlinarith)
  obtain ⟨C,S,hs,e,⟨k,hk⟩,⟨l,hl⟩⟩ :=
    orient p ((a:ℤ)^2-(b:ℤ)^2) (2*a*b) hc (by positivity)
      (by rw [← h]; ring) (by positivity)
  have hc' : C = (p:ℤ)^2-5*k := by omega
  rw [hc', hl] at e
  obtain ⟨t,ht,et⟩ := construct p hp k l e
  obtain ⟨u,hu,eu⟩ := construct p hp k (-l) (by rw [mul_neg,neg_sq]; exact e)
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨t,ht,u,hu,?_⟩
  intro eq
  rw [eq] at et
  omega

/-- The seed 7 in H2 is settled for every prime congruent to 1 modulo 4. -/
theorem seven_prime (p : ℕ) (hp : p.Prime) (hm : p % 4 = 1) :
    1 < a (7*p^2) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,he⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hn := hp.prime.not_isSquare
  refine two p u v ?_ ?_ ?_ he
  · by_contra! h
    exact hn ⟨v, by rw [← he, show u = 0 by omega]; ring⟩
  · by_contra! h
    exact hn ⟨u, by rw [← he, show v = 0 by omega]; ring⟩
  · intro h
    rw [h] at he
    omega

/-- All further positive square multiples inherit the pair. -/
theorem seven_multiple (p d : ℕ) (hp : p.Prime) (hm : p % 4 = 1) (hd : 0 < d) :
    1 < a (7*(p*d)^2) := by
  rw [show 7*(p*d)^2 = d*d*(7*p^2) by ring]
  exact (seven_prime p hp hm).trans_le (square_mono _ d hd)

end A300362Rotation

theorem OMA.solution : OMA.R_oeis_a300362_R1_H2_R1.H1 :=
  A300362Rotation.seven_prime
