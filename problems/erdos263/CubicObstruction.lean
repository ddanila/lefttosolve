import CubicPrime

/-! Primitive cubic witnesses, simultaneous backward tests and consecutive roots. -/
namespace CubicObstruction263
open Filter Topology OriginSignal263 ReducedSeries263 Orbit263 CubicTail263
open Plateau263 (D E)

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
include o in
theorem primitive (hb : ∀ i, 0 < b i) {m : ℕ} {a : ℤ} (pos : 0 < a)
    (w : ∀ i ≥ m, change X i = a) :
    ∃ n ≥ m, ∃ g : ℕ, 0 < g ∧ ∃ Y : ℕ → ℕ, ∀ i ≥ n,
      X i = g*Y i ∧ Nat.Coprime (Y i) (Y (i+1)) ∧
      b i^2*Y i + Y (i+2) = (b i + b (i+1))*Y (i+1) := by
  let f (i : ℕ) := Nat.gcd (X i) (X (i+1))
  have fp (i : ℕ) : 0 < f i := Nat.gcd_pos_of_pos_left _ (OriginPath263.pos o hb i)
  have dv (i : ℕ) (j : ℕ) (l : i ≤ j) : f i ∣ X j ∧ f i ∣ X (j+1) := by
    induction j,l using Nat.le_induction with
    | base => exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
    | succ j l ih =>
      refine ⟨ih.2,?_⟩
      have h := dvd_mul_of_dvd_right ih.2 (b j+b (j+1))
      rw [← o.edge] at h
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ih.1 (b j^2))).mp h
  have bd : ∀ᶠ i in atTop, (f i:ℤ) ≤ f (i+1) ∧ (f i:ℤ) ≤ a := by
    filter_upwards [eventually_ge_atTop m] with i l
    have d := dv i (i+1) (by omega)
    refine ⟨by exact_mod_cast Nat.le_of_dvd (fp (i+1)) (Nat.dvd_gcd d.1 d.2),?_⟩
    apply Int.le_of_dvd pos
    rw [← w i l]
    have div (j : ℕ) (ij : i ≤ j) : (f i:ℤ) ∣ (X j:ℤ) := by exact_mod_cast (dv i j ij).1
    unfold change E D
    repeat' first | apply dvd_sub | exact div _ (by omega)
  obtain ⟨r,t⟩ := PlateauTail263.freeze (f := fun i => (f i:ℤ)) bd
  have s (i : ℕ) (l : m+r ≤ i) : f i = f r := by exact_mod_cast t i (by omega)
  let Y (i : ℕ) := X i / f r
  have eq (i : ℕ) (l : m+r ≤ i) : X i = f r * Y i :=
    (Nat.mul_div_cancel' (dv r i (by omega)).1).symm
  refine ⟨m+r,by omega,f r,fp r,Y,fun i l => ⟨eq i l,?_,?_⟩⟩
  · unfold Y
    rw [← s i l]
    exact Nat.coprime_div_gcd_div_gcd (fp i)
  · apply Nat.eq_of_mul_eq_mul_left (fp r)
    have h := o.edge i
    rw [eq i l,eq (i+1) (by omega),eq (i+2) (by omega)] at h
    convert h using 1 <;> ring

section
variable {K : Type} [CommRing K]

theorem squares {x y z u v : K}
    (prev : u^2*x = (u+v)*y) (root : v^2*y = -z) :
    (v*y)^2 = -y*z ∧ (2*x*u-y)^2 = y^2+4*x*(v*y) := by
  constructor
  · linear_combination y*root
  · linear_combination 4*x*prev

def poly (a b c d t : K) := a*t^3+b*t^2+c*t+d

def invariant (a b c d : K) :=
  a^4+6*c*a^3+(-2*b^2+9*c^2+27*d^2)*a^2+
  (-6*c*b^2-18*d*c*b+4*c^3)*a+b^4+4*d*b^3-c^2*b^2

theorem shift (a b c d t : K) :
    invariant a b c d = invariant a (3*a*t+b) (3*a*t^2+2*b*t+c) (poly a b c d t) := by
  unfold invariant poly
  ring

theorem depressed (a u v : K) :
    invariant a 0 (a*u) (a*v) = a^4*((u+1)^2*(4*u+1)+27*v^2) := by
  unfold invariant
  ring
end

section
variable {K : Type} [Field K]

theorem pair {u v : K} (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (bad : (u+1)^2*(4*u+1)+27*v^2 = 0) :
    ∃ t, poly 1 0 u v t = 0 ∧ poly 1 0 u v (t+1) = 0 := by
  by_cases h : u+1 = 0
  · rw [h] at bad
    have z : v^2 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 three)
      linear_combination bad
    have := sq_eq_zero_iff.mp z
    refine ⟨0,?_,?_⟩ <;> simp [poly,this,h,add_comm]
  let r := -(3*v)/(2*(u+1))
  have eq : 2*(u+1)*r = -(3*v) := mul_div_cancel₀ _ (mul_ne_zero two h)
  have w : 12*r^2+4*u+1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linear_combination bad + 3*(2*(u+1)*r-3*v)*eq
  refine ⟨r-1/2,?_,?_⟩
  · unfold poly
    field_simp
    apply mul_left_cancel₀ three
    linear_combination (norm := ring) (2*r-3)*w + 8*eq
  · unfold poly
    field_simp
    apply mul_left_cancel₀ three
    linear_combination (norm := ring) (2*r+3)*w + 8*eq
end

theorem obstruction {K : Type} [Field K] (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    {a b c d : K} (ha : a ≠ 0) (bad : invariant a b c d = 0) :
    ∃ t, poly a b c d t = 0 ∧ poly a b c d (t+1) = 0 := by
  let s := -b/(3*a)
  let u := (3*a*s^2+2*b*s+c)/a
  let v := poly a b c d s / a
  have l : 3*a*s+b = 0 := by unfold s; field_simp; ring
  have x : a*u = 3*a*s^2+2*b*s+c := mul_div_cancel₀ _ ha
  have y : a*v = poly a b c d s := mul_div_cancel₀ _ ha
  rw [shift a b c d s,l,← x,← y,depressed] at bad
  obtain ⟨t,h,k⟩ := pair two three ((mul_eq_zero.mp bad).resolve_left (pow_ne_zero 4 ha))
  have eq (r : K) : poly a b c d (s+r) = a*poly 1 0 u v r := by
    unfold poly at *
    linear_combination r^2*l - r*x - y
  exact ⟨s+t,by rw [eq,h,mul_zero],by rw [add_assoc,eq,k,mul_zero]⟩

theorem quadratic {K : Type} [Field K] (two : (2:K) ≠ 0)
    {b c d : K} (hb : b ≠ 0) (bad : invariant 0 b c d = 0) :
    ∃ t, poly 0 b c d t = 0 ∧ poly 0 b c d (t+1) = 0 := by
  have e : b^2 + 4*b*d - c^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    unfold invariant at bad
    linear_combination bad
  refine ⟨-(b+c)/(2*b),?_,?_⟩ <;> unfold poly <;> field_simp <;> linear_combination 2*b^2*e

theorem finite {p : ℕ} [Fact p.Prime] (hp : 3 < p) {A B C D : ZMod p}
    (ha : A ≠ 0 ∨ B ≠ 0) (bad : invariant A B C D = 0) (n : ℕ)
    (profile : ∀ i, n ≤ i → i ≤ n+p → (X i:ZMod p) = poly A B C D i)
    (cop : ∀ i, n ≤ i → i < n+p → Nat.Coprime (X i) (X (i+1))) : False := by
  have nz (i : ℕ) (l : 0 < i) (r : i < p) : (i:ZMod p) ≠ 0 :=
    fun e => r.not_ge (Nat.le_of_dvd l ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have two : (2:ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have three : (3:ZMod p) ≠ 0 := by simpa using nz 3 (by decide) hp
  have hit : ∃ t, poly A B C D t = 0 ∧ poly A B C D (t+1) = 0 := by
    by_cases h : A = 0
    · subst A
      exact quadratic two (ha.resolve_left (by simp)) bad
    exact obstruction two three h bad
  obtain ⟨t,u,v⟩ := hit
  obtain ⟨i,l,r,e⟩ := DyadicCover263.align n t
  have a : p ∣ X i := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [profile i l r.le,e,u])
  have b : p ∣ X (i+1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [profile (i+1) (by omega) (by omega),Nat.cast_add,Nat.cast_one,e,v])
  have h := Nat.dvd_gcd a b
  rw [(cop i l r).gcd_eq_one] at h
  have := Nat.eq_one_of_dvd_one h
  omega

theorem certificate {p : ℕ} [NeZero p] {j : ℕ} {a c : ℕ → ZMod p}
    (reject : CoverWord263.rejects a j)
    (edge : ∀ i < j, c i^2*a i + a (i+2) = (c i+c (i+1))*a (i+1)) : False := by
  let z := fun i => c i*a i - a (i+1)
  apply CoverWord263.impossible (z := z) (c := c) reject
  · intro i _
    unfold z
    ring
  · intro i l
    unfold z
    linear_combination edge i l

def exampleWord (i : ℕ) : ZMod 5 := poly 32 0 (-38) 1 ((i:ZMod 5)-2)

theorem deepest (c : ℕ → ZMod 5)
    (edge : ∀ i < 3, c i^2*exampleWord i + exampleWord (i+2) =
      (c i+c (i+1))*exampleWord (i+1)) : False := by
  apply certificate (j := 3) (a := exampleWord) (c := c) _ edge
  decide

theorem elliptic {K : Type} [CommRing K] (u v : K) :
    let x := -12*(u+1)
    let y := 108*v
    y^2 = x^3+9*x^2+432*((u+1)^2*(4*u+1)+27*v^2) := by
  dsimp
  ring

theorem incompatible (n : ℤ) :
    ¬ ((n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 4) ∧ (n%20 = 5 ∨ n%20 = 13 ∨ n%20 = 15)) ∧
    ¬ ((n%6 = 1 ∨ n%6 = 5) ∧ (n%8 = 2 ∨ n%8 = 6)) := by
  omega

theorem classify (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ) / b i))
    (slow : Tendsto (OriginCubic263.drop b) atTop (𝓝 0)) :
    ∃ q X G R, Data b q X G R ∧
      ((∃ m, 0 < E X m ∧ ∀ i ≥ m, E X i = E X m) ∨
      (∃ n g : ℕ, 0 < g ∧ 0 < change X n ∧ ∃ Y : ℕ → ℕ, ∀ i ≥ n,
        change X i = change X n ∧ X i = g*Y i ∧ Nat.Coprime (Y i) (Y (i+1)) ∧
        b i^2*Y i + Y (i+2) = (b i + b (i+1))*Y (i+1)) ∨
      Tendsto (scale b) atTop atTop) := by
  obtain ⟨k,Z,g,r,h,t⟩ := CubicTail263.necessary hb lim rat slow
  refine ⟨k,Z,g,r,h,?_⟩
  rcases t with ⟨m,pos,w,_⟩|⟨_,⟨m,pos,w,_⟩|top⟩
  · exact Or.inl ⟨m,pos,w⟩
  · obtain ⟨n,l,d,dp,Y,e⟩ := primitive h hb pos w
    refine Or.inr (Or.inl ⟨n,d,dp,by rwa [w n l],Y,fun i hi => ?_⟩)
    exact ⟨(w i (by omega)).trans (w n l).symm,e i hi⟩
  exact Or.inr (Or.inr top.2)

#print axioms certificate
#print axioms deepest
#print axioms elliptic
#print axioms incompatible
#print axioms classify
#print axioms primitive
#print axioms squares
#print axioms shift
#print axioms depressed
#print axioms pair
#print axioms obstruction
#print axioms finite
#print axioms quadratic
end CubicObstruction263
