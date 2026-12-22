import ResiduePath

/-! The two exceptional quadratic words complete the monic case. -/
namespace MonicHeight263
open Filter Topology Polynomial Joint263 ReducedSeries263 HistoryDecode263

variable {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

/-- Consecutive values must be coprime at every integer argument, even
before the decoded profile starts. -/
theorem consecutive (rat : ¬ Irrational (∑' i, (1:ℝ)/b i))
    (P : ℤ[X]) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval (i:ℤ))
    (t d : ℤ) (x : d ∣ P.eval t) (y : d ∣ P.eval (t+1)) : d.natAbs = 1 := by
  by_contra no
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd no
  have pd : (p:ℤ) ∣ d := Int.natAbs_dvd_natAbs.mp (by simpa using dv)
  obtain ⟨a,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨N,ok⟩ := eventually_atTop.1 ((decoded hb lim o).and eq)
  obtain ⟨m,hm,cong⟩ := ModularReturn263.residue p N pr.pos t
  have atArg (j : ℕ) (rt : d ∣ P.eval (t+j)) : p ∣ a (m+j) := by
    have z := (show (p:ℤ) ∣ (m:ℤ)+j-(t+j) by simpa using cong).trans
      (sub_dvd_eval_sub _ _ P)
    have e := (dvd_sub_left (pd.trans rt)).mp z
    obtain ⟨obs,val⟩ := ok (m+j) (by omega)
    rw [← Nat.cast_add,← val,obs.1] at e
    exact_mod_cast e
  have left : p ∣ a m := atArg 0 (by simpa)
  have right : p ∣ a (m+1) := atArg 1 (by simpa)
  have pv := (Nat.dvd_add_left (dvd_mul_of_dvd_right right (g m))).mp
    (show p ∣ v m + g m*a (m+1) by rw [← (o.move m).2.1]; exact dvd_mul_of_dvd_right left _)
  have e := Nat.dvd_gcd left pv
  rw [(o.data m).1.gcd_eq_one] at e
  exact pr.not_dvd_one e

theorem evenCase (s c : ℤ)
    (eq : ∀ᶠ i in atTop, (num b i:ℤ) = ((i:ℤ)+s)^2+c) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  let P : ℤ[X] := (X+C s)^2+C c
  have e : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval (i:ℤ) := by simpa [P] using eq
  by_contra rat
  have l := consecutive hb lim rat P e (2*c-s) (4*c+1)
    ⟨c,by simp [P]; ring⟩ ⟨c+1,by simp [P]; ring⟩
  have zero : c = 0 := by omega
  exact rat (ModularReturn263.root hb lim P e (-s) (by simp [P,zero]))

theorem oddCase (s c : ℤ)
    (eq : ∀ᶠ i in atTop, (num b i:ℤ) = ((i:ℤ)+s)^2+(i+s)+c) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  let P : ℤ[X] := (X+C s)^2+(X+C s)+C c
  have e : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval (i:ℤ) := by simpa [P] using eq
  by_contra rat
  have l := consecutive hb lim rat P e (-1-s) c
    ⟨1,by simp [P]⟩ ⟨1,by simp [P]; ring⟩
  rcases (show c = 1 ∨ c = -1 by omega) with rfl|rfl
  · exact rat (ResiduePath263.quadratic hb lim s eq)
  exact rat (ResiduePath263.minusOne hb lim s (by simpa [sub_eq_add_neg] using eq))

theorem irrational (a c : ℤ)
    (eq : ∀ᶠ i in atTop, (num b i:ℤ) = (i:ℤ)^2+a*i+c) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  let s := a/2
  rcases (show a = 2*s ∨ a = 2*s+1 by unfold s; omega) with l|l
  · apply evenCase hb lim s (c-s^2)
    filter_upwards [eq] with i hi
    rw [hi]
    linear_combination (i:ℤ)*l
  apply oddCase hb lim s (c-s^2-s)
  filter_upwards [eq] with i hi
  rw [hi]
  linear_combination (i:ℤ)*l

#print axioms consecutive
#print axioms evenCase
#print axioms oddCase
#print axioms irrational
end MonicHeight263
