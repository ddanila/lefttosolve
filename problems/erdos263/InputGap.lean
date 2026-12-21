import Horizon

/-! A sufficient irrationality test using separated inputs alone.
Reconstruction works modulo every divisor of the entire preceding product. -/
namespace InputGap263
open Filter Finset Joint263 Topology ReducedSeries263

def Near (B M r : ℕ) := B ≡ r [MOD M] ∨ M ∣ B+r

lemma reconstruct {B M x y a c : ℕ} (e : B*x ≡ y [MOD M])
    (t : a*B ≡ c [MOD M]) (small : a*y < M) (short : c*x < M) :
    a*y = c*x := by
  have z := (e.mul_left a).symm
  rw [← mul_assoc] at z
  exact (z.trans (t.mul_right x)).eq_of_lt_of_lt small short

lemma separate {B M x y r : ℕ} (e : B*x ≡ y [MOD M]) (yp : 0 < y)
    (bound : y < 2*x) (ne : y ≠ x) (t : Near B M r) : M ≤ (r+2)*x := by
  by_contra! small
  rw [add_mul] at small
  rcases t with pos | neg
  · have eq := reconstruct (a := 1) e (by simpa using pos : 1*B ≡ r [MOD M])
      (by omega) (by omega)
    rw [one_mul] at eq
    rcases lt_trichotomy r 1 with l|l|l
    · rw [show r=0 by omega,zero_mul] at eq; omega
    · rw [l,one_mul] at eq; exact ne eq
    have := Nat.mul_le_mul_right x (show 2 ≤ r by omega)
    omega
  have dv : M ∣ y+r*x := by
    apply ((e.add_right (r*x)).dvd_iff (dvd_refl M)).mp
    rw [← add_mul]
    exact dvd_mul_of_dvd_left neg _
  have := Nat.le_of_dvd (by omega : 0 < y+r*x) dv
  omega

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem witnesses (k : ℕ) :
    ∀ᶠ j in atTop, ∃ x y : ℕ, 0 < y ∧ y < 2*x ∧ y ≠ x ∧ x^k < 2^j ∧
      ∀ M : ℕ, M ∣ ∏ i ∈ range j, b i → b j*x ≡ y [MOD M] := by
  let G (j : ℕ) := ∏ i ∈ range j, g i
  let X (j : ℕ) := G j * u j
  have gp (j : ℕ) : 0 < G j := prod_pos fun i _ => (h.move i).1
  have xp (j : ℕ) : 0 < X j := Nat.mul_pos (gp _) (Nat.pos_of_mul_pos_right
    (show 0 < u j*U j from h.flow.hp _))
  have eq (j : ℕ) : X (j+1) = G j * (g j*u (j+1)) := by
    unfold X G; rw [prod_range_succ,mul_assoc]
  have den (j : ℕ) : G j * v j = v 0 * ∏ i ∈ range j, b i := by
    induction j with
    | zero => simp [G]
    | succ j ih =>
      rw [prod_range_succ,← mul_assoc,← ih,show G (j+1) = G j*g j from prod_range_succ _ _,
        mul_assoc,← (h.move j).2.2]
      ring
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Horizon263.prefixSmall h k)
  filter_upwards [eventually_gt_atTop N,PrimeCollapse263.rateBound h,
    h.escape.eventually (eventually_gt_atTop 1)] with j late rate large
  have bd : g j*u (j+1) < 2*u j := by have := rate j le_rfl; omega
  refine ⟨X j,X (j+1),xp _,?_,?_,?_,?_⟩
  · rw [eq,mul_comm 2,show X j = G j*u j from rfl,mul_assoc,mul_comm (u j)]
    exact Nat.mul_lt_mul_of_pos_left bd (gp j)
  · rw [eq]
    intro same
    have a := Nat.eq_of_mul_eq_mul_left (gp j) (show G j*(g j*u (j+1)) = G j*u j from same)
    have f := (h.move j).2.1
    rw [a] at f
    have dv : u j ∣ v j := (Nat.dvd_add_left (dvd_refl _)).mp (f ▸ dvd_mul_left _ _)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) large)
      ((h.data j).1 ▸ Nat.dvd_gcd (dvd_refl _) dv)
  · have z : X (j-1+1)^k < 2^(j-1) := hN (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at z
    exact z.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro M dv
  rw [eq,show X j = G j*u j from rfl,mul_left_comm,(h.move j).2.1,mul_add,den]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv (v 0))).add_right
    (G j * (g j*u (j+1)))

theorem gap (k : ℕ) : ∀ᶠ j in atTop, ∀ M r : ℕ, M ∣ ∏ i ∈ range j, b i →
    Near (b j) M r → M^k < (r+2)^k * 2^j := by
  filter_upwards [witnesses h k] with j hj M r dv near
  obtain ⟨x,y,p,bd,ne,s,mod⟩ := hj
  have a := Nat.pow_le_pow_left (separate (mod M dv) p bd ne near) k
  rw [mul_pow] at a
  exact a.trans_lt (Nat.mul_lt_mul_of_pos_left s (by positivity))

omit h in
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (k : ℕ)
    (visits : ∀ N : ℕ, ∃ j ≥ N, ∃ M r : ℕ, M ∣ ∏ i ∈ range j, b i ∧
      Near (b j) M r ∧ (r+2)^k * 2^j ≤ M^k) :
    Irrational (∑' i, (1:ℝ) / b i) := by
  by_contra rat
  obtain ⟨_,_,_,_,orb⟩ := Joint263.necessary b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (gap orb k)
  obtain ⟨j,jn,M,r,dv,near,le⟩ := visits N
  exact le.not_gt (hN j jn M r dv near)

#print axioms reconstruct
#print axioms separate
#print axioms witnesses
#print axioms gap
#print axioms irrational
end InputGap263
