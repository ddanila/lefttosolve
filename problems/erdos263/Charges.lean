import Sparse

/-! Charges read from isolated input pairs multiply across overlaps. -/
namespace Charges263
open Filter Topology Finset Triples263 Sparse263 ReducedSeries263

/-- A unit denominator is a free skip. -/
def visit (b h k : ℕ → ℕ) (L : ℝ) (i : ℕ) : Prop :=
  k i = 1 ∨ (0 < k i ∧ (k i).Coprime (h i) ∧ close (b i) (b (i+1)) (h i) (k i) (L^i))

def cost (b k : ℕ → ℕ) (i : ℕ) := Nat.gcd (k i) (b i ^ 2)

theorem propagate {b c u p t h k G : ℕ} (a : pair b c u p t)
    (du : G ∣ u) (dp : G ∣ p)
    (v : k = 1 ∨ (k.Coprime h ∧ u*k = p*h)) :
    G*k.gcd (b^2) ∣ p ∧ G*k.gcd (b^2) ∣ t := by
  have gp : 0 < G := Nat.pos_of_dvd_of_pos du a.1
  have kp : G*k ∣ p := by
    rcases v with rfl | ⟨cop,eq⟩
    · simpa using dp
    obtain ⟨x,hx⟩ := du
    obtain ⟨y,hy⟩ := dp
    rw [hx,hy,mul_assoc,mul_assoc] at eq
    have d : k ∣ y*h := (Nat.eq_of_mul_eq_mul_left gp eq) ▸ dvd_mul_left _ _
    obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_right d
    exact ⟨z,by rw [hy,hz,mul_assoc]⟩
  have d := dvd_trans (mul_dvd_mul (dvd_refl G) (Nat.gcd_dvd_left k (b^2))) kp
  refine ⟨d, ?_⟩
  have e : G*k.gcd (b^2) ∣ b^2*u := by
    rw [mul_comm (b^2)]
    exact mul_dvd_mul du (Nat.gcd_dvd_right _ _)
  exact (Nat.dvd_add_right e).mp (a.2.2.2.2.2 ▸ dvd_mul_of_dvd_right d (b+c))

theorem accumulate (b X h k : ℕ → ℕ) (m n : ℕ) (mn : m ≤ n)
    (step : ∀ i, m ≤ i → i < n → pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2)))
    (hit : ∀ i, m ≤ i → i < n → k i = 1 ∨
      ((k i).Coprime (h i) ∧ X i*k i = X (i+1)*h i)) :
    (∏ i ∈ Ico m n, cost b k i) ∣ X n ∧
    (∏ i ∈ Ico m n, cost b k i) ∣ X (n+1) := by
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨a,d⟩ := ih (fun i l r => step i l (by omega)) (fun i l r => hit i l (by omega))
    rw [prod_Ico_succ_top hn]
    exact propagate (step n hn (by omega)) a d (hit n hn (by omega))

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n))
    (L R : ℝ) (hl : 1 < L) (hr : 1 < R) :
    ∃ N, ∀ n ≥ N, ∀ h k : ℕ → ℕ, (∀ i, N ≤ i → i < n → visit b h k L i) →
      ((∏ i ∈ Ico N n, cost b k i : ℕ):ℝ) < R^n := by
  obtain ⟨X,xp,_,ratio,ev,_⟩ := observations b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ev.and ((subexp X xp ratio L hl).and (subexp X xp ratio R hr)))
  refine ⟨N, fun n hn h k hits => ?_⟩
  have step := fun i hi => (hN i hi).1
  have a := accumulate b X h k N n hn (fun i hi _ => step i hi) (by
    intro i hi r
    rcases hits i hi r with one | ⟨pk,cop,test⟩
    · exact Or.inl one
    exact Or.inr ⟨cop, matchRatio (step i hi) (hN i hi).2.1 pk test⟩)
  exact lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (xp _) a.2) (hN n hn).2.2

#print axioms propagate
#print axioms accumulate
#print axioms necessary
end Charges263
