import HalfHistory

/-! Local arithmetic for an alternating height tail. The second modulus can
be initialized one step later, independently of the first. -/
namespace Alternator263

theorem flip {b c x y M : ℕ} (e : (b+c)*y = (b^2+1)*x)
    (yp : 0 < y) (d : y*M ∣ b^2+1) : M ∣ b+c ∧ M ∣ c^2+1 := by
  have a : M ∣ b+c := by
    apply Nat.dvd_of_mul_dvd_mul_left yp
    rw [mul_comm y (b+c),e]
    exact dvd_mul_of_dvd_left d _
  have f : M ∣ b^2+1 := dvd_trans (dvd_mul_left _ _) d
  have r : M ∣ (c^2+1)+2*b*(b+c) := by
    rw [show (c^2+1)+2*b*(b+c) = (b^2+1)+(b+c)*(b+c) by ring]
    exact dvd_add f (dvd_mul_of_dvd_left a _)
  exact ⟨a,(Nat.dvd_add_left (dvd_mul_of_dvd_right a _)).mp r⟩

theorem two {b c d x y k : ℕ} (e : (b+c)*y = (b^2+1)*x)
    (f : (c+d)*x = (c^2+1)*y) (yp : 0 < y)
    (co : x.Coprime y) (loss : y*y^k ∣ b^2+1) :
    y^k ∣ d^2+1 := by
  let M := y^k
  have h := (flip e yp loss).2
  have cop := (co.pow_right k).symm
  have a : M ∣ c+d := cop.dvd_of_dvd_mul_right (by rw [f]; exact dvd_mul_of_dvd_left h _)
  have r : M ∣ (d^2+1)+2*c*(c+d) := by
    rw [show (d^2+1)+2*c*(c+d) = (c^2+1)+(c+d)*(c+d) by ring]
    exact dvd_add h (dvd_mul_of_dvd_left a _)
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right a _)).mp r

/-- Once alternating edges are integral, the reserve at one phase
pays for the next visit to that same phase. -/
theorem visits (b : ℕ → ℕ) {x y : ℕ} (yp : 0 < y) (co : x.Coprime y)
    (k : ℕ) (init : y^k ∣ b 0 ^ 2+1)
    (ev : ∀ i < k, (b (2*i)+b (2*i+1))*y = (b (2*i)^2+1)*x)
    (od : ∀ i < k, (b (2*i+1)+b (2*i+2))*x = (b (2*i+1)^2+1)*y) :
    ∀ i ≤ k, y^(k-i) ∣ b (2*i)^2+1 := by
  intro i
  induction i with
  | zero => intro _; simpa using init
  | succ i ih =>
    intro le
    have d := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega, pow_succ'] at d
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact two (ev i le) (od i le) yp co d

#print axioms flip
#print axioms two
#print axioms visits
end Alternator263
