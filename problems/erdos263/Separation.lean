import Sparse

/-! Compare the raw square ratios at two widely separated visits. -/
namespace Separation263
open Filter Topology Triples263 ReducedSeries263

noncomputable def slope (b c : ℕ) : ℝ := (c:ℝ)/(b:ℝ)^2

private theorem offset {b c u p t : ℕ} (a : pair b c u p t) (big : 4 ≤ b) :
    1/(2*(b:ℝ)) < (u:ℝ)/p - slope b c ∧ (u:ℝ)/p - slope b c < 1/(b:ℝ) := by
  obtain ⟨_,hp,_,ht,bound,eq⟩ := a
  have x : (0:ℝ) < p := by exact_mod_cast hp
  have y : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have f : (t:ℝ) < 2*p := by exact_mod_cast bound
  have e : ((b:ℝ)+c)*p = (b:ℝ)^2*u+t := by exact_mod_cast eq
  have v := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ b by exact_mod_cast big) x.le
  have w : (0:ℝ) < t := by exact_mod_cast ht
  unfold slope
  constructor <;> field_simp <;> linarith

theorem separate {b c u p t d e v q w : ℕ}
    (a : pair b c u p t) (f : pair d e v q w)
    (big : 4 ≤ b) (far : 4*b ≤ d) (small : 2*p*q ≤ b) :
    1/(4*(b:ℝ)) < |slope b c - slope d e| := by
  obtain ⟨l,r⟩ := offset a big
  obtain ⟨j,k⟩ := offset f (by omega)
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have pp : (0:ℝ) < p := by exact_mod_cast a.2.1
  have qp : (0:ℝ) < q := by exact_mod_cast f.2.1
  have d1 : 1/(d:ℝ) ≤ 1/(4*(b:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast far)
  have d2 : 1/(2*(b:ℝ)) = 2*(1/(4*(b:ℝ))) := by ring
  have d3 : 1/(b:ℝ) = 4*(1/(4*(b:ℝ))) := by ring
  by_contra! h
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have lt : (v:ℝ)/q < (u:ℝ)/p := by linarith
  have int : v*p+1 ≤ u*q := by
    exact_mod_cast (div_lt_div_iff₀ qp pp).mp lt
  have step : 1/((p:ℝ)*q) ≤ (u:ℝ)/p - (v:ℝ)/q := by
    have e : (v:ℝ)*p+1 ≤ (u:ℝ)*q := by exact_mod_cast int
    field_simp
    linarith
  have cap : 2/(b:ℝ) ≤ 1/((p:ℝ)*q) := by
    rw [div_le_div_iff₀ bp (by positivity)]
    have e : 2*(p:ℝ)*q ≤ b := by exact_mod_cast small
    linarith
  have zero : 0 < 1/(4*(b:ℝ)) := by positivity
  have pd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have tpos : 0 < 1/(2*(d:ℝ)) := by positivity
  rw [show (2:ℝ)/b = 2*(1/(b:ℝ)) by ring] at cap
  linarith

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (L : ℝ) (hl : 1 < L)
    (hits : ∀ N, ∃ n ≥ N, ∃ m > n, 4 ≤ b n ∧ 4*b n ≤ b m ∧
      2*L^(n+m) ≤ b n ∧
      |slope (b n) (b (n+1)) - slope (b m) (b (m+1))| ≤ 1/(4*(b n:ℝ))) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨X,xp,_,ratio,ev,_⟩ := observations b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ev.and (Sparse263.subexp X xp ratio L hl))
  obtain ⟨n,hn,m,hm,big,far,size,near⟩ := hits N
  obtain ⟨a,p⟩ := hN n hn
  obtain ⟨f,q⟩ := hN m (by omega)
  apply (separate a f big far _).not_ge near
  suffices 2*(X (n+1):ℝ)*X (m+1) ≤ b n by exact_mod_cast this
  rw [pow_add] at size
  have lp : 0 < L := by linarith
  linarith [mul_le_mul p.le q.le (by positivity) (pow_pos lp n).le]

#print axioms separate
#print axioms irrational
end Separation263
