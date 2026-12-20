import Frontier

/-! A fixed starting triple has at most one continuation in the bands.
Input convergence alone is enough in the converse. -/
namespace Seed263
open Filter Topology Frontier263 Triples263 ReducedSeries263

def path (b X : ℕ → ℕ) (n : ℕ) := ∀ k, window b X n k

theorem single {b c e u p t s : ℕ}
    (a : pair b c u p t) (d : pair b e u p s)
    (tl : 7*p ≤ 8*t) (th : 8*t ≤ 9*p)
    (sl : 7*p ≤ 8*s) (sh : 8*s ≤ 9*p) : c = e ∧ t = s := by
  obtain ⟨_,hp,_,_,_,x⟩ := a
  have y := d.2.2.2.2.2
  rw [add_mul] at x y
  rcases lt_trichotomy c e with l|l|l
  · have := Nat.mul_le_mul_right p (show c+1 ≤ e from l)
    rw [add_mul,one_mul] at this
    omega
  · subst e; exact ⟨rfl,by omega⟩
  · have := Nat.mul_le_mul_right p (show e+1 ≤ c from l)
    rw [add_mul,one_mul] at this
    omega

theorem unique {b X c Y : ℕ → ℕ} {n : ℕ}
    (p : path b X n) (q : path c Y n)
    (h : b n = c n) (e : X n = Y n) (f : X (n+1) = Y (n+1)) :
    ∀ i ≥ n, b i = c i ∧ X i = Y i ∧ X (i+1) = Y (i+1) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨h,e,f⟩
  | succ i hi ih =>
    have a := (p (i+1)).1.2 i hi (by omega)
    have d := (q (i+1)).1.2 i hi (by omega)
    obtain ⟨_,l,r⟩ := (p (i+1)).2.2.2 (i+1) (by omega) (by omega)
    obtain ⟨_,v,w⟩ := (q (i+1)).2.2.2 (i+1) (by omega) (by omega)
    rw [ih.1,ih.2.1,ih.2.2] at a
    rw [ih.2.2] at l r
    obtain ⟨z,t⟩ := single a d l r v w
    exact ⟨z,ih.2.2,t⟩

theorem rational {b X : ℕ → ℕ} {n : ℕ} (p : path b X n)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    ¬ Irrational (∑' i, (1:ℝ) / b i) := by
  apply (criterion b hb lim).mpr
  filter_upwards [eventually_ge_atTop n] with i hi
  have a := (p (i+2)).1.2 i hi (by omega)
  have d := (p (i+2)).1.2 (i+1) (by omega) (by omega)
  obtain ⟨_,l,r⟩ := (p (i+2)).2.2.2 (i+2) (by omega) (by omega)
  have t := a.2.2.2.1
  exact ⟨X i,X (i+1),X (i+2),X (i+2+1),a,d,by omega,by omega⟩

/-- An equivalence for the unrestricted question. Failure of convergence
is sufficient even for a seed surviving every finite window. -/
theorem target :
    (∀ b : ℕ → ℕ, (∀ i, 0 < b i) → Tendsto (fun i => A i / b i) atTop (𝓝 1) →
      Irrational (∑' i, (1:ℝ) / b i)) ↔
    ∀ N : ℕ, ∃ n ≥ N, ∀ b X, (∀ i, 0 < b i) → path b X n →
      ¬ Tendsto (fun i => A i / b i) atTop (𝓝 1) := by
  constructor
  · exact fun h N => ⟨N,le_rfl,fun b X hb p lim => rational p hb lim (h b hb lim)⟩
  · intro test b hb lim
    by_contra rat
    obtain ⟨X,h⟩ := Frontier263.necessary b hb lim rat
    obtain ⟨N,fromN⟩ := eventually_atTop.1 h
    obtain ⟨n,hn,stop⟩ := test N
    exact stop b X hb (fun k => (fromN n hn k).1) lim

#print axioms single
#print axioms unique
#print axioms rational
#print axioms target
end Seed263
