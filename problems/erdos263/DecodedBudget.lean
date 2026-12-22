import EventBudget
import ModularReturn

/-! A five-height event for the reduced numerators recovered from inputs. -/
namespace DecodedBudget263
open Filter Joint263 EventBudget263 Topology ReducedSeries263

noncomputable def readHeight (b : ℕ → ℕ) (i : ℕ) : ℤ := HistoryDecode263.num b i

theorem events {b u v g U : ℕ → ℕ} (h : Orbit b u v g U) :
    ∃ᶠ i in atTop, (u i:ℤ) ≤ EventBudget263.cost (fun j => (u j:ℤ)) i := by
  let x (i : ℕ) : ℤ := u i
  intro no
  have slow : ∀ᶠ i in atTop, 2*u i ≤ 3*u (i+1) := by
    filter_upwards [no] with i hi
    have e : EventBudget263.cost x i < x i := lt_of_not_ge hi
    have l : |jump x i| ≤ size x i := le_trans (le_max_left _ _) (le_max_left _ _)
    have a : size x i ≤ size x i^3 := by
      have p := (abs_nonneg _).trans l
      rcases eq_or_lt_of_le p with t|t
      · rw [← t]; norm_num
      have := mul_nonneg (show 0 ≤ size x i-1 by omega) (sq_nonneg (size x i))
      nlinarith [show 1 ≤ size x i by omega]
    have w := (neg_le_abs _).trans (l.trans a)
    change -((u (i+1):ℤ)-u i) ≤ size x i^3 at w
    unfold EventBudget263.cost at e
    have t := abs_nonneg (EventRank263.d x i)
    change _ < (u i:ℤ) at e
    omega
  obtain ⟨N,ok⟩ := eventually_atTop.1 (ModularReturn263.stable h slow)
  apply EventBudget263.frequent (x := x) _ no
  intro z
  apply frequently_atTop.2
  intro m
  rcases h.alternative (z.natAbs+2) (max m N) with ⟨i,hi,e⟩ | ⟨i,hi,p,hp,_,_,_,_,dvd⟩
  · exact ⟨i,by omega,by unfold jump x; omega⟩
  rw [ok i (by omega)] at dvd
  have := Nat.le_of_dvd (by decide : 0 < 1) dvd
  have := Nat.le_self_pow (by decide : 2 ≠ 0) p
  omega

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (bound : ∀ᶠ i in atTop, EventBudget263.cost (readHeight b) i < readHeight b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨N,h⟩ := eventually_atTop.1 (HistoryDecode263.decoded hb lim o)
  apply events o
  filter_upwards [bound,eventually_ge_atTop N] with i e hi
  unfold EventBudget263.cost size jump EventRank263.d readHeight at e
  rw [(h i hi).1,(h (i+1) (by omega)).1,(h (i+2) (by omega)).1,
    (h (i+3) (by omega)).1,(h (i+4) (by omega)).1] at e
  exact e.not_ge

#print axioms events
#print axioms irrational
end DecodedBudget263
