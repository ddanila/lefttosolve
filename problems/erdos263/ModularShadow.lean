import ModularBlocks

/-! A single prime obstruction applies to every sequence that eventually
agrees with the given function of the index modulo this prime. -/
namespace ModularShadow263
open Filter Topology HistoryDecode263 ResiduePath263 ReducedSeries263

variable {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem reject {p : ℕ} (pr : p.Prime) (F : ZMod p → ZMod p)
    (shadow : ∀ᶠ i in atTop, (num b i : ZMod p) = F i)
    (t : ZMod p) (zero : F t = 0)
    (fail : ¬ walk (fun j => F (t+j))) : Irrational (∑' i, (1:ℝ)/b i) := by
  let _ : Fact p.Prime := ⟨pr⟩
  refine ModularBlocks263.periodic b hb lim pr (fun j => F (t+j)) (by simpa using zero) ?_ fail t.val ?_
  · intro j
    simp
  obtain ⟨N,ok⟩ := eventually_atTop.1 shadow
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [ok _ (by omega),Nat.cast_add,ZMod.natCast_zmod_val]

theorem adjacent {p : ℕ} (pr : p.Prime) (F : ZMod p → ZMod p)
    (shadow : ∀ᶠ i in atTop, (num b i : ZMod p) = F i)
    (t : ZMod p) (zero : F t = 0) (next : F (t+1) = 0) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  refine reject hb lim pr F shadow t zero ?_
  rintro ⟨z,c,_,ne,step⟩
  have x := (step 0 pr.pos).1
  exact ne (by simpa [zero,next] using x.symm)

theorem quadratic {p : ℕ} (pr : p.Prime) (a r c : ZMod p)
    (shadow : ∀ᶠ i in atTop, (num b i : ZMod p) = a*(i:ZMod p)^2+r*i+c)
    (unit : 2*a ≠ 0) (disc : a^2+4*a*c-r^2 = 0) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  let _ : Fact p.Prime := ⟨pr⟩
  let t := -(a+r)/(2*a)
  have e : 2*a*t + a + r = 0 := by
    unfold t
    rw [mul_div_cancel₀ _ unit]
    ring
  have z : a*t^2+r*t+c = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero unit unit)
    linear_combination a * disc + a * (2*a*t+r-a) * e
  refine adjacent hb lim pr (fun x => a*x^2+r*x+c) shadow t z ?_
  linear_combination z + e

theorem cubic {p : ℕ} (pr : p.Prime) (a r : ZMod p)
    (shadow : ∀ᶠ i in atTop, (num b i : ZMod p) = a*(i:ZMod p)^3+r*i)
    (sum : a+r = 0) : Irrational (∑' i, (1:ℝ)/b i) := by
  exact adjacent hb lim pr (fun x => a*x^3+r*x) shadow 0 (by simp) (by simpa using sum)

#print axioms reject
#print axioms adjacent
#print axioms quadratic
#print axioms cubic
end ModularShadow263
