import GapDecode
import Triples

/-! The signed, bounded test implies the earlier integral triple test
on each individual window. The reverse is needed only eventually. -/
namespace GapChain263
open Filter Topology GapDecode263 Joint263 ReducedSeries263

def accepts (b : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ s t, Hit b i s ∧ Hit b (i+1) t ∧ link b i s t

variable {b : ℕ → ℕ} {i : ℕ} {s t : Code}

open Classical in
noncomputable def readCode (b : ℕ → ℕ) (i : ℕ) : Code :=
  if h : ∃ s, Hit b i s then h.choose else ⟨0,1⟩

theorem read_eq (h : Hit b i s) : readCode b i = s := by
  have e : ∃ t, Hit b i t := ⟨s,h⟩
  rw [readCode,dif_pos e]
  exact unique e.choose_spec h

theorem bridge (a : accepts b i) :
    Triples263.good (b i) (b (i+1)) (b (i+2)) := by
  obtain ⟨s,t,h,j,w⟩ := a
  let u := (s.m:ℤ)-s.c
  let p := (s.m:ℤ)+s.rest b i
  let r := ((b (i+1):ℤ)+b (i+2))*p-(b (i+1):ℤ)^2*s.m
  have hs := h.close
  have hc := h.centered
  have h1 := le_abs_self s.c
  have h2 := le_abs_self (s.rest b i)
  have h3 := neg_le_abs (s.rest b i)
  have sm := h.pos
  have tm : (0:ℤ) < t.m := by exact_mod_cast j.pos
  have sb := h.big
  have sc := h.cap
  have tb := j.big
  rw [pow_succ] at tb
  have up : 0 < u := by unfold u; omega
  have pp : 0 < p := by unfold p; omega
  have pe : ((b i:ℤ)+b (i+1))*s.m = (b i:ℤ)^2*u+p := by
    unfold p u Code.rest SylvesterBridge263.gap
    ring
  have v : (t.m:ℤ)*(r-p) = p*t.rest b (i+1) := by
    unfold r
    have e : p*((t.m:ℤ)-t.c) = (s.m:ℤ)*t.m := by
      unfold p
      unfold link at w
      linear_combination w
    unfold Code.rest SylvesterBridge263.gap
    linear_combination (b (i+1):ℤ)^2*e
  have near : 2*|r-p| < p := by
    have e := congrArg abs v
    rw [abs_mul,abs_mul p,abs_of_pos tm,abs_of_pos pp] at e
    apply lt_of_mul_lt_mul_left _ tm.le
    linarith [mul_lt_mul_of_pos_left j.close pp]
  have bd : 2*p < b (i+1) := by unfold p; omega
  have h4 := le_abs_self (r-p)
  have h5 := neg_le_abs (r-p)
  have lt : p < 2*r ∧ 2*r < 3*p := by omega
  have rp : 0 < r := by omega
  have re : ((b (i+1):ℤ)+b (i+2))*p = (b (i+1):ℤ)^2*s.m+r := by unfold r; ring
  refine ⟨u.toNat,s.m,p.toNat,r.toNat,⟨by omega,sm,by omega,by omega,?_,?_⟩,
    ⟨sm,by omega,by omega,by omega,by omega,?_⟩,by omega,by omega⟩
  · unfold p; omega
  · zify
    rw [Int.toNat_of_nonneg up.le,Int.toNat_of_nonneg pp.le]
    exact pe
  zify
  rw [Int.toNat_of_nonneg pp.le,Int.toNat_of_nonneg rp.le]
  exact re

theorem deterministic {d : ℕ → ℕ} (a : accepts b i) (e : accepts d i)
    (x : b i = d i) (y : b (i+1) = d (i+1)) : b (i+2) = d (i+2) := by
  have h := bridge a
  rw [x,y] at h
  exact Triples263.deterministic _ _ _ _ h (bridge e)

variable (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem criterion : (¬ Irrational (∑' i, (1:ℝ)/b i)) ↔ ∀ᶠ i in atTop, accepts b i := by
  refine ⟨fun rat => ?_,fun ev => (Triples263.criterion b hb lim).mpr (ev.mono fun _ h => bridge h)⟩
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  have ev := hits o hb lim
  filter_upwards [ev,(tendsto_add_atTop_nat 1).eventually ev] with i h j
  exact ⟨_,_,h,j,linked o i⟩

theorem irrational (often : ∃ᶠ i in atTop, ¬ accepts b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  exact often (((criterion hb lim).mp rat).mono fun _ h => not_not.mpr h)

#print axioms read_eq
#print axioms bridge
#print axioms deterministic
#print axioms criterion
#print axioms irrational
end GapChain263
