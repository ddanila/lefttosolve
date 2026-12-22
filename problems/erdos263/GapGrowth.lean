import GapChain

/-! A common divisor of the square and the signed gap must fit in the
nonzero remainder. Its growth is subexponential in the index. -/
namespace GapGrowth263
open Filter Finset Topology GapDecode263 GapChain263 Joint263 ReducedSeries263 SylvesterBridge263

def shared (b : ℕ → ℕ) (i : ℕ) := (b i^2).gcd (gap b i).natAbs

theorem bound {b : ℕ → ℕ} {i : ℕ} {s t : Code}
    (h : Hit b i s) (j : Hit b (i+1) t) (w : link b i s t) :
    2*shared b i < s.m := by
  have ne : s.rest b i ≠ 0 := by
    intro eq
    unfold link at w
    rw [eq,zero_mul] at w
    exact mul_ne_zero (by exact_mod_cast h.pos.ne') j.ne w.symm
  have a : (shared b i:ℤ) ∣ (b i:ℤ)^2 := by
    exact_mod_cast (show shared b i ∣ b i^2 from Nat.gcd_dvd_left _ _)
  have c : (shared b i:ℤ) ∣ gap b i := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_right _ _)
  have d : (shared b i:ℤ) ∣ s.rest b i :=
    dvd_sub (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left c _)
  have small := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr d)
  rw [Int.natAbs_natCast] at small
  have top : 2*(s.rest b i).natAbs < s.m := by
    have r := h.close
    rw [← Int.natCast_natAbs] at r
    exact_mod_cast r
  omega

variable {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
  (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem subexponential (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) (k : ℕ) :
    ∀ᶠ i in atTop, (2*shared b i)^k < 2^i := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  have e := hits o hb lim
  filter_upwards [e,(tendsto_add_atTop_nat 1).eventually e,Horizon263.prefixSmall o k] with i h j top
  rw [prod_range_succ,mul_assoc] at top
  have a : 2*shared b i < g i*u (i+1) := bound h j (linked o i)
  exact (Nat.pow_le_pow_left (a.le.trans (Nat.le_mul_of_pos_left _
    (show 0 < ∏ j ∈ range i, g j from prod_pos fun l _ => (o.move l).1))) k).trans_lt top

theorem irrational (k : ℕ) (often : ∃ᶠ i in atTop, 2^i ≤ (2*shared b i)^k) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  exact often ((subexponential hb lim rat k).mono fun _ h => h.not_ge)

theorem forward (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) :
    ∀ᶠ i in atTop, let s := readCode b i
                   let t := readCode b (i+1)
                   let d := s.m.gcd (b i^2)
                   t.c = s.rest b i / d ∧ (t.m:ℤ) = (s.m:ℤ)/d + t.c := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  have e := hits o hb lim
  filter_upwards [e,(tendsto_add_atTop_nat 1).eventually e] with i h j
  dsimp only
  rw [read_eq h,read_eq j]
  obtain ⟨_,_,gd,dm,dc⟩ := recover o i
  rw [gd,dc,← Int.natCast_ediv,dm]
  simp [actual,SignedDivision263.carryInt]

#print axioms bound
#print axioms subexponential
#print axioms irrational
#print axioms forward
end GapGrowth263
