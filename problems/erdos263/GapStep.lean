import GapChain

/-! Exact prediction on a single accepted window, including cancellation.
The unit grid also gives finite paths that pass all the tests. -/
namespace GapStep263
open GapDecode263 GapChain263

variable {b : ℕ → ℕ} {i : ℕ} {s t : Code}

theorem content (h : Hit b i s) :
    Int.gcd ((s.m:ℤ)+s.rest b i) (s.rest b i) = s.m.gcd (b i^2) := by
  rw [Int.gcd_add_self_left]
  unfold Code.rest
  rw [Int.gcd_sub_mul_right_right,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_natCast,Nat.gcd_comm,
    h.cop.gcd_mul_right_cancel,Nat.gcd_comm]

theorem predict (h : Hit b i s) (j : Hit b (i+1) t) (w : link b i s t) :
    let d : ℤ := s.m.gcd (b i^2)
    d*t.c = s.rest b i ∧ d*t.m = (s.m:ℤ)+s.rest b i := by
  let a := (s.m:ℤ)+s.rest b i
  have ap : 0 < a := by
    have := h.close
    have := neg_le_abs (s.rest b i)
    unfold a
    omega
  have e : s.rest b i * (t.m:ℤ) = a*t.c := by
    unfold link at w
    unfold a
    linear_combination w
  have co : Int.gcd (t.m:ℤ) t.c = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact j.cop.symm
  have m : (s.m.gcd (b i^2):ℤ)*t.m = a := by
    have z := Int.gcd_mul_right a (t.m:ℤ) (s.rest b i)
    rw [e,Int.gcd_mul_left,co,mul_one,Int.natAbs_natCast] at z
    rw [← content h,← Nat.cast_mul]
    change ((Int.gcd a (s.rest b i) * t.m:ℕ):ℤ) = a
    rw [← z,Int.natCast_natAbs,abs_of_pos ap]
  refine ⟨?_,m⟩
  apply mul_right_cancel₀ (by exact_mod_cast j.pos.ne' : (t.m:ℤ) ≠ 0)
  rw [e,← m]
  ring

/-- An edge on a clean grid with numerator increment one. -/
def grid (b : ℕ → ℕ) (i u v : ℕ) : Prop :=
  b i*u = v+(u+1) ∧ b (i+1)*(u+1) = b i*v+(u+2)

def unitCode (u : ℕ) : Code := ⟨1,u+1⟩

theorem unitRest {u v : ℕ} (a : grid b i u v) : (unitCode u).rest b i = 1 := by
  obtain ⟨l,r⟩ := a
  zify at l r
  simp only [unitCode, Code.rest, SylvesterBridge263.gap, Nat.cast_add, Nat.cast_one]
  linear_combination r - (b i:ℤ)*l

theorem unitHit {u v : ℕ} (a : grid b i u v) (lo : 2 ≤ u) (cap : u+1 < 2^i)
    (big : 2*2^i < b i) : Hit b i (unitCode u) := by
  refine ⟨big,Nat.succ_pos _,cap,by simp [unitCode],by simp [unitCode],?_,?_⟩
  · simp [unitCode]; omega
  rw [unitRest a]
  simp [unitCode]; omega

theorem gridPass {u v : ℕ} (a : grid b i u v) (d : grid b (i+1) (u+1) (b i*v))
    (lo : 2 ≤ u) (cap : u+1 < 2^i)
    (big : 2*2^i < b i) (next : 2*2^(i+1) < b (i+1)) : accepts b i := by
  refine ⟨_,_,unitHit a lo cap big,unitHit d (by omega) (by rw [pow_succ]; omega) next,?_⟩
  unfold link
  rw [unitRest a]
  simp [unitCode]

#print axioms content
#print axioms predict
#print axioms unitRest
#print axioms unitHit
#print axioms gridPass
end GapStep263
