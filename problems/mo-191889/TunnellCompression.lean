import Mathlib

namespace LTS.MO191889

abbrev Triple := ℤ × ℤ × ℤ

/-- The signed lattice points counted after halving Tunnell's two even forms. -/
def ternary (b w : ℕ) (P : ℤ → Prop) : Set Triple :=
  {u | 4 * u.1^2 + u.2.1^2 + (8 * w : ℤ) * u.2.2^2 = b ∧ P u.2.2}

/-- Compression sends a signed odd ordinate to a signed triangular index. -/
def compressed (b w : ℕ) (P : ℤ → Prop) : Set Triple :=
  {u | 2 * u.1^2 + u.2.1 * (u.2.1 + 1) / 2 + (w : ℤ) * u.2.2^2 =
    ((b - 1) / 8 : ℕ) ∧ P u.2.2}

private theorem parity_of_ternary (x y z b w : ℤ) (hb : b % 8 = 1)
    (eq : 4*x^2 + y^2 + 8*w*z^2 = b) : x % 2 = 0 ∧ y % 2 = 1 := by
  have tab : ∀ i j : Fin 8, (4*(i.val:ℤ)^2+(j.val:ℤ)^2)%8=1 →
      (i.val:ℤ)%2=0 ∧ (j.val:ℤ)%2=1 := by decide
  have ha (u : ℤ) : 0 ≤ u % 8 := Int.emod_nonneg _ (by decide)
  have hz (u : ℤ) : u % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have lift (u : ℤ) : ((u % 8).toNat : ℤ) = u % 8 := Int.toNat_of_nonneg (ha u)
  have congr : (4*(x%8)^2+(y%8)^2)%8=1 := by
    have r := congrArg (fun t : ℤ => t % 8) eq
    rw [hb] at r
    have zzero : (8*w*z^2)%8=0 := by
      exact Int.emod_eq_zero_of_dvd ⟨w*z^2, by ring⟩
    rw [Int.add_emod (4*x^2+y^2) (8*w*z^2), zzero, add_zero, Int.emod_emod] at r
    have modX := ((Int.mod_modEq x 8).pow 2).mul_left 4
    have modY := (Int.mod_modEq y 8).pow 2
    have rr : 4*x^2+y^2 ≡ 1 [ZMOD 8] := by
      simpa [Int.ModEq] using r
    simpa [Int.ModEq] using (modX.add modY).trans rr
  have h := tab ⟨(x%8).toNat,by omega⟩ ⟨(y%8).toNat,by omega⟩
  simp only [lift, Int.emod_emod_of_dvd _ (show (2:ℤ) ∣ 8 by decide)] at h
  exact h congr

private theorem triangle_mul (j : ℤ) : 2 * (j*(j+1)/2) = j*(j+1) := by
  have ev : (2 : ℤ) ∣ j*(j+1) := by
    rcases Int.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact ⟨k*(j+1),by rw [hk];ring⟩
    · exact ⟨j*(k+1),by rw [hk];ring⟩
  omega

/-- The compressed indexing used by the numerical sieve preserves the exact count. -/
theorem ncard_ternary_eq_compressed (b w : ℕ) (hb : b % 8 = 1) (P : ℤ → Prop) :
    (ternary b w P).ncard = (compressed b w P).ncard := by
  have radix : 8 * (((b-1)/8 : ℕ) : ℤ) + 1 = b := by omega
  refine Set.ncard_congr (fun ⟨x,y,z⟩ _ => (x/2,(y-1)/2,z)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ ⟨eq,hP⟩
    change 4*x^2+y^2+8*(w:ℤ)*z^2=b at eq
    obtain ⟨hx,hy⟩ := parity_of_ternary x y z b w (by exact_mod_cast hb) eq
    refine ⟨?_, hP⟩
    change 2*(x/2)^2 + ((y-1)/2)*((y-1)/2+1)/2 + (w:ℤ)*z^2 = _
    have xeq : x=2*(x/2) := by omega
    have yeq : y=2*((y-1)/2)+1 := by omega
    conv at eq => lhs; rw [xeq, yeq]
    have scaled : 8*(2*(x/2)^2 + ((y-1)/2)*((y-1)/2+1)/2 + (w:ℤ)*z^2)
        = 8*(((b-1)/8 : ℕ) : ℤ) := by
      linear_combination eq - radix + 4*triangle_mul ((y-1)/2)
    omega
  · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ ⟨eq,hP⟩ ⟨eq',hP'⟩ h
    change 4*x^2+y^2+8*(w:ℤ)*z^2=b at eq
    change 4*x'^2+y'^2+8*(w:ℤ)*z'^2=b at eq'
    obtain ⟨hx,hy⟩ := parity_of_ternary x y z b w (by exact_mod_cast hb) eq
    obtain ⟨hx',hy'⟩ := parity_of_ternary x' y' z' b w (by exact_mod_cast hb) eq'
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega,by omega,h.2.2⟩
  · rintro ⟨v,j,z⟩ ⟨eq,hP⟩
    refine ⟨(2*v,2*j+1,z), ⟨?_,hP⟩, ?_⟩
    · change 2*v^2+j*(j+1)/2+(w:ℤ)*z^2 = _ at eq
      change 4*(2*v)^2+(2*j+1)^2+8*(w:ℤ)*z^2=b
      linear_combination 8*eq + radix - 4*triangle_mul j
    · simp only [Prod.mk.injEq]
      exact ⟨by omega,by omega,trivial⟩

/-- The two original even forms have weights four and one after compression. -/
theorem even_count_compression (b w : ℕ) (hb : b % 8 = 1) :
    {u : Triple | (2*b : ℕ) = (8*u.1^2 + 2*u.2.1^2 + (16*w : ℤ)*u.2.2^2)}.ncard =
      (compressed b w (fun _ => True)).ncard := by
  rw [← ncard_ternary_eq_compressed b w hb]
  congr 1
  ext ⟨x,y,z⟩
  simp only [Set.mem_ofPred_eq, ternary, and_true]
  push_cast
  constructor <;> intro eq <;> linarith only [eq]

open Finset Polynomial
open scoped BigOperators

private noncomputable def box (b : ℕ) : Finset ℤ := Icc (-(2*(b:ℤ)+1)) (2*(b:ℤ)+1)

private def triangle (j : ℤ) : ℕ := (j*(j+1)/2).toNat

private theorem triangle_cast (j : ℤ) : (triangle j : ℤ) = j*(j+1)/2 := by
  apply Int.toNat_of_nonneg
  apply Int.ediv_nonneg _ (by decide)
  by_cases h : 0 ≤ j
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem abs_sq (x : ℤ) : (x.natAbs : ℤ)^2 = x^2 := by
  rw [Int.natCast_natAbs, sq_abs]

private def degree (u : Triple) : ℕ :=
  2*u.1.natAbs^2 + triangle u.2.1 + u.2.2.natAbs^2

private theorem degree_match (b : ℕ) (u : Triple) (P : ℤ → Prop) :
    u ∈ compressed b 1 P ↔ degree u = (b-1)/8 ∧ P u.2.2 := by
  suffices (degree u : ℤ) = 2*u.1^2 + u.2.1*(u.2.1+1)/2 + u.2.2^2 by
    exact_mod_cast (show _ ↔ (degree u : ℤ) = (((b-1)/8 : ℕ) : ℤ) ∧ P u.2.2 by
      rw [this]
      simp [compressed])
  simp [degree, triangle_cast]

private theorem degree_in_box (b : ℕ) (u : Triple) (h : degree u = (b-1)/8) :
    u ∈ box b ×ˢ (box b ×ˢ box b) := by
  obtain ⟨v,j,z⟩ := u
  have eq := congrArg (fun x : ℕ => (x:ℤ)) h
  simp only [degree, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow, abs_sq] at eq
  have bound : (((b-1)/8 : ℕ) : ℤ) ≤ b := by omega
  have hv : v^2 ≤ (b:ℤ) := by have := Int.natCast_nonneg (triangle j); nlinarith [sq_nonneg z]
  have hz : z^2 ≤ (b:ℤ) := by have := Int.natCast_nonneg (triangle j); nlinarith [sq_nonneg v]
  have hj : (triangle j : ℤ) ≤ b := by nlinarith [sq_nonneg v, sq_nonneg z]
  have jt : 2*(triangle j : ℤ) = j*(j+1) := by rw [triangle_cast, triangle_mul]
  have jl : -(2*(b:ℤ)+1) ≤ j := by
    by_cases h : -1 ≤ j
    · omega
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show j+1 ≤ 0 by omega)
        (show j+1 ≤ 0 by omega)]
  have ju : j ≤ 2*(b:ℤ)+1 := by
    by_cases h : j ≤ 0
    · omega
    · nlinarith [sq_nonneg j]
  simp only [mem_product, box, mem_Icc]
  exact ⟨⟨by nlinarith [sq_nonneg (v+1)], by nlinarith [sq_nonneg (v-1)]⟩,
    ⟨jl,ju⟩, ⟨by nlinarith [sq_nonneg (z+1)], by nlinarith [sq_nonneg (z-1)]⟩⟩

private theorem compressed_finite (b : ℕ) (P : ℤ → Prop) :
    (compressed b 1 P).Finite := by
  apply (box b ×ˢ (box b ×ˢ box b)).finite_toSet.subset
  intro u hu
  exact degree_in_box b u ((degree_match b u P).mp hu).1

noncomputable def compressed_series (b : ℕ) : ℤ[X] :=
  (∑ v ∈ box b, monomial (2*v.natAbs^2) 1) *
  (∑ j ∈ box b, monomial (triangle j) 1) *
  (∑ z ∈ box b, monomial (z.natAbs^2) (z.negOnePow : ℤ))

theorem coeff_compressed_series (b : ℕ) :
    (compressed_series b).coeff ((b-1)/8) =
      ((compressed b 1 Even).ncard : ℤ) - (compressed b 1 Odd).ncard := by
  classical
  let B := box b ×ˢ (box b ×ˢ box b)
  let d := (b-1)/8
  have total : (compressed_series b).coeff d =
      ∑ u ∈ B, if degree u = d then (u.2.2.negOnePow : ℤ) else 0 := by
    simp only [compressed_series, sum_mul, mul_sum, monomial_mul_monomial,
      one_mul, finsetSum_coeff, coeff_monomial, B, sum_product, degree]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_comm
  rw [total]
  have term (u : Triple) :
      (if degree u = d then (u.2.2.negOnePow : ℤ) else 0) =
      (if u ∈ compressed b 1 Even then 1 else 0) -
        (if u ∈ compressed b 1 Odd then 1 else 0) := by
    rw [degree_match, degree_match]
    by_cases h : degree u = d
    · rcases Int.even_or_odd u.2.2 with he | ho
      · simp [d, h, he, Int.not_odd_iff_even.mpr he, Int.negOnePow_even _ he]
      · simp [d, h, ho, Int.not_even_iff_odd.mpr ho, Int.negOnePow_odd _ ho]
    · simp [d, h]
  simp_rw [term]
  rw [sum_sub_distrib]
  have count (P : ℤ → Prop) [DecidablePred P]
      [DecidablePred (fun u => u ∈ compressed b 1 P)] :
      (∑ u ∈ B, if u ∈ compressed b 1 P then (1:ℤ) else 0) =
        ((compressed b 1 P).ncard : ℤ) := by
    have eq : compressed b 1 P = ↑(B.filter (fun u => u ∈ compressed b 1 P)) := by
      ext u
      simp only [mem_coe, mem_filter]
      exact ⟨fun h => ⟨degree_in_box b u ((degree_match b u P).mp h).1,h⟩, And.right⟩
    conv_rhs => rw [eq, Set.ncard_coe_finset]
    exact Finset.sum_boole _ _
  rw [count Even, count Odd]

private theorem compressed_four_eq_even (b : ℕ) :
    (compressed b 4 (fun _ => True)).ncard = (compressed b 1 Even).ncard := by
  refine Set.ncard_congr (fun ⟨x,j,z⟩ _ => (x,j,2*z)) ?_ ?_ ?_
  · rintro ⟨x,j,z⟩ ⟨h,_⟩
    refine ⟨?_,⟨z,by ring⟩⟩
    change 2*x^2+j*(j+1)/2+1*(2*z)^2 = _
    change 2*x^2+j*(j+1)/2+4*z^2 = _ at h
    linear_combination h
  · rintro ⟨x,j,z⟩ ⟨x',j',z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1,h.2.1,by omega⟩
  · rintro ⟨x,j,z⟩ ⟨h, u, hu⟩
    refine ⟨(x,j,u),⟨?_,trivial⟩,?_⟩
    · change 2*x^2+j*(j+1)/2+1*z^2 = _ at h
      change z = u+u at hu
      rw [hu] at h
      change 2*x^2+j*(j+1)/2+4*u^2 = _
      linear_combination h
    · change (x,j,2*u) = (x,j,z)
      change z = u+u at hu
      rw [hu, two_mul]

/-- The signed coefficient is exactly Tunnell's difference for the even forms. -/
theorem coeff_tunnell_difference (b : ℕ) (hb : b % 8 = 1) :
    (compressed_series b).coeff ((b-1)/8) =
      2 * ({u : Triple | (2*b : ℕ) = (8*u.1^2 + 2*u.2.1^2 + 64*u.2.2^2)}.ncard : ℤ)
        - {u : Triple | (2*b : ℕ) = (8*u.1^2 + 2*u.2.1^2 + 16*u.2.2^2)}.ncard := by
  have C := even_count_compression b 4 hb
  have D := even_count_compression b 1 hb
  norm_num at C D
  push_cast
  rw [C, D, compressed_four_eq_even, coeff_compressed_series]
  have dis : Disjoint (compressed b 1 Even) (compressed b 1 Odd) :=
    Set.disjoint_left.mpr fun _ he ho => (Int.not_even_iff_odd.mpr ho.2) he.2
  have un : compressed b 1 Even ∪ compressed b 1 Odd =
      compressed b 1 (fun _ => True) := by
    ext u
    constructor
    · rintro (he | ho)
      · exact ⟨he.1,trivial⟩
      · exact ⟨ho.1,trivial⟩
    · intro h
      rcases Int.even_or_odd u.2.2 with he | ho
      · exact Or.inl ⟨h.1,he⟩
      · exact Or.inr ⟨h.1,ho⟩
  have cnt := Set.ncard_union_eq dis (compressed_finite b Even) (compressed_finite b Odd)
  rw [un] at cnt
  omega

#print axioms coeff_tunnell_difference

end LTS.MO191889
