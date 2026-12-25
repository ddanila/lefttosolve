import SignMask

/-! A short list of distinct sign cuts cannot absorb the central coefficient. -/
namespace SignDensity263
open Finset SignMask263 AdaptiveWeighted263

theorem far {cs : List ℕ} (dup : cs.Nodup) (x : ℕ) (nz : x ∉ cs) (big : 0 < cs.length) :
    ∃ c ∈ cs, (cs.length:ℤ) ≤ 2*|(x:ℤ)-c| := by
  by_contra! h
  let d := (cs.length-1)/2
  have sub : cs.toFinset ⊆ (Icc (x-d) (x+d)).erase x := by
    intro c l
    have m := List.mem_toFinset.mp l
    have a := h c m
    have b := le_abs_self ((x:ℤ)-c)
    have e := neg_le_abs ((x:ℤ)-c)
    refine mem_erase.mpr ⟨by rintro rfl; contradiction,mem_Icc.mpr ?_⟩
    unfold d
    omega
  have e := card_le_card sub
  rw [List.toFinset_card_of_nodup dup,card_erase_of_mem (mem_Icc.mpr
    (show x-d ≤ x ∧ x ≤ x+d by omega)),Nat.card_Icc] at e
  unfold d at e
  omega

theorem product (a b : List ℕ) (j : ℕ) : mask (a++b) j = mask a j * mask b j := by
  induction a with
  | nil => simp [mask]
  | cons c cs ih => simp only [List.cons_append,mask,ih,mul_assoc]

theorem lower (cs : List ℕ) (dup : cs.Nodup) (j : ℕ) (nz : 2*j ∉ cs) :
    (cs.length.factorial:ℤ) ≤ 2^cs.length*|mask cs j| := by
  generalize e : cs.length = k
  induction k generalizing cs with
  | zero =>
    have : cs = [] := List.length_eq_zero_iff.mp e
    simp [this,mask]
  | succ k ih =>
    obtain ⟨c,m,h⟩ := far dup _ nz (by omega)
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    have u : (a++b).length = k := by simp at e ⊢; omega
    have sub : List.Sublist (a++b) (a++c::b) := by
      exact (List.sublist_cons_of_sublist c (List.Sublist.refl b)).append_left a
    have v := ih (a++b) (dup.sublist sub) (fun l => nz (sub.subset l)) u
    rw [e] at h
    push_cast at h
    have y := mul_le_mul h v (by positivity) (by positivity)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,
      show mask (a++c::b) j = (2*(j:ℤ)-c)*mask (a++b) j by
        rw [product,mask,product]; ring,abs_mul]
    push_cast
    linarith

theorem estimate (n k : ℕ) (hn : 64 ≤ n) :
    (96*(n:ℤ))^k ≤ 2^(12*k+2*(n/16))*(k.factorial:ℤ) := by
  have e := Real.pow_div_factorial_le_exp _ (show 0 ≤ (n:ℝ)/32 by positivity) k
  have a : (n:ℝ)/32 ≤ ↑(n/16) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<32)]
    exact_mod_cast (show n ≤ n/16*32 by omega)
  have w : Real.exp ((n:ℝ)/32) ≤ (2:ℝ)^(2*(n/16)) := by
    apply (Real.exp_le_exp.mpr a).trans
    rw [← mul_one (↑(n/16):ℝ),Real.exp_nat_mul,pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  have t := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp (e.trans w)
  have f : (96*(n:ℝ))^k ≤ 2^(12*k+2*(n/16))*(k.factorial:ℝ) := by
    rw [show 96*(n:ℝ)=3072*(n/32) by ring,mul_pow,pow_add,pow_mul 2 12,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num : (3072:ℝ) ≤ 2^12) k)
      t (by positivity) (by positivity)
  exact_mod_cast f

#print axioms far
#print axioms product
#print axioms lower
#print axioms estimate

theorem density (cs : List ℕ) (g : ℕ → ℤ) (n : ℕ) (hn : 64 ≤ n)
    (dup : cs.Nodup) (nz : 2*(7*n) ∉ cs) (cuts : ∀ c ∈ cs, c ≤ 32*n)
    (bound : ∀ j ≤ 16*n, |g j| < 2^(n/2))
    (sign : ∀ j ≤ 14*n, 0 ≤ mask cs j * diff g 1 (2*n) j)
    (hit : diff g 1 (2*n) (7*n) ≠ 0) : n < 32*cs.length := by
  by_contra! h
  let k := cs.length
  let M : ℤ := 2^(n/2)-1
  have mp : 0 ≤ M := by unfold M; have : (0:ℤ) < 2^(n/2) := (by positivity); omega
  have a := cost cs g n M mp cuts (by omega) (fun j l => by
    have := bound j l
    unfold M
    omega) sign
  have l := lower cs dup (7*n) nz
  have z : (1:ℤ) ≤ |diff g 1 (2*n) (7*n)| := by have := abs_pos.mpr hit; omega
  have f := mul_le_mul l z (by positivity) (by positivity)
  rw [mul_one,mul_assoc,← abs_mul,abs_of_nonneg (sign (7*n) (by omega))] at f
  have low : (8:ℤ)^n*k.factorial ≤ 4^n*(96*(n:ℤ))^k*M := by
    calc
      _ ≤ 8^n*(2^k*(mask cs (7*n)*diff g 1 (2*n) (7*n))) :=
        mul_le_mul_of_nonneg_left f (by positivity)
      _ = 2^k*(8^n*(mask cs (7*n)*diff g 1 (2*n) (7*n))) := by ring
      _ ≤ 2^k*(4^n*(48*(n:ℤ))^k*M) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by rw [show (96:ℤ)*n=2*(48*n) by ring,mul_pow (2:ℤ) (48*n) k]; ring
  have t := (mul_le_mul_of_nonneg_right (estimate n k hn) mp).trans_lt
    (mul_lt_mul_of_pos_left (show M < 2^(n/2) by unfold M; omega) (by positivity))
  have ne : 2*n+(12*k+2*(n/16))+n/2 ≤ 3*n := by unfold k; omega
  have high := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) ne)
    (show (0:ℤ) ≤ k.factorial by positivity)
  rw [pow_add,pow_add,pow_mul 2 2,pow_mul 2 3] at high
  norm_num at high
  linarith only [low,high,mul_lt_mul_of_pos_left t (by positivity : (0:ℤ) < 4^n)]

#print axioms density
end SignDensity263
