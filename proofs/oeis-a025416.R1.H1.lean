import OMAReductions.R_oeis_a025416_R1
import Mathlib

/-!
Large modular densities for four squares. Over an odd prime field
the determinant cone xy=zw embeds into the four-square cone by
a linear change of coordinates using a norm of -1. The local
multipliers 1+1/p-1/p² give unbounded gain under CRT.
-/
namespace FourDensity

abbrev Zeros (n : ℕ) := {v : Fin 4 → ZMod n // ∑ i, (v i)^2 = 0}

theorem combine (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Nat.card (Zeros m) * Nat.card (Zeros n) ≤ Nat.card (Zeros (m*n)) := by
  let e := ZMod.chineseRemainder h
  let f (v : Zeros m × Zeros n) (i : Fin 4) := e.symm (v.1.val i,v.2.val i)
  have ok (v : Zeros m × Zeros n) : ∑ i, (f v i)^2 = 0 := by
    apply e.injective
    simp only [map_sum,map_pow,f,RingEquiv.apply_symm_apply,map_zero]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,v.1.property,v.2.property]
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun v => (⟨f v,ok v⟩ : Zeros (m*n)))
  intro u v huv
  have g (i) := e.symm.injective (show f u i = f v i from congrFun (congrArg Subtype.val huv) i)
  exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (g i)))
    (Subtype.ext (funext fun i => congrArg Prod.snd (g i)))

section Local
variable {p : ℕ} [Fact p.Prime]
abbrev NZ (p : ℕ) := {x : ZMod p // x ≠ 0}
abbrev Params (p : ℕ) := (NZ p × ZMod p × ZMod p) ⊕
  (ZMod p × ZMod p) ⊕ (NZ p × ZMod p)

private def matrix : Params p → ZMod p × ZMod p × ZMod p × ZMod p
  | .inl (x,z,w) => (x.val,z*w/x.val,z,w)
  | .inr (.inl (y,w)) => (0,y,0,w)
  | .inr (.inr (z,y)) => (0,y,z.val,0)

private theorem det (v : Params p) :
    (matrix v).1*(matrix v).2.1 = (matrix v).2.2.1*(matrix v).2.2.2 := by
  rcases v with ⟨x,z,w⟩ | (⟨y,w⟩ | ⟨z,y⟩)
  · exact mul_div_cancel₀ _ x.property
  · simp [matrix]
  · simp [matrix]

private theorem matrix_inj : Function.Injective (matrix (p := p)) := by
  rintro (⟨x,z,w⟩ | (⟨y,w⟩ | ⟨z,y⟩)) (⟨a,b,c⟩ | (⟨d,e⟩ | ⟨f,g⟩)) <;>
    simp [matrix,Subtype.ext_iff ] <;> grind

private def linear (a b : ZMod p) (t : ZMod p × ZMod p × ZMod p × ZMod p) :
    Fin 4 → ZMod p :=
  let (x,y,z,w) := t
  ![x+y,z-w,a*(x-y)-b*(z+w),b*(x-y)+a*(z+w)]

private theorem linear_inj (hp : p ≠ 2) (a b : ZMod p) (h : a^2+b^2+1=0) :
    Function.Injective (linear a b) := by
  have two : (2 : ZMod p) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rintro ⟨x,y,z,w⟩ ⟨i,j,k,l⟩ e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  have h3 := congrFun e 3
  simp [linear] at h0 h1 h2 h3
  have d : x-y = i-j := by
    linear_combination (x-y-i+j)*h - a*h2 - b*h3
  have s : z+w = k+l := by
    linear_combination (z+w-k-l)*h + b*h2 - a*h3
  have ex : x = i := mul_left_cancel₀ two (by linear_combination h0+d)
  have ey : y = j := mul_left_cancel₀ two (by linear_combination h0-d)
  have ez : z = k := mul_left_cancel₀ two (by linear_combination h1+s)
  have ew : w = l := mul_left_cancel₀ two (by linear_combination s-h1)
  rw [ex,ey,ez,ew]

private theorem local_count (hp : p ≠ 2) :
    p^3 + p*(p-1) ≤ Nat.card (Zeros p) := by
  obtain ⟨a,b,k,_,_,e⟩ := Int.exists_sq_add_sq_add_one_eq_mul p
  have h : (a : ZMod p)^2 + (b : ZMod p)^2 + 1 = 0 := by
    have h' := congrArg (fun x : ℕ => (x : ZMod p)) e
    simpa using h'
  have ok (v : Params p) : ∑ i, (linear a b (matrix v) i)^2 = 0 := by
    have g := det v
    generalize matrix v = t at *
    rcases t with ⟨x,y,z,w⟩
    simp only at g
    simp [Fin.sum_univ_succ,linear]
    linear_combination ((x-y)^2+(z+w)^2)*h + 4*g
  have inj := (linear_inj hp a b h).comp matrix_inj
  have size : p^3+p*(p-1) = Nat.card (Params p) := by
    have nz : Fintype.card (NZ p) = p-1 := by
      unfold NZ
      rw [Fintype.card_subtype_compl (fun x : ZMod p => x = 0)]
      simp [ZMod.card]
    simp only [Nat.card_eq_fintype_card, Params,Fintype.card_sum,Fintype.card_prod,nz,ZMod.card]
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hd,Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [size]
  exact Nat.card_le_card_of_injective (fun v => (⟨_,ok v⟩ : Zeros p))
    (fun _ _ h' => inj (congrArg Subtype.val h'))

end Local

private theorem gain (S : Finset Nat.Primes) (odd : ∀ p ∈ S, p.val ≠ 2) :
    let M := ∏ p ∈ S, p.val
    (1 + (∑ p ∈ S, (1 / (p.val : ℝ))) / 2) * (M : ℝ)^3 ≤ Nat.card (Zeros M) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : 0 < Nat.card (Zeros 1) := by
      have : Nonempty (Zeros 1) := ⟨⟨fun _ => 0,by simp⟩⟩
      exact Nat.card_pos
    simp only [Finset.prod_empty,Finset.sum_empty,Nat.cast_one,zero_div,add_zero,one_pow,mul_one]
    exact_mod_cast h
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    let m := ∏ q ∈ S, q.val
    have hm : 0 < m := Finset.prod_pos fun q _ => q.property.pos
    let _ : NeZero m := ⟨hm.ne'⟩
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have cp : p.val.Coprime m := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes p.property q.property).mpr
      exact fun he => hp ((Subtype.ext he : p = q).symm ▸ hq)
    have hloc := local_count (p := p.val) (odd p (by simp))
    have L : (1 + 1 / (p.val : ℝ) / 2) * (p.val : ℝ)^3 ≤ Nat.card (Zeros p.val) := by
      have h2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      have hpos : (0 : ℝ) < p.val := by linarith
      refine le_trans ?_ (Nat.cast_le.mpr hloc)
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub p.property.one_le,Nat.cast_one]
      field_simp
      nlinarith
    have I := ih (fun q hq => odd q (Finset.mem_insert_of_mem hq))
    let s := ∑ q ∈ S, (1 / (q.val : ℝ))
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
    have e : 1 + (1 / (p.val : ℝ) + s)/2 ≤ (1+1 / (p.val : ℝ)/2)*(1+s/2) := by
      nlinarith [show 0 ≤ 1 / (p.val : ℝ) * s by positivity]
    dsimp only
    rw [Nat.cast_mul,mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right e (by positivity)) ?_
    rw [mul_mul_mul_comm]
    refine le_trans (mul_le_mul L I (by positivity) (by positivity)) ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (combine _ _ cp)

end FourDensity

theorem OMA.solution : OMA.R_oeis_a025416_R1.H1 := by
  classical
  intro B
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := (2 : ℝ)*B+1) (fun p => by simp)
  intro S
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let T := S.erase two
  let m := ∏ p ∈ T, p.val
  have hm : 0 < m := Finset.prod_pos fun p _ => p.property.pos
  have odd (p : Nat.Primes) (hp : p ∈ T) : p.val ≠ 2 :=
    fun e => (Finset.mem_erase.mp hp).1 (Subtype.ext e)
  have g := FourDensity.gain T odd
  have b : (Nat.card (FourDensity.Zeros m) : ℝ) ≤ B*(m : ℝ)^3 := by
    exact_mod_cast h m hm
  have t := le_of_mul_le_mul_right (le_trans g b) (by positivity : 0 < (m : ℝ)^3)
  by_cases ht : two ∈ S
  · rw [← Finset.add_sum_erase _ _ ht]
    change 1 / ((2 : ℕ) : ℝ) + (∑ p ∈ T, (1 / (p.val : ℝ))) ≤ _
    push_cast
    linarith
  · unfold T at t
    rw [Finset.erase_eq_of_notMem ht] at t
    linarith
