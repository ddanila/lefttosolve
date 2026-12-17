import Symmetry

namespace Delacorte
open Finset OMA.S_oeis_a261177
variable {n : ℕ}

def places (σ : Equiv.Perm (Grid n)) (d : ℕ) :=
  univ.filter fun p => d ∣ labels σ p

theorem places_card (σ : Equiv.Perm (Grid n)) {d : ℕ} (hd : 0 < d) :
    (places σ d).card = n*n/d := by
  let e := σ.trans finProdFinEquiv
  have lab (p) : labels σ p = (e p).val + 1 := rfl
  have image : (places σ d).image (labels σ) =
      (Icc 1 (n*n/d)).image (fun i => i*d) := by
    ext x
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have dv := (mem_filter.mp hp).2
      refine mem_image.mpr ⟨labels σ p / d,mem_Icc.mpr ⟨?_,?_⟩,Nat.div_mul_cancel dv⟩
      · apply (Nat.le_div_iff_mul_le hd).mpr
        rw [one_mul]
        exact Nat.le_of_dvd (Nat.succ_pos _) dv
      · exact Nat.div_le_div_right (e p).isLt
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      have hi' := (Nat.le_div_iff_mul_le hd).mp up
      have pos := Nat.mul_pos (show 0 < i from lo) hd
      let k : Fin (n*n) := ⟨i*d-1,by omega⟩
      have eq : labels σ (e.symm k) = i*d := by
        rw [lab,e.apply_symm_apply]
        exact Nat.sub_add_cancel pos
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact dvd_mul_left _ _⟩,eq⟩
  have inj : Function.Injective (labels σ) := by
    intro x y h
    rw [lab,lab] at h
    exact e.injective (Fin.ext (Nat.succ.inj h))
  have mul : Function.Injective (fun i : ℕ => i*d) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  rw [← card_image_of_injective _ inj,image,card_image_of_injective _ mul,Nat.card_Icc]
  simp

def active (n : ℕ) := Icc 1 (n*n/2)

def radius (p : Grid n) : ℤ := center p.1 ^ 2 + center p.2 ^ 2

def charge (σ : Equiv.Perm (Grid n)) (d : ℕ) : ℤ :=
  d.totient * ((∑ p ∈ places σ d, center p.1)^2 + (∑ p ∈ places σ d, center p.2)^2)

def weight (n i : ℕ) : ℤ :=
  ∑ d ∈ active n, if d ∣ i then (d.totient : ℤ) * ↑(n*n/d) else 0

theorem collect (σ : Equiv.Perm (Grid n)) :
    divisorScore σ =
      (∑ p, weight n (labels σ p) * radius p) - ∑ d ∈ active n, charge σ d := by
  let term (d : ℕ) := (d.totient : ℤ) *
    (moment (places σ d) (fun p => center p.1) +
     moment (places σ d) (fun p => center p.2))
  have cut : divisorScore σ = ∑ d ∈ active n, term d := by
    symm
    apply sum_subset (show active n ⊆ Icc 1 (n*n) from fun d h =>
      mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (Nat.div_le_self _ _)⟩)
    intro d hd hn
    obtain ⟨lo,up⟩ := mem_Icc.mp hd
    have big : n*n/2 < d := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨lo,h⟩)
    have one : n*n/d = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul lo).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le lo).mpr (by simpa)
    obtain ⟨p,hp⟩ := card_eq_one.mp ((places_card σ lo).trans one)
    simp [term,hp,moment]
  rw [cut]
  simp only [weight,sum_mul]
  rw [sum_comm (s := univ) (t := active n),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h := places_card σ (mem_Icc.mp hd).1
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  change term d = _ * (∑ p ∈ places σ d, radius p) - charge σ d
  simp only [term,moment,h,charge,radius,sum_add_distrib]
  ring

def minimumCharge (n d : ℕ) : ℤ :=
  if n % 2 = 0 ∧ n*n/d % 2 = 1 then 2 * (d.totient : ℤ) else 0

private theorem odd_square (s : Finset (Grid n)) (f : Grid n → Fin n)
    (even : n % 2 = 0) (odd : s.card % 2 = 1) :
    1 ≤ (∑ p ∈ s, center (f p))^2 := by
  have nz : (∑ p ∈ s, center (f p)) ≠ 0 := by
    simp only [center,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    obtain ⟨k,hk⟩ : ∃ k : ℤ, (n : ℤ) = 2*k := ⟨↑(n/2),by omega⟩
    rw [hk,mul_one,← mul_assoc,mul_comm (s.card : ℤ) 2,mul_assoc]
    omega
  have h := sq_pos_of_ne_zero nz
  omega

theorem charge_floor (σ : Equiv.Perm (Grid n)) {d : ℕ} (hd : 0 < d) :
    minimumCharge n d ≤ charge σ d := by
  unfold minimumCharge charge
  split
  · next h =>
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have x := odd_square (places σ d) Prod.fst h.1 (by rw [places_card σ hd]; exact h.2)
      have y := odd_square (places σ d) Prod.snd h.1 (by rw [places_card σ hd]; exact h.2)
      exact le_trans (by decide : (2 : ℤ) ≤ 1 + 1) (add_le_add x y)
  · positivity

theorem priced_score (σ : Equiv.Perm (Grid n)) (rent : Grid n → ℤ) :
    4 * (val n (labels σ) : ℤ) =
      (∑ p, (weight n (labels σ p) * radius p - rent p)) + (∑ p, rent p) -
        ∑ d ∈ active n, charge σ d := by
  rw [exact_score,collect,sum_sub_distrib,sub_add_cancel]

/-- Keep exact charges for the selected divisors and bound all others
by parity. The subset may include the deferred divisors. -/
theorem relaxed_score (σ : Equiv.Perm (Grid n)) (rent : Grid n → ℤ)
    (keep : Finset ℕ) (sub : keep ⊆ active n) :
    4 * (val n (labels σ) : ℤ) ≤
      ((∑ p, (weight n (labels σ p) * radius p - rent p)) - ∑ d ∈ keep, charge σ d) +
        (∑ p, rent p) - ∑ d ∈ active n \ keep, minimumCharge n d := by
  have lower : (∑ d ∈ active n \ keep, minimumCharge n d) ≤
      ∑ d ∈ active n \ keep, charge σ d :=
    sum_le_sum fun d hd => charge_floor σ (mem_Icc.mp (mem_sdiff.mp hd).1).1
  rw [priced_score σ rent,← sum_sdiff sub]
  omega

#print axioms priced_score
#print axioms relaxed_score
end Delacorte
