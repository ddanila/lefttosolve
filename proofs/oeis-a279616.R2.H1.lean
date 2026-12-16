import OMAReductions.R_oeis_a279616_R2

/-! The kernel of evaluation at -r in ℤ[√-2] has index m.
Round both quotient coordinates to divide by a shortest vector.
The element r+√-2 supplies the Bezout identity. Adapted from our A263992 proof (PR #303142), based on the
Euclidean proof from our A273826 binary norm classification. -/
namespace A279616Lattice

private lemma nearest (x m : ℤ) (hm : 0 < m) :
    ∃ q : ℤ, 4*(x-m*q)^2 ≤ m^2 := by
  have h := Int.emod_add_mul_ediv x m
  have l := Int.emod_nonneg x hm.ne'
  have r := Int.emod_lt_of_pos x hm
  by_cases e : 2*(x%m) ≤ m
  · refine ⟨x/m,?_⟩
    rw [show x-m*(x/m) = x%m by omega]
    nlinarith
  · refine ⟨x/m+1,?_⟩
    rw [show x-m*(x/m+1) = x%m-m by rw [mul_add,mul_one]; omega]
    nlinarith

private def L (p x y a b : ℤ) : Prop :=
  p ∣ a*y-b*x ∧ p ∣ a*x+2*b*y

private lemma remL {p x y a b u v : ℤ}
    (h : L p x y a b) (g : L p x y u v) (q r : ℤ) :
    L p x y (u-(a*q-2*b*r)) (v-(a*r+b*q)) := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := h
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := g
  refine ⟨⟨e-c*q+d*r,?_⟩,⟨f-d*q-2*c*r,?_⟩⟩
  · linear_combination he - q*hc + r*hd
  · linear_combination hf - q*hd - 2*r*hc

private lemma divides {p x y a b : ℤ}
    (h : L p x y a b) (pos : 0 < a^2+2*b^2)
    (least : ∀ i j, L p x y i j → 0 < i^2+2*j^2 → a^2+2*b^2 ≤ i^2+2*j^2)
    (u v : ℤ) (g : L p x y u v) :
    ∃ q r : ℤ, u = a*q-2*b*r ∧ v = a*r+b*q := by
  obtain ⟨q,hq⟩ := nearest (a*u+2*b*v) _ pos
  obtain ⟨r,hr⟩ := nearest (a*v-b*u) _ pos
  let i := u-(a*q-2*b*r)
  let j := v-(a*r+b*q)
  have he : (a^2+2*b^2)*(i^2+2*j^2) =
      (a*u+2*b*v-(a^2+2*b^2)*q)^2+2*(a*v-b*u-(a^2+2*b^2)*r)^2 := by
    dsimp [i,j]; ring
  have hz : i^2+2*j^2 ≤ 0 := by
    by_contra! hpos
    have le := mul_le_mul_of_nonneg_left (least i j (remL h g q r) hpos) pos.le
    linarith [sq_pos_of_pos pos]
  have hi : i = 0 := by nlinarith [sq_nonneg j]
  have hj : j = 0 := by nlinarith [sq_nonneg i]
  exact ⟨q,r,sub_eq_zero.mp hi,sub_eq_zero.mp hj⟩

theorem primitive (m : ℕ) (r : ℤ) (hm : 0 < m) (hr : (m:ℤ) ∣ r^2+2) :
    ∃ a b : ℤ, a^2+2*b^2=m ∧ (m:ℤ) ∣ a-b*r ∧ ∃ c d : ℤ, a*c+b*d=1 := by
  have gp : L m r 1 m 0 := by simp [L]
  have gx : L m r 1 r 1 := by
    constructor
    · simp
    · simpa [sq] using hr
  let S := fun n : ℤ => 0 < n ∧ ∃ a b : ℤ, L m r 1 a b ∧ n = a^2+2*b^2
  obtain ⟨_,⟨pos,a,b,h,rfl⟩,mi⟩ := Int.exists_least_of_bdd (P:=S)
    ⟨0,fun _ e => e.1.le⟩ ⟨(m:ℤ)^2+2*0^2,by positivity,m,0,gp,rfl⟩
  have least : ∀ i j, L m r 1 i j → 0 < i^2+2*j^2 → a^2+2*b^2 ≤ i^2+2*j^2 :=
    fun i j l e => mi _ ⟨e,i,j,l,rfl⟩
  obtain ⟨q,t,hq,ht⟩ := divides h pos least _ _ gp
  obtain ⟨d,c,_,hc⟩ := divides h pos least _ _ gx
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have l : (m:ℤ) ∣ a^2+2*b^2 := by
    exact ⟨a*u+b*v,by linear_combination a*hu + b*hv⟩
  have g : a^2+2*b^2 ∣ (m:ℤ) := by
    refine ⟨q*c-t*d,?_⟩
    linear_combination (a*c+b*d)*hq + (2*b*c-a*d)*ht + (m:ℤ)*hc
  exact ⟨a,b,le_antisymm (Int.le_of_dvd (by omega) g) (Int.le_of_dvd pos l),
    ⟨u,by simpa using hu⟩,c,d,hc.symm⟩

end A279616Lattice

theorem OMA.solution : OMA.R_oeis_a279616_R2.H1 := by
  intro m r hm hr
  obtain ⟨a,b,h,_⟩ := A279616Lattice.primitive m r hm hr
  exact ⟨a,b,h⟩
