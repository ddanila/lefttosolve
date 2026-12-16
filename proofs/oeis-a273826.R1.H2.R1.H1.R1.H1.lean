import OMAReductions.R_oeis_a273826_R1_H2_R1_H1_R1

/-! Map a square grid into ZMod m and use a collision to obtain
a small multiple of m represented by the norm a² + 5b². -/
namespace A273826MinusFive

private lemma residue (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [sq,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (4:ℤ) ≠ 0)
  have k := Int.emod_lt_of_pos x (by decide : (0:ℤ)<4)
  interval_cases x%4 <;> norm_num

private lemma short (m : ℕ) (hm : m%4=3) (root : IsSquare (-5 : ZMod m)) :
    ∃ a b k : ℤ, 0 < k ∧ k < 6 ∧ a^2+5*b^2 = (m:ℤ)*k := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨r,hr⟩ := root
  let f := fun t : Fin (m.sqrt+1) × Fin (m.sqrt+1) =>
    (t.1.val:ZMod m) - r*t.2.val
  obtain ⟨u,v,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [ZMod.card,Fintype.card_prod,Fintype.card_fin]; exact Nat.lt_succ_sqrt m)
  let a := (u.1.val:ℤ) - v.1.val
  let b := (u.2.val:ℤ) - v.2.val
  have e : (a:ZMod m) = r*b := by
    unfold a b
    push_cast
    unfold f at h
    linear_combination h
  have dv : (m:ℤ) ∣ a^2+5*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [e,mul_pow,sq r,← hr]
    ring
  have pos : 0 < a^2+5*b^2 := by
    by_contra! h0
    have ha : a=0 := by nlinarith [sq_nonneg b]
    have hb : b=0 := by nlinarith [sq_nonneg a]
    unfold a at ha
    unfold b at hb
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have lt : (m.sqrt:ℤ)^2 < m := by
    have le : (m.sqrt:ℤ)^2 ≤ m := by exact_mod_cast (show m.sqrt^2 ≤ m by simpa [sq] using Nat.sqrt_le m)
    have := residue m.sqrt
    omega
  have bound (i j : Fin (m.sqrt+1)) : ((i.val:ℤ)-j.val)^2 < m := by
    have l : -(m.sqrt:ℤ) ≤ (i.val:ℤ)-j.val := by omega
    have h' : (i.val:ℤ)-j.val ≤ m.sqrt := by omega
    nlinarith
  have ha : a^2 < m := bound _ _
  have hb : b^2 < m := bound _ _
  obtain ⟨k,hk⟩ := dv
  have mp : (0:ℤ) < m := by omega
  refine ⟨a,b,k,?_,?_,hk⟩
  · apply pos_of_mul_pos_right (by rw [← hk]; exact pos) mp.le
  · apply lt_of_mul_lt_mul_left _ mp.le
    linarith

private lemma three (m : ℕ) (a b : ℤ) (eq : a^2+5*b^2=(m:ℤ)*3) :
    ∃ u v : ℤ, u^2+5*v^2 = 2*(m:ℤ) := by
  have sign : ∃ t : ℤ, t^2=b^2 ∧ 3 ∣ a-t := by
    have h : (3:ℤ) ∣ (a-b)*(a+b) := by
      exact ⟨(m:ℤ)-2*b^2,by linear_combination eq⟩
    have pr : Prime (3:ℤ) := by norm_num
    rcases pr.dvd_or_dvd h with e|e
    · exact ⟨b,rfl,e⟩
    · exact ⟨-b,neg_sq b,by simpa using e⟩
  obtain ⟨t,ht,v,hv⟩ := sign
  rw [← ht,show a=3*v+t by omega] at eq
  refine ⟨v+2*t,v,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  linear_combination 2 * eq

theorem lattice (m : ℕ) (hm : m%4=3) (root : IsSquare (-5 : ZMod m)) :
    ∃ a b : ℤ, a^2+5*b^2 = 2*(m:ℤ) := by
  obtain ⟨a,b,k,hk,lk,eq⟩ := short m hm root
  have ha := residue a
  have hb := residue b
  interval_cases k
  · omega
  · exact ⟨a,b,by linarith⟩
  · exact three m a b eq
  · have even (x : ℤ) (h : x^2%4=0) : ∃ i : ℤ, x=2*i := by
      have hh : (2:ℤ) ∣ x^2 := by omega
      exact (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow hh
    obtain ⟨i,rfl⟩ := even a (by omega)
    obtain ⟨j,rfl⟩ := even b (by omega)
    have hi := residue i
    have hj := residue j
    have : i^2+5*j^2=m := by linarith
    omega
  · omega

end A273826MinusFive

theorem OMA.solution : OMA.R_oeis_a273826_R1_H2_R1_H1_R1.H1 :=
  A273826MinusFive.lattice
