import Mathlib

namespace ShortCover

/-- A window with denominator t need not divide N. The caller supplies
the offset u from the rational origin z*N/t, in units of 1/t. -/
theorem shifted_window {N q t z a u L K : ℕ}
    (big : 0 < N) (lo : L*N < q*100) (hi : 100*q < K*N)
    (ht : 0 < t) (ha : a < N) (pos : 0 < a) (offset : t*a = z*N + u)
    (nz : 0 < u ∨ ¬ t ∣ z*q)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a) :
    ∃ s : ℕ, L*u < 100*s ∧ 100*s < K*(u+t) ∧ t ∣ s+z*q ∧
      ∃ i : ℕ, s ≡ t*(5*10^i) [MOD q] := by
  obtain ⟨i,e⟩ := tail a ha pos
  let r := (5*10^i)%q
  have left : a*q ≤ N*r := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp e.ge
  have right : N*r < (a+1)*q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_of_le e.le)
  have kle := Nat.mul_le_mul_left t left
  have klt := (Nat.mul_lt_mul_left ht).mpr right
  have mid := congrArg (fun x => x*q) offset
  have base : z*q ≤ t*r := by
    apply Nat.le_of_mul_le_mul_left _ big
    linarith only [kle, mid, Nat.zero_le (u*q)]
  let s := t*r-z*q
  have es : s + z*q = t*r := Nat.sub_add_cancel base
  have h := congrArg (fun x => N*x) es
  have ls : u*q ≤ N*s := by linarith only [kle, mid, h]
  have us : N*s < (u+t)*q := by linarith only [klt, mid, h]
  have dv : t ∣ s+z*q := es.symm ▸ dvd_mul_right t r
  refine ⟨s,?_,?_,dv,i,?_⟩
  · rcases Nat.eq_zero_or_pos u with hu|hu
    · have hp : 0 < s := by
        by_contra! h
        exact (nz.resolve_left (by omega)) (by simpa [show s = 0 by omega] using dv)
      rw [hu,mul_zero]
      omega
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    linarith only [Nat.mul_le_mul_left 100 ls, Nat.mul_lt_mul_of_pos_left lo hu]
  · apply Nat.lt_of_mul_lt_mul_left (a:=N)
    linarith only [Nat.mul_le_mul_left 100 us.le, Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < u+t)]
  · have eq : s ≡ t*r [MOD q] := by
      rw [← es]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
    exact eq.trans ((Nat.mod_modEq _ _).mul_left t)

#print axioms shifted_window

/-- The nonintegral shift is determined by the residue of q modulo three.
The parameter h is the least nonnegative residue of -1000*y*res modulo t. -/
theorem decimal_window {N q t b y h res L K : ℕ}
    (big : 1000 ≤ N) (hn : N ≡ 1000 [MOD 3000])
    (lo : L*N < q*100) (hi : 100*q < K*N)
    (cop : q.Coprime t) (qr : q*res ≡ 1 [MOD 3])
    (dv : t ∣ 3000) (room : (b+1)*t ≤ 1000) (hy : y < t) (nz : 0 < y ∨ 0 < b)
    (hh : h < t) (shift : t ∣ h + y*res*1000) (nonneg : h ≤ t*b)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a) :
    ∃ s : ℕ, L*(t*b-h) < 100*s ∧ 100*s < K*(t*b-h+t) ∧ s%t = y ∧
      ∃ i : ℕ, s ≡ t*(5*10^i) [MOD q] := by
  let _ : NeZero t := ⟨by omega⟩
  let z := ((q : ZMod t)⁻¹ * (-(y : ZMod t))).val
  have zt : z < t := ZMod.val_lt _
  have inv : (q : ZMod t)⁻¹ * q = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul cop
  have ze : (q : ZMod t)*z = -(y : ZMod t) := by
    unfold z
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (q : ZMod t), inv, one_mul]
  have modN : (N : ZMod t) = 1000 := by
    simpa using (ZMod.natCast_eq_natCast_iff N 1000 t).mpr (hn.of_dvd dv)
  have modq : (q : ZMod t)*res*1000 = 1000 := by
    have e : q*res*1000 ≡ 1*1000 [MOD 3000] := qr.mul_right' 1000
    simpa using (ZMod.natCast_eq_natCast_iff _ _ t).mpr (e.of_dvd dv)
  have mh := (ZMod.natCast_eq_zero_iff _ _).mpr shift
  push_cast at mh
  have modz : (z : ZMod t)*N = h := by
    rw [modN]
    calc
      _ = z * ((q : ZMod t)*res*1000) := by rw [modq]
      _ = (q : ZMod t)*z*res*1000 := by ring
      _ = h := by rw [ze]; linear_combination -mh
  have rem : z*N%t = h := by
    have e : z*N ≡ h [MOD t] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact modz)
    exact Eq.trans e (Nat.mod_eq_of_lt hh)
  let a := z*N/t+b
  have off : t*a = z*N+(t*b-h) := by
    unfold a
    rw [mul_add]
    have := Nat.mod_add_div (z*N) t
    omega
  have room' : (b+1)*t ≤ N := room.trans big
  have ha : a < N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    have h1 := Nat.mul_le_mul_right N (show z+1 ≤ t by omega)
    rw [off]
    nlinarith [Nat.sub_le (t*b) h]
  have no : 0 < t*b-h ∨ ¬ t ∣ z*q := by
    by_cases yy : y = 0
    · left
      have := Nat.mul_le_mul_left t (show 1 ≤ b by omega)
      omega
    right
    intro e
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr e
    rw [Nat.cast_mul,mul_comm,ze,neg_eq_zero] at eq
    exact yy (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp eq) hy)
  have pos : 0 < a := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at off
    have hz : z = 0 := by nlinarith
    exact (no.resolve_left (by omega)) (by simp [hz])
  obtain ⟨s,lb,ub,ds,i,he⟩ := shifted_window (by omega) lo hi (by omega) ha pos off no tail
  have ms := (ZMod.natCast_eq_zero_iff _ _).mpr ds
  rw [Nat.cast_add,Nat.cast_mul,mul_comm (z : ZMod t),ze] at ms
  have eq : (s : ZMod t) = y := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using ms)
  exact ⟨s,lb,ub,Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) (Nat.mod_eq_of_lt hy),i,he⟩

#print axioms decimal_window
end ShortCover
