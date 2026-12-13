import OMAReductions.R_mo_262802_R2_H3_R1
import Mathlib

/-!
Use the common valuation identity of @UlteriorAI's mo-262802.R2
(from @masmt555's R1) to lower-bound a common prime power. Then compare
the two d-th powers on the lattice of multiples of its q-th power.
-/

namespace CommonPowerGap

lemma factor_bound {p x z b c : ℕ} (hp : p.Prime) (px : p ∣ x) (pz : p ∣ z)
    (hx : 0 < x) (xz : x < z) (hb : 0 < b) (bc : b < c)
    (eq : x^(b+c)+(x+z)^b=z^c) :
    ∃ A : ℕ, A ∣ x ∧ A ∣ z ∧ 2^b ≤ A^(c-b) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨same, val⟩ := OMA.R_mo_262802_R2.common_valuation hx (hx.trans xz) hb bc px pz eq
  have pos : 0 < padicValNat p x :=
    Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero hx.ne').mp px)
  have jump : padicValNat p x < padicValNat p (x+z) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    rw [val]
    exact Nat.mul_lt_mul_of_pos_right bc pos
  have grow := Nat.mul_le_mul_left b jump
  rw [val, Nat.mul_succ] at grow
  have bound : b ≤ padicValNat p x * (c-b) := by
    rw [mul_comm, Nat.sub_mul]
    omega
  refine ⟨p ^ padicValNat p x, pow_padicValNat_dvd, by rw [same]; exact pow_padicValNat_dvd, ?_⟩
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left hp.two_le b).trans (Nat.pow_le_pow_right hp.pos bound)

lemma jump_bound {u v D d : ℕ} (hd : 0 < d) (hu : D ∣ u) (hv : D ∣ v)
    (hlt : u^d < v^d) : D * v^(d-1) + u^d ≤ v^d := by
  have uv : u < v := lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_left h d)
  have step := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) (Nat.dvd_sub hv hu)
  have hu' : D + u ≤ v := by omega
  calc
    _ = D * v^(d-1) + u * u^(d-1) := by
      rw [← pow_succ' u, Nat.sub_add_cancel hd]
    _ ≤ D * v^(d-1) + u * v^(d-1) := by gcongr
    _ = (D+u) * v^(d-1) := (add_mul ..).symm
    _ ≤ v * v^(d-1) := Nat.mul_le_mul_right _ hu'
    _ = v^d := by rw [← pow_succ', Nat.sub_add_cancel hd]

end CommonPowerGap

open CommonPowerGap in
theorem OMA.solution : OMA.R_mo_262802_R2_H3_R1.H1 := by
  intro x z b c hx xz hb bc nc eq
  obtain ⟨p,hp,px,pz⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  obtain ⟨A,ax,az,large⟩ := factor_bound hp px pz hx xz hb bc eq
  let d := Nat.gcd b c
  let k := b / d
  let q := c / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c hb
  have kd : k*d = b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have qd : q*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ue : (x^(k+q))^d = x^(b+c) := by rw [← pow_mul,add_mul,kd,qd]
  have ve : (z^q)^d = z^c := by rw [← pow_mul,qd]
  have hu : A^q ∣ x^(k+q) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ax _) _
  have lt : (x^(k+q))^d < (z^q)^d := by
    rw [ue,ve,← eq]
    exact Nat.lt_add_of_pos_right (by positivity)
  have gap := jump_bound hd hu (pow_dvd_pow_of_dvd az q) lt
  rw [ue,ve,← pow_mul,Nat.mul_sub,qd,mul_one] at gap
  have lower : A^q * z^(c-q) ≤ (x+z)^b := by omega
  by_contra! h
  change q ≤ c-b at h
  have hz := hx.trans xz
  have upper : (x+z)^b < (2*z)^b := Nat.pow_lt_pow_left (by omega) hb.ne'
  apply upper.not_ge
  calc
    (2*z)^b = 2^b * z^b := mul_pow ..
    _ ≤ A^(c-b) * z^b := Nat.mul_le_mul_right _ large
    _ = A^q * A^(c-b-q) * z^b := by rw [← pow_add, Nat.add_sub_of_le h]
    _ ≤ A^q * z^(c-b-q) * z^b := by
      have := Nat.le_of_dvd hz az
      gcongr
    _ = A^q * z^(c-q) := by rw [mul_assoc, ← pow_add, show c-b-q+b = c-q by omega]
    _ ≤ (x+z)^b := lower
