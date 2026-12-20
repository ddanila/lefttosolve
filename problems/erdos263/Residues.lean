import ShortBlock

/-! When can endpoint coprimality alone save an extra prime? -/
namespace Residues263
open ShortBlock263

theorem shorten {J a b : ℕ} (big : 2 < J) (ha : 1 < a) (hb : 1 < b)
    (ad : a ∣ J) (bd : b ∣ J) (cp : a.Coprime b) :
    ∃ R, Guard (a*(J-1)*b) R (J-1) J := by
  have c : (J-1).Coprime J := (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  obtain ⟨R,l,r⟩ := Nat.chineseRemainder (cp.mul_left (c.coprime_dvd_right bd)) 0 (b-1)
  have left := Nat.modEq_zero_iff_dvd.mp l
  have right : b ∣ R+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have e := r.add_right 1
    rw [Nat.sub_add_cancel (by omega)] at e
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  refine ⟨R,?_⟩
  intro t d x y lo hi step cop
  have td : a*(J-1) ∣ t := (Nat.dvd_add_left left).mp ((dvd_mul_right _ _).trans d)
  by_cases eq : x = t
  · subst x
    by_cases small : y = t+(J-1)
    · have h := (dvd_mul_left (J-1) a).trans td
      have z : J-1 ∣ 1 := by
        have e : J-1 ∣ t.gcd y := Nat.dvd_gcd h (small ▸ dvd_add h (dvd_refl _))
        rwa [show t.gcd y = 1 from cop] at e
      have := Nat.eq_one_of_dvd_one z
      omega
    · have h := (dvd_mul_right a (J-1)).trans td
      have e : y = t+J := by omega
      exact ha.ne (Nat.eq_one_of_dvd_one (show a ∣ 1 from
        cop ▸ Nat.dvd_gcd h (e ▸ dvd_add h ad))).symm
  · have h : b ∣ x := by
      apply (Nat.dvd_add_left right).mp
      rw [show x+(R+1) = t+R by omega]
      exact (dvd_mul_left _ _).trans d
    have e : y = x+J := by omega
    exact hb.ne (Nat.eq_one_of_dvd_one (show b ∣ 1 from
      cop ▸ Nat.dvd_gcd h (e ▸ dvd_add h bd))).symm

theorem obstruction {p e P R K : ℕ} (hp : p.Prime) (pos : 0 < P) (lt : K < p^e) :
    ¬ Guard P R K (p^e) := by
  intro guard
  let t := P*(R+1)-R
  have l := Nat.le_mul_of_pos_left (R+1) pos
  have ht : 1 ≤ t := by unfold t; omega
  have d : P ∣ t+R := by unfold t; rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_right _ _
  have bad (x : ℕ) (lo : x ≤ t) (hi : t ≤ x+1) : p ∣ x := by
    by_contra no
    apply guard t d x (x+p^e) lo (by omega) le_rfl
    exact Nat.coprime_self_add_right.mpr ((hp.coprime_iff_not_dvd.mpr no).symm.pow_right e)
  have a := bad t le_rfl (by omega)
  have b := bad (t-1) (by omega) (by omega)
  have c := Nat.dvd_sub a b
  rw [show t-(t-1) = 1 by omega] at c
  exact hp.not_dvd_one c

#print axioms shorten
#print axioms obstruction
end Residues263
