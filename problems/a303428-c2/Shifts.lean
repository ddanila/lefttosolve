import Mathlib

/-!
For any finite list of permitted shifts, a whole arithmetic progression of
positive integers avoids all its translates of the sum of two generalized
octagonal numbers. The exponent bound in the finite scan must grow.
-/

namespace OctagonalShifts

def accepts (n s : ℕ) : Prop :=
  ∃ x y : ℤ, x * (3*x-2) + y * (3*y-2) + (s : ℤ) = (n : ℤ)

private theorem norm {n s : ℕ} (h : accepts n s) :
    ∃ a b : ℕ, a^2 + b^2 + 3*s = 3*n+2 := by
  obtain ⟨x, y, h⟩ := h
  refine ⟨(3*x-1).natAbs, (3*y-1).natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs]
  linarith

private theorem obstruction (p : ℕ) (h : p.Prime) (h4 : p % 4 = 3)
    {t : ℕ} (d : p ∣ t) (e : ¬p^2 ∣ t) : ¬∃ a b : ℕ, t = a^2 + b^2 := by
  have : Fact p.Prime := ⟨h⟩
  have ne : t ≠ 0 := by rintro rfl; exact e (dvd_zero _)
  have low : 1 ≤ padicValNat p t := (padicValNat_dvd_iff_le ne).mp (by simpa)
  have high : ¬ 2 ≤ padicValNat p t := fun le => e ((padicValNat_dvd_iff_le ne).mpr le)
  intro hs
  have ev := Nat.eq_sq_add_sq_iff.mp hs p (Nat.mem_primeFactors.mpr ⟨h, d, ne⟩) h4
  rw [show padicValNat p t = 1 by omega] at ev
  exact Nat.not_even_one ev

private theorem forbidden (p : ℕ) (h : p.Prime) (hp : 3 < p) (h4 : p % 4 = 3)
    {t : ℕ} (ht : t ≡ 2*p [MOD p^2]) : ¬∃ a b : ℕ, t = a^2 + b^2 := by
  have d : p ∣ t := (ht.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr (dvd_mul_left _ _)
  have e : ¬ p^2 ∣ t := by
    intro hd
    exact (not_le_of_gt (show 2*p < p^2 by nlinarith))
      (Nat.le_of_dvd (by positivity) ((ht.dvd_iff (dvd_refl _)).mp hd))
  exact obstruction p h h4 d e

private theorem avoidOne (p : ℕ) (h : p.Prime) (hp : 3 < p)
    (h12 : p ≡ 7 [MOD 12]) (n s : ℕ)
    (hn : n ≡ s + 2*(p/3) [MOD p^2]) : ¬ accepts n s := by
  change p % 12 = 7 % 12 at h12
  have e : 3 * (s + 2*(p/3)) + 2 = 2*p + 3*s := by omega
  intro ha
  obtain ⟨a,b,hab⟩ := norm ha
  have q := (hn.mul_left 3).add_right 2
  rw [← hab, e] at q
  exact forbidden p h hp (by omega) (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) q)
    ⟨a, b, rfl⟩

theorem finite_shifts (S : Finset ℕ) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n : ℕ, n ≡ r [MOD m] → ∀ s ∈ S, ¬ accepts n s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, by decide, by simp⟩
  | @insert s S _ ih =>
    obtain ⟨m, r, hm, prev⟩ := ih
    obtain ⟨p, hp, h, h12⟩ := Nat.forall_exists_prime_gt_and_modEq (m+3)
      (by decide : 12 ≠ 0) (by decide : Nat.Coprime 7 12)
    have co : p.Coprime m := h.coprime_iff_not_dvd.mpr fun d => by
      have := Nat.le_of_dvd hm d
      omega
    obtain ⟨r', hnew, hold⟩ := Nat.chineseRemainder (co.pow_left 2) (s+2*(p/3)) r
    refine ⟨p^2*m, r', Nat.mul_pos (pow_pos h.pos _) hm, ?_⟩
    intro n hn a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact avoidOne p h (by omega) h12 n _
        ((hn.of_dvd (dvd_mul_right _ _)).trans hnew)
    · exact prev n ((hn.of_dvd (dvd_mul_left _ _)).trans hold) a ha

/-- No fixed exponent cutoff works, even if an arbitrary finite prefix is excluded. -/
theorem unbounded_exponents (B L : ℕ) :
    ∃ n : ℕ, L < n ∧ ∀ u v : ℕ, u ≤ B → v ≤ B → ¬ accepts n (3^u + 3^v) := by
  let S := (Finset.range (B+1)).product (Finset.range (B+1))
  obtain ⟨m,r,hm,H⟩ := finite_shifts (S.image fun z => 3^z.1 + 3^z.2)
  refine ⟨r + (L+1)*m, ?_, ?_⟩
  · nlinarith
  intro u v hu hv
  apply H
  · simp [Nat.ModEq, Nat.add_mod]
  · exact Finset.mem_image.mpr ⟨(u,v), by simp [S, hu, hv], rfl⟩

theorem record_witness : accepts 23493825040 (3^7 + 3^17) := by
  exact ⟨-39075,79129,by norm_num⟩

private theorem sq_four (a b : ℕ) (h : 4 ∣ a^2+b^2) : 2 ∣ a ∧ 2 ∣ b := by
  have eq : ∀ i j : Fin 4, ((i.val^2+j.val^2)%4 = 0) →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide
  have q := eq ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.dvd_iff_mod_eq_zero] at *
  have H := q (by simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h)
  omega

private theorem badTwo (t : ℕ) (h : t%8 = 6) : ¬∃ a b : ℕ, t = a^2+b^2 := by
  rintro ⟨a,b,rfl⟩
  have eq : ∀ i j : Fin 8, (i.val^2+j.val^2)%8 ≠ 6 := by decide
  apply eq ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h

private def bad2 : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, t => (t%4 == 3 || t%8 == 6) || (t%4 == 0 && bad2 k (t/4))

private theorem bad2_sound (k t : ℕ) (h : bad2 k t) : ¬∃ a b : ℕ, t = a^2+b^2 := by
  induction k generalizing t with
  | zero => simp [bad2] at h
  | succ k ih =>
    simp only [bad2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h|h)|⟨h,h'⟩
    · rintro ⟨a,b,rfl⟩
      have eq : ∀ i j : Fin 4, (i.val^2+j.val^2)%4 ≠ 3 := by decide
      apply eq ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩
      simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h
    · exact badTwo t h
    · rintro ⟨a,b,rfl⟩
      obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := sq_four a b (Nat.dvd_iff_mod_eq_zero.mpr h)
      apply ih _ h'
      refine ⟨x,y,?_⟩
      rw [show (2*x)^2+(2*y)^2 = (x^2+y^2)*4 by ring, Nat.mul_div_cancel _ (by decide)]

private def ps : List ℕ :=
  [7,11,19,23,31,47,67,71,103,163,179,227,283,331,347,367,463,547,619,991,
   1151,2399,2879,5479,5591,7823,27479,32083]

private theorem ps_ok : ∀ p ∈ ps, Nat.Prime p ∧ p%4 = 3 := by
  unfold ps
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

private def blocked (t : ℕ) : Bool :=
  bad2 5 t || ps.any (fun p => t%p == 0 && t%(p^2) != 0)

private theorem blocked_sound (t : ℕ) (h : blocked t) : ¬∃ a b : ℕ, t = a^2+b^2 := by
  simp only [blocked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  rcases h with d|⟨p,hp,d,e⟩
  · exact bad2_sound _ _ d
  obtain ⟨h, h4⟩ := ps_ok p hp
  exact obstruction p h h4 (Nat.dvd_iff_mod_eq_zero.mpr d)
    (fun z => e (Nat.dvd_iff_mod_eq_zero.mp z))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem table_check : ∀ i j : Fin 18, i ≤ j →
    3^i.val + 3^j.val < (129142350 : ℕ) →
    blocked (3*(23493825040 - (3^i.val + 3^j.val))+2) := by
  decide +kernel

/-- Among all admissible shifts, the witness above has the least numerical value. -/
theorem record_minimal (u v : ℕ) (ha : accepts 23493825040 (3^u + 3^v)) :
    129142350 ≤ 3^u + 3^v := by
  by_contra! h
  wlog huv : u ≤ v generalizing u v
  · rw [add_comm] at ha h
    exact this v u ha h (by omega)
  have hv : v < 18 := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 3) he
    norm_num at this
    exact (not_lt_of_ge (le_trans this (Nat.le_add_left _ _))) (lt_trans h (by decide))
  obtain ⟨a,b,e⟩ := norm ha
  have q := table_check ⟨u,by omega⟩ ⟨v,hv⟩ huv h
  apply blocked_sound _ q
  exact ⟨a,b,by change 3*(23493825040-(3^u+3^v))+2 = _; omega⟩

#print axioms record_minimal

#print axioms finite_shifts
#print axioms unbounded_exponents
#print axioms record_witness
end OctagonalShifts
