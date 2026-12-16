import OMAReductions.R_oeis_a273404_R2

namespace Prefixes
open OMA.S_oeis_a273404 OMA.R_oeis_a273404_R2

def good (n x y : ℕ) : Prop :=
  IsSquare (x+24*y) ∧ x^2+y^2 ≤ n ∧
  ∀ p ∈ (n-(x^2+y^2)).primeFactors, p%4=3 → Even (padicValNat p (n-(x^2+y^2)))

theorem good_iff (n x y : ℕ) : good n x y ↔ ∃ z w, P n x y z w := by
  unfold good
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨hs,le,z,w,h⟩
    rcases le_total z w with l|l
    · exact ⟨z,w,l,hs,by omega⟩
    · exact ⟨w,z,l,hs,by omega⟩
  · rintro ⟨z,w,_,hs,h⟩
    exact ⟨hs,by omega,z,w,by omega⟩

theorem two {n x y u v : ℕ} (a₁ : good n x y) (a₂ : good n u v)
    (ne : (x,y) ≠ (u,v)) : 1 < a n := by
  obtain ⟨z,w,h⟩ := (good_iff _ _ _).mp a₁
  obtain ⟨i,j,k⟩ := (good_iff _ _ _).mp a₂
  exact (Set.one_lt_ncard_iff (finite_reps n)).mpr
    ⟨(x,y,z,w),(u,v,i,j),h,k,fun e => ne (congrArg (fun t => (t.1,t.2.1)) e)⟩

theorem family (t z w : ℕ) (ht : 0 < t) : 1 < a (145*t^4+z^2+w^2) := by
  apply two (x:=t^2) (y:=12*t^2) (u:=12*t^2) (v:=t^2)
  · apply (good_iff _ _ _).mpr
    rcases le_total z w with l|l
    · exact ⟨z,w,l,⟨17*t,by ring⟩,by ring⟩
    · exact ⟨w,z,l,⟨17*t,by ring⟩,by ring⟩
  · apply (good_iff _ _ _).mpr
    rcases le_total z w with l|l
    · exact ⟨z,w,l,⟨6*t,by ring⟩,by ring⟩
    · exact ⟨w,z,l,⟨6*t,by ring⟩,by ring⟩
  · intro e
    have he : t^2 = 12*t^2 := congrArg Prod.fst e
    have : 0 < t^2 := by positivity
    omega

private lemma forbidden {p z w : ℕ} (hp : p.Prime) (hr : p % 4 = 3)
    (eq : z^2+w^2 ≡ p [MOD p^2]) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have dv := (eq.dvd_iff (show p ∣ p^2 by simp [sq])).mpr (dvd_refl _)
  have no : ¬ p^2 ∣ z^2+w^2 := by
    intro h
    have l := Nat.le_of_dvd hp.pos ((eq.dvd_iff (dvd_refl _)).mp h)
    nlinarith [hp.two_le]
  have nz : z^2+w^2 ≠ 0 := by intro h; exact no (h ▸ dvd_zero _)
  obtain ⟨k,hk⟩ := Nat.eq_sq_add_sq_iff.mp ⟨z,w,rfl⟩ p
    (Nat.mem_primeFactors.mpr ⟨hp,dv,nz⟩) hr
  have := (dvd_iff_padicValNat_ne_zero nz).mp dv
  exact no ((padicValNat_dvd_iff_le nz).mpr (by omega))

/-- A whole progression avoids every shift up to B. -/
theorem avoid (B : ℕ) : ∃ M b : ℕ, 0 < M ∧ ∀ n : ℕ, n ≡ b [MOD M] →
    n % 16 = 1 ∧ ∀ j < B, ∀ z w : ℕ, n ≠ j + (z^2+w^2) := by
  induction B with
  | zero =>
    exact ⟨16,1,by decide,fun _ h => ⟨h,fun _ hj => by omega⟩⟩
  | succ B ih =>
    obtain ⟨M,b,hM,h⟩ := ih
    obtain ⟨p,lt,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq M
      (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4)
    have co : M.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun d => lt.not_ge (Nat.le_of_dvd hM d))).symm
    obtain ⟨c,hc,hd⟩ := Nat.chineseRemainder (co.pow_right 2) b (B+p)
    refine ⟨M*p^2,c,by have := hp.pos; positivity,?_⟩
    intro n hn
    obtain ⟨r,s⟩ := h n ((hn.of_dvd (dvd_mul_right _ _)).trans hc)
    refine ⟨r,?_⟩
    intro j hj z w eq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
    · exact s j l z w eq
    have e := (hn.of_dvd (dvd_mul_left _ _)).trans hd
    rw [eq] at e
    exact forbidden hp hr (Nat.ModEq.add_left_cancel' _ e)

theorem escape (B L : ℕ) : ∃ n : ℕ, L < n ∧ n % 16 = 1 ∧
    ∀ x y z w : ℕ, P n x y z w → B ≤ x^2+y^2 := by
  obtain ⟨M,b,hM,h⟩ := avoid B
  obtain ⟨hr,hs⟩ := h (b+(L+1)*M) (Nat.add_mul_modulus_modEq_iff.mpr Nat.ModEq.rfl)
  refine ⟨_,?_,hr,?_⟩
  · have := Nat.mul_le_mul_left (L+1) hM
    omega
  · rintro x y z w ⟨_,_,eq⟩
    exact le_of_not_gt fun lt => hs _ lt z w (by omega)

end Prefixes
#print axioms Prefixes.family
#print axioms Prefixes.escape
