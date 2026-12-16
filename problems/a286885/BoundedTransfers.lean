import Mathlib

/-! A bounded list of rational isometries cannot solve the residue-transfer
step in A286885. The rational map is given by an integral numerator A
and a common nonzero denominator D. -/
namespace A286885

abbrev Vec := Fin 3 → ℤ

def sq (v : Vec) : ℤ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

def seed : Vec := ![1, 1, 3]

private theorem tiny {a : ℤ} (ha : a^2 ≤ 11) :
    (a = 0 ∧ a^2 = 0) ∨ ((a = 1 ∨ a = -1) ∧ a^2 = 1) ∨
    ((a = 2 ∨ a = -2) ∧ a^2 = 4) ∨ ((a = 3 ∨ a = -3) ∧ a^2 = 9) := by
  have h1 : -3 ≤ a := by nlinarith
  have h2 : a ≤ 3 := by nlinarith
  interval_cases a <;> norm_num

theorem norm_eleven (v : Vec) (h : sq v = 11) :
    ¬ (9 : ℤ) ∣ v 0 + v 1 + v 2 := by
  unfold sq at h
  have a := tiny (a := v 0) (by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)])
  have b := tiny (a := v 1) (by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)])
  have c := tiny (a := v 2) (by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)])
  omega

/-- Clearing denominators transfers the norm-eleven constraint to the
output residue class. -/
theorem lift_seed (A : Vec →ₗ[ℤ] Vec) (D m : ℤ) (hd : D ≠ 0)
    (iso : ∀ v, sq (A v) = D^2 * sq v)
    (z w : Vec) (hw : A (seed + (m * D) • z) = D • w) :
    sq (w - m • A z) = 11 := by
  let u := w - m • A z
  have he : A seed = D • u := by
    rw [map_add, map_smul] at hw
    dsimp [u]
    rw [smul_sub, smul_smul, mul_comm D]
    exact eq_sub_of_add_eq hw
  have h := iso seed
  rw [he, show sq seed = 11 by decide] at h
  have hu : sq u = 11 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [← h]
    simp [sq]
    ring
  exact hu

/-- If a rational isometry takes the indicated starting vector to an
integral point, its signed sum cannot be divisible by nine. Signs and
permutations can be absorbed into the isometry. -/
theorem transfer (A : Vec →ₗ[ℤ] Vec) (D : ℤ) (hd : D ≠ 0)
    (iso : ∀ v, sq (A v) = D^2 * sq v)
    (z w : Vec) (hw : A (seed + (9 * D) • z) = D • w) :
    ¬ (9 : ℤ) ∣ w 0 + w 1 + w 2 := by
  have hn := norm_eleven _ (lift_seed A D 9 hd iso z w hw)
  simp at hn
  omega

/-- At modulus 27 the only sorted, normalized output is the very
same exceptional residue (1,1,3) that we started from. -/
theorem trapped (A : Vec →ₗ[ℤ] Vec) (D : ℤ) (hd : D ≠ 0)
    (iso : ∀ v, sq (A v) = D^2 * sq v)
    (z w : Vec) (hw : A (seed + (27 * D) • z) = D • w)
    (h01 : w 0 % 27 ≤ w 1 % 27) (h12 : w 1 % 27 ≤ w 2 % 27) (h2 : w 2 % 27 ≤ 13) :
    (w 0 % 27, w 1 % 27, w 2 % 27) = (1,1,3) := by
  let u := w - (27 : ℤ) • A z
  have h : sq u = 11 := lift_seed A D 27 hd iso z w hw
  unfold sq at h
  have a := tiny (a := u 0) (by nlinarith [sq_nonneg (u 1),sq_nonneg (u 2)])
  have b := tiny (a := u 1) (by nlinarith [sq_nonneg (u 0),sq_nonneg (u 2)])
  have c := tiny (a := u 2) (by nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)])
  have hu (i : Fin 3) : u i = w i - 27 * A z i := by simp [u]
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  simp only [Prod.mk.injEq]
  omega

#print axioms trapped
#print axioms transfer

end A286885

namespace A286885
open Finset Filter

def F (u : ℕ) := 1 + 2 * u^2

private theorem roots_aux {p x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : p^2 ∣ F x) (hy : p^2 ∣ F y) (hle : x ≤ y) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  have hc := (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp)
  have he := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have he' : x^2 ≡ y^2 [MOD p^2] :=
    Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2) (he.add_left_cancel' 1)
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle 2)).mp he'
  rw [show y^2-x^2 = (y-x)*(x+y) by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [Nat.add_sub_cancel_left, Nat.sub_eq_of_eq_add (by ring :
          (x+k)^2 = k*(x+(x+k))+x^2)]] at hd
  by_cases ha : p ∣ y-x
  · have hb : ¬ p ∣ x+y := by
      intro h
      have hh := Nat.dvd_sub h ha
      rw [show x+y-(y-x) = 2*x by omega] at hh
      have hpx := hc.dvd_of_dvd_mul_left hh
      have hfx := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hx
      exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right
        (dvd_pow hpx (by decide : 2 ≠ 0)) 2)).mp hfx)
    left
    exact (Nat.modEq_iff_dvd' hle).mpr (((hp.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_right hd)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_left hd)

private theorem roots {p x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : p^2 ∣ F x) (hy : p^2 ∣ F y) :
    x ≡ y [MOD p^2] ∨ p^2 ∣ x+y := by
  rcases le_total x y with h|h
  · exact roots_aux hp hp5 hx hy h
  · exact (roots_aux hp hp5 hy hx h).imp Nat.ModEq.symm (by rw [add_comm]; exact id)

private def hits (a M N p : ℕ) := (range N).filter fun n => p^2 ∣ F (a+M*n)

private theorem few_hits {a M N p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hM : p.Coprime M) :
    (hits a M N p).card ≤ 2 * (N / p^2 + 1) := by
  classical
  by_cases h : (hits a M N p).Nonempty
  · obtain ⟨j,hj⟩ := h
    let pos (n : ℕ) := a+M*j ≡ a+M*n [MOD p^2]
    let f (n : ℕ) := (decide (pos n),n / p^2)
    have hcard : (hits a M N p).card ≤
        ((univ : Finset Bool) ×ˢ range (N/p^2+1)).card := by
      apply card_le_card_of_injOn f
      · intro n hn
        have hle := Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le (c := p^2)
        exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp [f]; omega)⟩
      intro x hx y hy he
      simp only [f,Prod.mk.injEq,decide_eq_decide] at he
      have hh : a+M*x ≡ a+M*y [MOD p^2] := by
        by_cases h1 : pos x
        · exact Nat.ModEq.trans (Nat.ModEq.symm h1) (he.1.mp h1)
        have h2 := mt he.1.mpr h1
        have r (z : ℕ) (hz : z ∈ hits a M N p) (hn : ¬ pos z) :=
          Nat.modEq_zero_iff_dvd.mpr ((roots hp hp5 (mem_filter.mp hj).2
            (mem_filter.mp hz).2).resolve_left hn)
        exact ((r x hx h1).trans (r y hy h2).symm).add_left_cancel' _
      have hxy : x ≡ y [MOD p^2] :=
        Nat.ModEq.cancel_left_of_coprime (hM.pow_left 2) (hh.add_left_cancel' _)
      rw [← Nat.mod_add_div x (p^2), ← Nat.mod_add_div y (p^2), he.2,
        show x % p^2 = y % p^2 from hxy]
    simpa using hcard
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem total_hits (a M N X : ℕ) (hX : 5 ≤ X)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≤ X ∧ p.Coprime M) :
    ((S.biUnion (hits a M N)).card : ℝ) ≤ N / 2 + 2 * (Nat.primeCounting X : ℝ) := by
  let f (i : ℕ) : ℝ := -(2 * N / (i - 1 : ℝ))
  have sub : S ⊆ Ico 5 (X+1) := by
    intro p hp
    obtain ⟨_,h,h',_⟩ := hs p hp
    exact mem_Ico.mpr ⟨h,by omega⟩
  have bound : ∑ i ∈ S, (f (i+1)-f i) ≤ (N : ℝ) / 2 := by
    calc
      _ ≤ ∑ i ∈ Ico 5 (X+1), (f (i+1)-f i) := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro i hi _
        have h : (5 : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
        simp only [f,Nat.cast_succ,add_sub_cancel_right]
        exact sub_nonneg.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
          (by linarith) (by linarith)))
      _ = f (X+1) - f 5 := sum_Ico_sub f (by omega)
      _ ≤ _ := by
        norm_num [f]
        linarith [show (0:ℝ) ≤ 2*N/X by positivity]
  have hcard : S.card ≤ Nat.primeCounting X := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2.2.1,(hs p hp).1⟩
  calc
    _ ≤ (↑(∑ p ∈ S, (hits a M N p).card) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ i ∈ S, ((f (i+1)-f i) + 2) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hp,h5,_,hc⟩ := hs i hi
      have h : (5 : ℝ) ≤ i := by exact_mod_cast h5
      have hdiv : ((N / i^2 : ℕ) : ℝ) * (i:ℝ)^2 ≤ N := by
        exact_mod_cast Nat.div_mul_le_self N (i^2)
      have hd : ((N / i^2 : ℕ) : ℝ) * i * (i - 1 : ℝ) ≤ N := by
        nlinarith [show (0:ℝ) ≤ ((N / i^2 : ℕ) : ℝ) * i by positivity]
      have hv := (Nat.cast_le (α := ℝ)).mpr (few_hits (a:=a) (N:=N) hp h5 hc)
      push_cast at hv
      simp only [f,Nat.cast_succ,add_sub_cancel_right]
      have hpos : (0 : ℝ) < i - 1 := by linarith
      have hi' : (0 : ℝ) < i := by linarith
      apply hv.trans
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      linarith [show (S.card:ℝ) ≤ Nat.primeCounting X by exact_mod_cast hcard]

private theorem sparse (C L : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, 5 ≤ C*N ∧ L + (N : ℝ)/2 + 2 * Nat.primeCounting (C*N) < N := by
  have ht : Tendsto (fun n : ℕ => (C : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have he := ht.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1))
  have hl := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (8 * (Real.log 4 + 1) * C))
  obtain ⟨N,h,hlog,hN⟩ := (he.and (hl.and (eventually_ge_atTop (5+4*L)))).exists
  have hn : (5:ℝ) + 4*L ≤ N := by exact_mod_cast hN
  have hfloor : ⌊(C : ℝ) * N⌋₊ = C*N := by rw [← Nat.cast_mul,Nat.floor_natCast]
  rw [hfloor] at h
  change 8 * (Real.log 4 + 1) * C ≤ Real.log ((C : ℝ)*N) at hlog
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hg : (0:ℝ) < Real.log ((C : ℝ)*N) := lt_of_lt_of_le (by positivity) hlog
  have hu : (Nat.primeCounting (C*N) : ℝ) ≤ N / 8 := by
    apply h.trans
    have hmul := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) N)
    exact (div_le_iff₀ hg).mpr (by linarith)
  exact ⟨N,by nlinarith,by linarith⟩

private theorem local_good {a M n p : ℕ} (hm : 3 ∣ M) (h11 : 121 ∣ M)
    (ha : 2*a = 3+M) (hp : p.Prime) (hd : p^2 ∣ F (a+M*n)) :
    5 ≤ p ∧ p.Coprime M := by
  have he : 2 * F (a+M*n) = 11 + M * ((2*n+1)*(6+M*(2*n+1))) := by
    unfold F
    have hu : 2*(a+M*n) = 3+M*(2*n+1) := by linarith
    nlinarith [congrArg (fun z : ℕ => z^2) hu]
  have hc : p.Coprime M := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have hd' := dvd_mul_of_dvd_right hd 2
    rw [he] at hd'
    have hpa : p ∣ 11 := (Nat.dvd_add_left (dvd_mul_of_dvd_left h _)).mp
      (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd')
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hpa
    subst p
    have hf : 121 ∣ 11 := (Nat.dvd_add_left (dvd_mul_of_dvd_left h11 _)).mp hd'
    omega
  refine ⟨?_,hc⟩
  have h3 := hp.coprime_iff_not_dvd.mp hc
  by_contra! h
  have hh : p = 2 ∨ p = 3 := by
    revert hp
    clear * - h
    interval_cases p <;> decide
  rcases hh with rfl|rfl
  · have := dvd_trans (dvd_pow_self 2 (by decide : 2 ≠ 0)) hd
    unfold F at this
    omega
  · exact h3 hm

private theorem small_factor {p u : ℕ} (h : p^2 ≤ 1 + 2*u^2) : p ≤ 2*u+1 := by
  nlinarith

set_option maxHeartbeats 900000 in
/-- The selected progression contains arbitrarily large squarefree values. -/
theorem squarefree_values {a M : ℕ} (hm : 3 ∣ M) (h11 : 121 ∣ M)
    (ha : 2*a = 3+M) (L : ℕ) :
    ∃ n ≥ L, Squarefree (F (a+M*n)) := by
  let C := 2*(a+M)+1
  obtain ⟨N,hX,hN⟩ := sparse C L (by unfold C; omega)
  let S := (Nat.primesLE (C*N)).filter fun p => 5 ≤ p ∧ p.Coprime M
  have ht := total_hits a M N (C*N) hX S (by
    intro p hp
    obtain ⟨hp',h5,hc⟩ := mem_filter.mp hp
    obtain ⟨hle,pr⟩ := Nat.mem_primesLE.mp hp'
    exact ⟨pr,h5,hle,hc⟩)
  by_contra! h
  have sub : range N ⊆ range L ∪ S.biUnion (hits a M N) := by
    intro n hn
    have hn' := mem_range.mp hn
    by_cases hlt : n < L
    · exact mem_union.mpr (.inl (mem_range.mpr hlt))
    have hh := h n (by omega)
    rw [Nat.squarefree_iff_prime_squarefree] at hh
    push Not at hh
    obtain ⟨p,hp,hd⟩ := hh
    rw [← pow_two] at hd
    obtain ⟨h5,hc⟩ := local_good hm h11 ha hp hd
    have hle : p ≤ C*N := by
      have hh' := Nat.le_of_dvd (by unfold F; omega : 0 < F (a+M*n)) hd
      unfold F at hh'
      have hi : 2*(a+M*n)+1 ≤ C*N := by unfold C; nlinarith only [hn', Nat.mul_le_mul_left M hn'.le, Nat.mul_le_mul_left a (show 1 ≤ N by omega)]
      have hp' := small_factor hh'
      exact hp'.trans hi
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,h5,hc⟩,mem_filter.mpr ⟨hn,hd⟩⟩))
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range,card_range] at hcard
  have hr : (N : ℝ) ≤ L + ((S.biUnion (hits a M N)).card : ℝ) := by exact_mod_cast hcard
  linarith only [hr,ht,hN]

#print axioms squarefree_values

end A286885

namespace A286885

/-- No fixed odd common denominator can transfer all starting triples
to a normalized residue outside the exceptional list in R2.H2. -/
theorem obstruction (D L : ℕ) (hD : Odd D) :
    ∃ t : ℕ, L < t ∧ Squarefree t ∧ ¬ t.Prime ∧ t % 6 = 1 ∧
    ∃ v : Vec, sq v = 2*(t : ℤ) ∧ (v 0 % 27, v 1 % 27, v 2 % 27) = (1,1,3) ∧
    ∀ A : Vec →ₗ[ℤ] Vec, (∀ y, sq (A y) = (D : ℤ)^2 * sq y) →
    ∀ w : Vec, A v = (D : ℤ) • w →
      w 0 % 27 ≤ w 1 % 27 → w 1 % 27 ≤ w 2 % 27 → w 2 % 27 ≤ 13 →
      (w 0 % 27, w 1 % 27, w 2 % 27) = (1,1,3) := by
  let M := 3267*D
  let a := (3+M)/2
  obtain ⟨d,hd⟩ := hD
  have ha : 2*a = 3+M := by unfold a M; omega
  have hm : 3 ∣ M := by unfold M; omega
  have h11 : 121 ∣ M := by unfold M; omega
  obtain ⟨n,hn,hs⟩ := squarefree_values hm h11 ha (L+12)
  let u := a+M*n
  have hu : 2*u = 3 + M*(2*n+1) := by unfold u; linarith
  have hl : L+11 < F u := by
    have hm1 : 1 ≤ M := by unfold M; omega
    have hn' : n ≤ u := by unfold u; nlinarith
    unfold F
    nlinarith
  have hm' : 3 ∣ M*(2*n+1) := dvd_mul_of_dvd_left hm _
  have h11' : 121 ∣ M*(2*n+1) := dvd_mul_of_dvd_left h11 _
  have hu3 : 3 ∣ u := by omega
  have hf : 2*F u = 11 + (M*(2*n+1))*(6+M*(2*n+1)) := by
    unfold F
    nlinarith [congrArg (fun z : ℕ => z^2) hu]
  have hdiv : 11 ∣ F u := by
    have := dvd_mul_of_dvd_left h11' (6+M*(2*n+1))
    omega
  have hnpr : ¬ (F u).Prime := by
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hdiv
    omega
  have hmod : F u % 6 = 1 := by
    have := dvd_mul_of_dvd_left hu3 u
    unfold F
    rw [pow_two]
    omega
  let z : Vec := ![0,0,(121 : ℤ)*(2*n+1)]
  let v := seed + (27*(D:ℤ)) • z
  have hv : v = ![1,1,2*(u:ℤ)] := by
    have hh : 2*(u:ℤ) = 3 + (3267*(D:ℤ))*(2*n+1) := by exact_mod_cast hu
    funext i
    fin_cases i <;> simp [v,seed,z,hh]
    ring
  refine ⟨F u,by omega,hs,hnpr,hmod,v,?_,?_,?_⟩
  · rw [hv]
    change (1:ℤ)^2 + 1^2 + (2*(u:ℤ))^2 = 2*(F u : ℤ)
    unfold F
    push_cast
    ring
  · rw [hv]
    have hh : 2*(u:ℤ) = 3 + (3267*(D:ℤ))*(2*n+1) := by exact_mod_cast hu
    change ((1:ℤ)%27, (1:ℤ)%27, (2*(u:ℤ))%27) = (1,1,3)
    rw [hh]
    simp only [Prod.mk.injEq]
    rw [show (3267:ℤ)*D*(2*n+1) = 27*(121*(D:ℤ)*(2*n+1)) by ring, Int.add_mul_emod_self_left]
    decide
  · intro A hA w hw
    exact trapped A D (by omega) hA z w hw

private theorem parity (x : ℤ) :
    (x^2 % 4 = 0 ∧ 2 ∣ x) ∨ x^2 % 4 = 1 := by
  rw [pow_two,Int.mul_emod]
  have h0 := Int.emod_nonneg x (by decide : (4:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 4)
  have h2 := Int.emod_emod_of_dvd x (by decide : (2:ℤ) ∣ 4)
  interval_cases x % 4 <;> norm_num at * <;> omega

private theorem half (d : ℤ) (A : Vec →ₗ[ℤ] Vec)
    (iso : ∀ y, sq (A y) = (2*d)^2 * sq y) :
    ∃ B : Vec →ₗ[ℤ] Vec, (∀ y, sq (B y) = d^2 * sq y) ∧ ∀ y, A y = (2:ℤ) • B y := by
  let f : Vec → Vec := fun y i => A y i / 2
  have he (y : Vec) (i : Fin 3) : 2 * f y i = A y i := by
    have h : (4:ℤ) ∣ sq (A y) := by rw [iso]; exact ⟨d^2 * sq y, by ring⟩
    unfold sq at h
    have h0 := parity (A y 0)
    have h1 := parity (A y 1)
    have h2 := parity (A y 2)
    apply Int.mul_ediv_cancel'
    fin_cases i <;> simp <;> omega
  let B : Vec →ₗ[ℤ] Vec :=
    { toFun := f
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply]
        apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
        rw [mul_add,he,he,he,map_add]
        rfl
      map_smul' := by
        intro m a
        funext i
        change f (m • a) i = m * f a i
        apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
        rw [mul_left_comm,he,he,map_smul]
        rfl }
  have hb (y : Vec) : A y = (2:ℤ) • B y := funext fun i => (he y i).symm
  refine ⟨B,?_,hb⟩
  intro y
  have h := iso y
  rw [hb] at h
  simp [sq] at h ⊢
  linarith

def Blocked (v : Vec) (d : ℕ) : Prop :=
  ∀ A : Vec →ₗ[ℤ] Vec, (∀ y, sq (A y) = (d : ℤ)^2 * sq y) →
    ∀ w : Vec, A v = (d : ℤ) • w →
      w 0 % 27 ≤ w 1 % 27 → w 1 % 27 ≤ w 2 % 27 → w 2 % 27 ≤ 13 →
      (w 0 % 27, w 1 % 27, w 2 % 27) = (1,1,3)

private theorem double {v : Vec} {d : ℕ} (h : Blocked v d) : Blocked v (2*d) := by
  intro A hA w hw
  push_cast at hA hw
  obtain ⟨B,hB,he⟩ := half d A hA
  apply h B hB w
  rw [he,mul_smul] at hw
  funext i
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (congrFun hw i)

private theorem divisor {v : Vec} {d m : ℕ} (h : Blocked v m) (hd : d ∣ m) :
    Blocked v d := by
  obtain ⟨k,rfl⟩ := hd
  intro A hA w hw
  apply h ((k:ℤ) • A) _ w
  · change (k:ℤ) • A v = _
    rw [hw,Nat.cast_mul,mul_smul,smul_comm (k:ℤ) (d:ℤ)]
  · intro y
    change sq ((k:ℤ) • A y) = _
    rw [show sq ((k:ℤ) • A y) = (k:ℤ)^2 * sq (A y) by simp [sq]; ring,hA]
    push_cast
    ring

theorem bounded_denominators (B L : ℕ) :
    ∃ t : ℕ, L < t ∧ Squarefree t ∧ ¬ t.Prime ∧ t % 6 = 1 ∧
    ∃ v : Vec, sq v = 2*(t : ℤ) ∧ (v 0 % 27, v 1 % 27, v 2 % 27) = (1,1,3) ∧
    ∀ d : ℕ, 0 < d → d ≤ B → Blocked v d := by
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos B).ne'
  obtain ⟨t,hl,hs,hp,ht,v,hv,hr,h⟩ := obstruction m L hm
  have lift (j : ℕ) : Blocked v (2^j*m) := by
    induction j with
    | zero => simpa only [pow_zero,one_mul] using (show Blocked v m from h)
    | succ j ih => rw [pow_succ',mul_assoc]; exact double ih
  refine ⟨t,hl,hs,hp,ht,v,hv,hr,?_⟩
  intro d hd hB
  apply divisor (lift k)
  rw [← he]
  exact Nat.dvd_factorial hd hB

#print axioms bounded_denominators

end A286885
