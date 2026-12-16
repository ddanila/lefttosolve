import OMAReductions.R_oeis_a352920_R1
import Mathlib

/-!
Geometric weights for the all-ones neighbors of A109812. This adapts
the strict-image idea of @wzwzwz9394 (#2414296) and highest-bit deletion
of @brennanmceachran (#2479057), with the XOR identities of @vavo (#2612391).
Instead of counting layers, charge each proper residue to its own
mask. All charges there have distinct lower exponents, so they cost
at most a third of that mask's weight. Full residues on the upper
half cost at most a quarter of the total weight on the lower half.
-/
namespace MaskWeights
open Finset OMA.S_oeis_a352920 OMA.R_oeis_a352920_R1

private theorem counting (i : ℕ) (Q R : ℕ → ℕ)
    (bound : ∀ c < 2^i, R c ≤ c)
    (inj : ∀ c < 2^i, ∀ d < 2^i, Q c = Q d → R c = R d → c = d)
    (strict : ∀ c < 2^i, R c < c → Q c < Q (R c))
    (top : ∀ j < i, ∀ u < 2^j, R (2^j+u) = 2^j+u → Q (2^j+u) < Q u) :
    2*16^i ≤ 3*4^(Q 0)*11^i := by
  let w (c : ℕ) : ℚ := 4 ^ Q c
  let W (j : ℕ) := ∑ c ∈ range (2^j), w c
  let full (c : ℕ) := if R c = c then w c else 0
  let A (j : ℕ) := ∑ c ∈ range (2^j), full c
  have third (j : ℕ) (hj : j ≤ i) : 2*W j ≤ 3*A j := by
    have le : 2^j ≤ 2^i := Nat.pow_le_pow_right (by decide) hj
    let S := (range (2^j)).filter (fun c => R c ≠ c)
    have maps (c) (hc : c ∈ S) : R c ∈ range (2^j) := by
      have l := mem_range.mp (mem_filter.mp hc).1
      exact mem_range.mpr (lt_of_le_of_lt (bound c (by omega)) l)
    have cost : 3*(∑ c ∈ S, w c) ≤ W j := by
      rw [← sum_fiberwise_of_maps_to maps w, Finset.mul_sum]
      apply sum_le_sum
      intro d hd
      let T := S.filter fun c => R c = d
      have spec (c) (hc : c ∈ T) : c < 2^i ∧ R c = d ∧ Q c < Q d := by
        obtain ⟨hc,eq⟩ := mem_filter.mp hc
        obtain ⟨h,ne⟩ := mem_filter.mp hc
        have l := lt_of_lt_of_le (mem_range.mp h) le
        exact ⟨l,eq,eq ▸ strict c l (lt_of_le_of_ne (bound c l) ne)⟩
      have sub : T.image Q ⊆ range (Q d) := by
        intro a ha
        obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (spec c hc).2.2
      have inject : Set.InjOn Q T := by
        intro c hc b hb e
        exact inj c (spec c hc).1 b (spec b hb).1 e
          ((spec c hc).2.1.trans (spec b hb).2.1.symm)
      have estimate := sum_le_sum_of_subset_of_nonneg (f := fun a => (4 : ℚ)^a)
        sub (fun _ _ _ => by positivity)
      rw [sum_image inject] at estimate
      change 3*(∑ c ∈ T, (4 : ℚ)^Q c) ≤ (4 : ℚ)^Q d
      linarith [geom_sum_mul (4 : ℚ) (Q d)]
    have split : A j + (∑ c ∈ S, w c) = W j := by
      unfold A S W
      rw [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      by_cases hc : R c = c <;> simp [full,hc]
    linarith
  have grow (j : ℕ) (hj : j ≤ i) : (8 : ℚ)^j*A j ≤ 11^j*w 0 := by
    induction j with
    | zero =>
      have h := bound 0 (by positivity)
      simp [A,full,show R 0 = 0 by omega]
    | succ j ih =>
      have hji : j < i := hj
      have b : 4*(∑ u ∈ range (2^j), full (2^j+u)) ≤ W j := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro u hu
        unfold full w
        split
        next h =>
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (top j hji u (mem_range.mp hu) h)
        next => simp
      have a : A (j+1) = A j + ∑ u ∈ range (2^j), full (2^j+u) := by
        unfold A
        rw [pow_succ,mul_two,sum_range_add]
      have g : 8*A (j+1) ≤ 11*A j := by linarith [third j hji.le]
      rw [pow_succ,pow_succ]
      linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (8 : ℚ)^j),ih hji.le]
  have low : (2 : ℚ)^i ≤ W i := by
    have l : ∑ _c ∈ range (2^i), (1 : ℚ) ≤ W i :=
      sum_le_sum fun c _ => one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 4)
    simpa using l
  have e : (2 : ℚ)*16^i ≤ 3*4^(Q 0)*11^i := by
    have b := grow i le_rfl
    unfold w at b
    rw [show (16 : ℚ) = 8*2 by norm_num,mul_pow]
    linarith [mul_le_mul_of_nonneg_left (third i le_rfl) (by positivity : 0 ≤ (8 : ℚ)^i),
      mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (8 : ℚ)^i)]
  exact_mod_cast e

private def inv (i x : ℕ) := (2^i-1) ^^^ x
private lemma inv_low {i x : ℕ} (hx : x < 2^i) : inv i x < 2^i := by
  apply Nat.xor_lt_two_pow (by have := Nat.two_pow_pos i;omega) hx

private lemma inv_disjoint {i x : ℕ} (hx : x < 2^i) : inv i x &&& x = 0 := by
  unfold inv
  rw [Nat.and_xor_distrib_right, Nat.and_comm (2^i-1), Nat.and_two_pow_sub_one_of_lt_two_pow hx,
    Nat.and_self,Nat.xor_self]

private lemma inv_inv (i x : ℕ) : inv i (inv i x) = x := by
  unfold inv
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

private lemma inv_max {i x y : ℕ} (hy : y < 2^i) (hd : y &&& x = 0) : y &&& inv i x = y := by
  unfold inv
  rw [Nat.and_xor_distrib_left,hd,Nat.xor_zero,Nat.and_two_pow_sub_one_of_lt_two_pow hy]

private lemma uniqueB : Function.Injective b := by
  intro u v e
  have z : b 0 = 0 := rfl
  by_cases hu : 1 ≤ u
  · by_cases hv : 1 ≤ v
    · exact c_injOn hu hv e
    · rw [show v = 0 by omega,z] at e
      exact False.elim ((c_pos hu).ne' e)
  · by_cases hv : 1 ≤ v
    · rw [show u = 0 by omega,z] at e
      exact False.elim ((c_pos hv).ne e)
    · omega

private lemma adj (u : ℕ) : b u &&& b (u+1) = 0 := by
  cases u with
  | zero => exact Nat.zero_and _
  | succ => exact c_disjoint_succ (by omega)

private lemma increasing {u v : ℕ} (h : b u &&& b v = b u) (ne : b u ≠ b v) :
    b (u+1) < b (v+1) := by
  have neq : b (u+1) ≠ b (v+1) := fun e => ne (congrArg b (Nat.succ.inj (uniqueB e)))
  by_cases hu : 1 ≤ u
  · have hv : 1 ≤ v := by
      by_contra hv
      rw [show v = 0 by omega,show b 0 = 0 by rfl,Nat.and_zero] at h
      exact (c_pos hu).ne h
    have le := submask_mono hu hv h
    have hd : b (v+1) &&& b u = 0 := by
      rw [Nat.and_comm,← h,Nat.and_assoc,adj,Nat.and_zero]
    by_contra! hlt
    obtain ⟨j,hj,_,e⟩ := c_greedy_min hu (c_pos (s:=v+1) (by omega))
      (lt_of_le_of_ne hlt neq.symm) hd
    have := uniqueB e
    omega
  · have := c_pos (s:=v+1) (by omega)
    rw [show u = 0 by omega,show b (0+1) = 1 by rfl] at neq ⊢
    omega

private theorem result : H1 := by
  intro i n hi hn e q hq hsmall
  have hp : 32 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hn2 : 2 ≤ n := by
    by_contra hn2
    rw [show n = 1 by omega,show b 1 = 1 by rfl] at e
    omega
  have hm := adj (n-1)
  rw [Nat.sub_add_cancel hn,e] at hm
  have low {x : ℕ} (hx : x < 2^i) : ∃ j ≤ n, b j = x := by
    by_cases hz : x = 0
    · exact ⟨0,by omega,hz.symm⟩
    by_cases he : x = 2^i-1
    · exact ⟨n,le_rfl,e.trans he.symm⟩
    have hd : x &&& b (n-1) = 0 := by
      rw [← and_mersenne_eq_self_of_lt hx,Nat.and_assoc,Nat.and_comm (2^i-1),hm,Nat.and_zero]
    obtain ⟨j,hj,_,eq⟩ := c_greedy_min (s:=n-1) (by omega) (by omega : 0 < x)
      (by rw [Nat.sub_add_cancel hn,e];omega) hd
    exact ⟨j,by omega,eq⟩
  have allI (c : ℕ) : ∃ j, c < 2^i → j ≤ n ∧ b j = inv i c := by
    by_cases hc : c < 2^i
    · obtain ⟨j,hj,h⟩ := low (inv_low hc)
      exact ⟨j,fun _ => ⟨hj,h⟩⟩
    · exact ⟨0,fun h => (hc h).elim⟩
  choose I hI using allI
  by_contra missing
  let F (c : ℕ) := b (I c+1)
  let R (c : ℕ) := F c % 2^i
  let Q (c : ℕ) := if c = 0 then q+1 else F c / 2^i
  have sub (c : ℕ) (hc : c < 2^i) : R c &&& c = R c := by
    have h : F c &&& inv i c = 0 := by
      rw [← (hI c hc).2,Nat.and_comm]
      exact adj _
    have hd : R c &&& inv i c = 0 := by
      simpa only [Nat.and_mod_two_pow,Nat.mod_eq_of_lt (inv_low hc),Nat.zero_mod,R]
        using congrArg (fun x : ℕ => x % 2^i) h
    simpa only [inv_inv] using inv_max (Nat.mod_lt _ (Nat.two_pow_pos i)) hd
  have bound (c : ℕ) (hc : c < 2^i) : R c ≤ c :=
    le_trans (sub c hc).symm.le Nat.and_le_right
  have cap (c : ℕ) (hc : c < 2^i) (hz : c ≠ 0) : Q c ≤ q := by
    obtain ⟨le,eq⟩ := hI c hc
    have lt : I c < n := by
      by_contra h
      rw [show I c = n by omega,e] at eq
      apply hz
      rw [← inv_inv i c,← eq]
      exact Nat.xor_self _
    have big : 2^i ≤ q*2^i := Nat.le_mul_of_pos_left _ hq
    have fc : F c ≤ q*2^i := by
      by_cases pos : 1 ≤ I c
      · have hd : q*2^i &&& b (I c) = 0 := by
          have a : (q*2^i) &&& (2^i-1) = 0 :=
            and_mersenne_eq_zero_iff_dvd.mpr (dvd_mul_left _ _)
          rw [eq,← and_mersenne_eq_self_of_lt (inv_low hc),Nat.and_comm (inv i c),
            ← Nat.and_assoc,a,Nat.zero_and]
        by_contra! h
        obtain ⟨j,hj,_,ej⟩ := c_greedy_min pos (by omega : 0 < q*2^i) h hd
        have ne : j ≠ I c := by
          intro je
          rw [je,eq] at ej
          have := inv_low hc
          omega
        exact missing ⟨j,by omega,ej⟩
      · unfold F
        rw [show I c = 0 by omega,show b (0+1) = 1 by rfl]
        omega
    simp only [Q,if_neg hz]
    have a : F c / 2^i ≤ q*2^i / 2^i := Nat.div_le_div_right fc
    rwa [Nat.mul_div_cancel _ (Nat.two_pow_pos i)] at a
  have recover {c d : ℕ} (hc : c < 2^i) (hd : d < 2^i)
      (h : b (I c) = b (I d)) : c = d := by
    rw [(hI c hc).2,(hI d hd).2] at h
    simpa only [inv_inv] using congrArg (inv i) h
  have inj (c : ℕ) (hc : c < 2^i) (d : ℕ) (hd : d < 2^i)
      (h : Q c = Q d) (r : R c = R d) : c = d := by
    have z : Q 0 = q+1 := by simp [Q]
    by_cases hz : c = 0
    · by_cases dz : d = 0
      · omega
      · have := cap d hd dz
        rw [hz] at h
        omega
    by_cases dz : d = 0
    · have := cap c hc hz
      rw [dz] at h
      omega
    simp only [Q,if_neg hz,if_neg dz] at h
    unfold R at r
    have fe : F c = F d := by
      have a := Nat.mod_add_div (F c) (2^i)
      rw [r,h,Nat.mod_add_div] at a
      exact a.symm
    exact recover hc hd (congrArg b (Nat.succ.inj (uniqueB fe)))
  have rise {c d : ℕ} (hc : c < 2^i) (hd : d < 2^i) (lt : d < c)
      (hs : d &&& c = d) (res : d ≤ R c) : Q c < Q d := by
    by_cases dz : d = 0
    · rw [dz,show Q 0 = q+1 by simp [Q]]
      exact Nat.lt_succ_of_le (cap c hc (by omega))
    have fe : F c < F d := by
      apply increasing
      · rw [(hI c hc).2,(hI d hd).2]
        apply inv_max (inv_low hc)
        rw [Nat.and_comm,← hs,Nat.and_assoc,Nat.and_comm c,inv_disjoint hc,Nat.and_zero]
      · exact fun h => lt.ne' (recover hc hd h)
    simp only [Q,if_neg dz,if_neg (by omega : c ≠ 0)]
    by_contra! ge
    have a := Nat.add_le_add ((bound d hd).trans res) (Nat.mul_le_mul_left (2^i) ge)
    unfold R at a
    rw [Nat.mod_add_div,Nat.mod_add_div] at a
    omega
  have h := counting i Q R bound inj
    (fun c hc lt => rise hc (lt.trans hc) lt (sub c hc) le_rfl) (by
      intro j hj u hu full
      have a : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      rw [pow_succ] at a
      apply rise (by omega) (by omega) (by omega) _ (by omega)
      have t := Nat.two_pow_add_eq_or_of_lt hu 1
      rw [mul_one] at t
      rw [t,Nat.and_or_distrib_left,and_two_pow_eq_zero_of_lt hu,Nat.and_self,Nat.zero_or])
  rw [show Q 0 = q+1 by simp [Q]] at h
  omega

end MaskWeights

theorem OMA.solution : OMA.R_oeis_a352920_R1.H1 := MaskWeights.result
