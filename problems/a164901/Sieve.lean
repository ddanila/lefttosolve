import Square

/-! A second-moment bound on prime squares in A164901.
Square is the unchanged R1.H1 proof by @MBimrose, importing R1 by @perturbedmuffin. -/

namespace A164901
open Finset OMA.S_oeis_a164901 OMA.R_oeis_a164901_R1

private noncomputable def sign (S : Finset ℕ) (p : ℕ) (r : ZMod p) : ℤ := by
  classical
  let f := fun y : ZMod p => if ∃ x ∈ S, (x : ZMod p) = y then (1:ℤ) else 0
  exact f r - f (-r)

private lemma zeroSum (S : Finset ℕ) (p : ℕ) [NeZero p] :
    ∑ r : ZMod p, sign S p r = 0 := by
  classical
  unfold sign
  dsimp only
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.neg (ZMod p)) _).symm

private lemma unitBound (S : Finset ℕ) (p : ℕ) (r : ZMod p) :
    -1 ≤ sign S p r ∧ sign S p r ≤ 1 := by
  unfold sign
  dsimp only
  split_ifs <;> omega

private lemma period (S : Finset ℕ) {p q : ℕ} [NeZero p] [NeZero q]
    (h : Nat.Coprime p q) :
    ∑ x ∈ range (p*q), sign S p x * sign S q x = 0 := by
  let e := ZMod.chineseRemainder h
  let F := fun z : ZMod p × ZMod q => sign S p z.1 * sign S q z.2
  calc
    _ = ∑ z : ZMod (p*q), F (e z) := by
      refine sum_bij (fun i _ => (i : ZMod (p*q))) (by simp) ?_ ?_ ?_
      · intro i hi j hj eq
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi),
          Nat.mod_eq_of_lt (mem_range.mp hj)] using congrArg ZMod.val eq
      · intro z _
        exact ⟨z.val,mem_range.mpr z.val_lt,ZMod.natCast_zmod_val z⟩
      · intro i _
        rw [map_natCast]
        rfl
    _ = ∑ z, F z := e.toEquiv.sum_comp F
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp [F, ← mul_sum, zeroSum]

private lemma cross (S : Finset ℕ) {N U p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hl : N ≤ p*q) (hu : p*q ≤ U) :
    ∑ x ∈ range N, sign S p x * sign S q x ≤
      (if p = q then (N:ℤ) else 0) + (↑(U-N) : ℤ) := by
  have bound (x : ℕ) : -1 ≤ sign S p x * sign S q x ∧ sign S p x * sign S q x ≤ 1 := by
    have := unitBound S p x
    have hh := unitBound S q x
    constructor <;> nlinarith
  split
  · have hh := sum_le_sum (s := range N) fun x _ => (bound x).2
    simp at hh
    omega
  next h =>
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero q := ⟨hq.ne_zero⟩
    have z := period S ((Nat.coprime_primes hp hq).mpr h)
    let f := fun x : ℕ => sign S p x * sign S q x
    have eq := sum_range_add f N (p*q-N)
    rw [Nat.add_sub_of_le hl] at eq
    have low := sum_le_sum (s := range (p*q-N)) fun x _ => (bound (N+x)).1
    simp only [sum_const,card_range,nsmul_eq_mul,mul_neg_one] at low
    unfold f at eq
    omega

/-- The nonzero residue sets at the sieving primes miss their negatives. -/
theorem intervalSieve (S P : Finset ℕ) (N U : ℕ) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (bounds : ∀ p ∈ P, ∀ q ∈ P, N ≤ p*q ∧ p*q ≤ U)
    (avoid : ∀ p ∈ P, ∀ x ∈ S, ∀ y ∈ S, ¬ p ∣ x+y) :
    S.card * P.card ≤ N + P.card * (U-N) := by
  classical
  by_cases hem : P = ∅
  · simp [hem]
  have pos : 0 < (P.card : ℤ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
  let f := fun (p x : ℕ) => sign S p x
  let g := fun x => ∑ p ∈ P, f p x
  have large (x : ℕ) (hx : x ∈ S) : g x = P.card := by
    have one (p : ℕ) (hpp : p ∈ P) : f p x = 1 := by
      have neg : ¬ ∃ y ∈ S, (y : ZMod p) = -(x : ZMod p) := by
        rintro ⟨y,hy,he⟩
        apply avoid p hpp x hx y hy
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,he,add_neg_cancel]
      have yes : ∃ y ∈ S, (y : ZMod p) = x := ⟨x,hx,rfl⟩
      simp [f,sign,yes,neg]
    simpa [g] using sum_congr (s₁ := P) (s₂ := P) rfl one
  have hi (p : ℕ) (hpp : p ∈ P) :
      ∑ q ∈ P, ∑ x ∈ range N, f p x * f q x ≤ (N:ℤ) + P.card * (↑(U-N) : ℤ) := by
    have h := sum_le_sum (s := P) fun q hq =>
      cross S (hp p hpp) (hp q hq) (bounds p hpp q hq).1 (bounds p hpp q hq).2
    simpa [sum_add_distrib,hpp,f] using h
  have est : (S.card : ℤ) * P.card^2 ≤
      P.card * ((N:ℤ) + P.card * (↑(U-N) : ℤ)) := by
    calc
      _ = ∑ x ∈ S, g x ^ 2 := by
        rw [sum_congr rfl (fun x hx => congrArg (fun z : ℤ => z^2) (large x hx))]
        simp
      _ ≤ ∑ x ∈ range N, g x ^ 2 := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ range N, f p x * f q x := by
        simp only [g,pow_two,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
        simp only [mul_comm]
      _ ≤ _ := by simpa using sum_le_sum hi
  have h := le_of_mul_le_mul_left (show (P.card : ℤ) * (S.card * (P.card : ℤ)) ≤
      P.card * ((N:ℤ) + P.card * (↑(U-N) : ℤ)) by linarith only [est]) pos
  exact_mod_cast h

private theorem noPair {a : ℕ → ℕ} (ha : IsA164901 a) {p x y : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (ht : IsTerm a (p^2))
    (hx : IsTerm a x) (hy : IsTerm a y)
    (hpx : p < x) (hxt : x < p^2) (hyt : y < p^2) : ¬ p ∣ x+y := by
  intro hd
  have dv : p ∣ p^2 := dvd_pow_self p (by decide)
  rcases lt_trichotomy x y with h|h|h
  · have hc := cop_of_terms_lt ha ht hx hy h hyt
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dv hd)
  · subst y
    rw [← two_mul] at hd
    have d := (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
    have hpt := isTerm_of_dvd ha ht dv hp.one_lt (hpx.trans hxt)
    exact false_of_prime_dvd_two_terms ha ht hp dv hpt hx d hxt hpx.ne'
  · have hc := cop_of_terms_lt ha ht hy hx h hxt
    rw [add_comm] at hd
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dv hd)

/-- Candidate roots of composite terms, including any exception to R1.H2. -/
noncomputable def roots (a : ℕ → ℕ) (L U : ℕ) : Finset ℕ := by
  classical
  exact (Icc L U).filter fun p => p.Prime ∧ IsTerm a (p^2)

/-- A bound for the number of prime squares among terms, with a fully
arithmetic coefficient. The auxiliary primes are strictly below L². -/
theorem squareBound {a : ℕ → ℕ} (ha : IsA164901 a) (L U : ℕ)
    (hl : 2 < L) (hu : 6 ≤ U) :
    ((Ico (U+5) (L^2)).filter Nat.Prime).card * (roots a L U).card ≤
    2 * (L^2 + (roots a L U).card * (U^2 - L^2)) := by
  classical
  let S := (Ioo U (L^2)).filter (IsTerm a)
  let P := roots a L U
  have spec (p : ℕ) (h : p ∈ P) :
      (L ≤ p ∧ p ≤ U) ∧ p.Prime ∧ IsTerm a (p^2) := by
    simpa [P,roots] using h
  have small := intervalSieve S P (L^2) (U^2)
    (fun x hx => mem_range.mpr (mem_Ioo.mp (mem_filter.mp hx).1).2)
    (fun p h => (spec p h).2.1)
    (by
      intro p hp q hq
      simp only [pow_two]
      exact ⟨Nat.mul_le_mul (spec p hp).1.1 (spec q hq).1.1,
        Nat.mul_le_mul (spec p hp).1.2 (spec q hq).1.2⟩)
    (by
      intro p h x hx y hy
      obtain ⟨⟨lp,pu⟩,hp,ht⟩ := spec p h
      obtain ⟨hx',tx⟩ := mem_filter.mp hx
      obtain ⟨hy',ty⟩ := mem_filter.mp hy
      have le := Nat.pow_le_pow_left lp 2
      exact noPair ha hp (hl.trans_le lp) ht tx ty
        (pu.trans_lt (mem_Ioo.mp hx').1) ((mem_Ioo.mp hx').2.trans_le le)
        ((mem_Ioo.mp hy').2.trans_le le))
  let T := (Ico (U+5) (L^2)).filter Nat.Prime
  -- At most one shift of a term can be prime here, by reduction modulo 3.
  let shift := fun x : ℕ => if x % 3 = 1 then x + 4 else x + 2
  have sub : T ⊆ S ∪ S.image shift := by
    intro q hq
    obtain ⟨hq',pq⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ico.mp hq'
    by_cases h : IsTerm a q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioo.mpr (by omega),h⟩)
    have hq3 : ¬ 3 ∣ q := by
      intro hd
      rcases (Nat.dvd_prime pq).mp hd with hh|hh <;> omega
    apply mem_union_right
    apply mem_image.mpr
    rcases absent_prime ha q pq (by omega) h with t|t
    · refine ⟨q-2,mem_filter.mpr ⟨mem_Ioo.mpr (by omega),t⟩,?_⟩
      unfold shift
      split <;> omega
    · refine ⟨q-4,mem_filter.mpr ⟨mem_Ioo.mpr (by omega),t⟩,?_⟩
      obtain ⟨i,hi',he⟩ := t
      have ht := not_three_dvd ha i hi'
      unfold shift
      split <;> omega
  have size : T.card ≤ 2*S.card := by
    have hu := (card_le_card sub).trans (card_union_le S (S.image shift))
    have hi : (S.image shift).card ≤ S.card := card_image_le
    omega
  exact (Nat.mul_le_mul_right P.card size).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 small)

theorem dyadic {a : ℕ → ℕ} (ha : IsA164901 a) (L K : ℕ) (hl : 6 ≤ L)
    (hk : 16 * L^2 < K * ((Ico (2*L+5) (L^2)).filter Nat.Prime).card) :
    (roots a L (2*L)).card ≤ K^2 := by
  classical
  let T := ((Ico (2*L+5) (L^2)).filter Nat.Prime).card
  change 16 * L^2 < K * T at hk
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by omega : 0 < K*T)
  let slot := fun p : ℕ => 4*p^2 / T
  have maps : ∀ p ∈ roots a L (2*L), slot p ∈ range K := by
    intro p hp
    have hu := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr
      (by nlinarith [Nat.pow_le_pow_left hu 2]))
  by_contra! h
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show (range K).card * K < _ by simpa [pow_two] using h)
  let F := (roots a L (2*L)).filter (fun p => slot p = i)
  change K < F.card at hi
  have ne := card_pos.mp (Nat.zero_lt_of_lt hi)
  let l := F.min' ne
  let u := F.max' ne
  have spec : ∀ p ∈ F, ((L ≤ p ∧ p ≤ 2*L) ∧ p.Prime ∧ IsTerm a (p^2)) ∧ 4*p^2/T = i := by
    intro p hp
    simpa [F,roots,slot] using hp
  obtain ⟨⟨⟨ll,lu⟩,_⟩,sl⟩ := spec l (min'_mem _ _)
  obtain ⟨⟨⟨ul,uu⟩,_⟩,su⟩ := spec u (max'_mem _ _)
  have gap : 4*(u^2-l^2) < T := by
    have e := Nat.mod_add_div (4*l^2) T
    have e' := Nat.mod_add_div (4*u^2) T
    rw [sl] at e
    rw [su] at e'
    have r := Nat.mod_lt (4*u^2) ht
    omega
  have sub : F ⊆ roots a l u := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hp,le_max' _ _ hp⟩,(spec p hp).1.2⟩
  have aux : T ≤ ((Ico (u+5) (l^2)).filter Nat.Prime).card := by
    apply card_le_card
    exact filter_subset_filter _ (Ico_subset_Ico (by omega) (Nat.pow_le_pow_left ll 2))
  let R := (roots a l u).card
  have est := (Nat.mul_le_mul_right R aux).trans (squareBound ha l u (by omega) (by omega))
  change T*R ≤ 2*(l^2 + R*(u^2-l^2)) at est
  have many := Nat.mul_le_mul_right T (show K ≤ R from hi.le.trans (card_le_card sub))
  nlinarith only [est,many,hk,Nat.mul_le_mul_right R gap.le,Nat.pow_le_pow_left lu 2]

private theorem count_le (L : ℕ) :
    Nat.primeCounting (L^2) ≤ 2*L+5 +
      ((Ico (2*L+5) (L^2)).filter Nat.Prime).card + 1 := by
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  let S := range (2*L+5)
  let P := (Ico (2*L+5) (L^2)).filter Nat.Prime
  have sub : (range (L^2+1)).filter Nat.Prime ⊆ S ∪ P ∪ {L^2} := by
    intro x hx
    simp only [S,P,mem_union,mem_range,mem_filter,mem_Ico,mem_singleton] at *
    grind
  have e := card_union_le (S ∪ P) {L^2}
  have d := card_union_le S P
  rw [card_singleton] at e
  have c : S.card = 2*L+5 := card_range _
  exact (card_le_card sub).trans (by change _ ≤ 2*L+5 + P.card + 1; omega)

private theorem analytic (x t : ℝ) (hx : 4096 ≤ x)
    (h : (x^2 * Real.log 2 - Real.log (x^2 + 1)) / Real.log (x^2) ≤
      2*x+5+t+1) : 16*x^2 < 64*Real.log x*t := by
  have xp : 0 < x := by linarith
  have e := Real.log_le_sub_one_of_pos (show 0 < x/64 by positivity)
  rw [Real.log_div xp.ne' (by norm_num)] at e
  have small : Real.log x ≤ x/32 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num)]
  have err := Real.log_le_log (show 0 < x^2+1 by positivity)
    (show x^2+1 ≤ (x+1)^2 by nlinarith)
  rw [Real.log_pow] at err
  norm_num at err
  have b := (div_le_iff₀ (Real.log_pos (show 1 < x^2 by nlinarith))).mp h
  rw [Real.log_pow] at b
  norm_num at b
  nlinarith only [b,err,Real.log_le_sub_one_of_pos (show 0 < x+1 by positivity),
    mul_le_mul_of_nonneg_left small (show 0 ≤ 2*x+6 by linarith),
    mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show 0 < x^2 by positivity),
    mul_le_mul_of_nonneg_left hx xp.le,xp]

/-- The number of prime roots in each dyadic interval is O(log² L). -/
theorem sparse {a : ℕ → ℕ} (ha : IsA164901 a) (L : ℕ) (hl : 4096 ≤ L) :
    (roots a L (2*L)).card ≤ ⌈64 * Real.log (L : ℝ)⌉₊ ^ 2 := by
  apply dyadic ha _ _ (by omega)
  let T := ((Ico (2*L+5) (L^2)).filter Nat.Prime).card
  have co : (Nat.primeCounting (L^2) : ℝ) ≤ 2*(L:ℝ)+5+T+1 := by
    exact_mod_cast count_le L
  have h := (Chebyshev.pi_ge (L^2)).trans co
  push_cast at h
  have r := analytic L T (by exact_mod_cast hl) h
  have s := r.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast s

#print axioms sparse
end A164901
