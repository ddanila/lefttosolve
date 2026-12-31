import OMAStatements.S_oeis_a175402

/-!
For A175402, a bounded search of the trailing digits cannot work, even
on powers whose exponent is itself a power of three. The fold argument
follows @OriRune in A175402.R1. For unrestricted exponents see the
suffix construction by @dchaplinsky in A020665.R1.H2.R1. As there,
reducing modulo the next place value transfers a decimal digit.
-/

open Finset OMA.S_oeis_a175402

namespace DecimalTail

def tower (j : ℕ) := 2 ^ (81 ^ j)
def word (j : ℕ) := Nat.ofDigits (10 : ℕ) (List.replicate (4*j) 3 ++ [2])

private theorem hfold (ds : List ℕ) (b : ℕ) :
    ds.foldl (· ^ ·) b = b ^ ds.prod := by
  induction ds generalizing b with
  | nil => simp
  | cons h t ih => simp [ih, pow_mul]

theorem reachable (j : ℕ) : step (word j) = tower j := by
  have hd : Nat.digits 10 (word j) = List.replicate (4*j) 3 ++ [2] := by
    refine Nat.digits_ofDigits _ (by decide) _ ?_ ?_
    · intro l hl
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hl
      rcases hl with ⟨_, rfl⟩ | rfl <;> decide
    · simp
  unfold step tower
  rw [hd]
  simp [List.reverse_append, hfold, List.prod_replicate, pow_mul, show 3^4 = 81 by decide]

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem lift5 {a b k : ℕ} (hb : b < a) (hm : 5 ∣ a - b)
    (hu : ¬ 5 ∣ a) (hk : k ≠ 0) :
    padicValNat 5 (a^k - b^k) = padicValNat 5 (a-b) + padicValNat 5 k :=
  padicValNat.pow_sub_pow (by decide) hb hm hu hk

private theorem valOne {n : ℕ} (h : 5 ∣ n) (hh : ¬ 25 ∣ n) :
    padicValNat 5 n = 1 := by
  have hn : n ≠ 0 := fun h0 => hh (h0 ▸ dvd_zero _)
  have hlo : 1 ≤ padicValNat 5 n := (padicValNat_dvd_iff_le hn).mp (by simpa using h)
  have hhi : ¬ 2 ≤ padicValNat 5 n := fun he => hh ((padicValNat_dvd_iff_le hn).mpr he)
  omega

theorem jump (j k : ℕ) (hk : 0 < k) :
    padicValNat 5 (tower (j+k) - tower j) = 2 + padicValNat 5 k := by
  have hx : 1 < 81^k := one_lt_pow₀ (by decide) hk.ne'
  have hg : padicValNat 5 (81^k - 1) = 1 + padicValNat 5 k := by
    have h := lift5 (show 1 < 81 by decide) (by decide) (by decide) hk.ne'
    rw [one_pow, show padicValNat 5 (81-1) = 1 from valOne (by decide) (by decide)] at h
    exact h
  obtain ⟨q,hq⟩ : 4 ∣ 81^k - 1 := by
    apply (Nat.modEq_iff_dvd' hx.le).mp
    simpa using (show 1 ≡ 81 [MOD 4] by decide).pow k
  have qp : 0 < q := by omega
  rw [hq, padicValNat.mul (by decide) qp.ne', padicValNat.eq_zero_of_not_dvd
    (show ¬ 5 ∣ 4 by decide), zero_add] at hg
  have hn := lift5 (show 1 < 16 by decide) (by decide) (by decide)
    (show 81^j*q ≠ 0 by positivity)
  rw [one_pow, show padicValNat 5 (16-1) = 1 from valOne (by decide) (by decide),
    padicValNat.mul (by positivity) qp.ne', padicValNat.pow, padicValNat.eq_zero_of_not_dvd
    (show ¬ 5 ∣ 81 by decide), hg] at hn
  have he : 81 ^ (j+k) = 81 ^ j + 4 * (81 ^ j * q) := by
    rw [pow_add, show 81^k = 1 + 4*q by omega]
    ring
  unfold tower
  rw [he, pow_add, pow_mul, show 2^4 = 16 by decide, ← Nat.mul_sub_one,
    padicValNat.mul (by positivity) (Nat.sub_ne_zero_of_lt
      (one_lt_pow₀ (by decide) (by positivity))), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ 2 by decide), hn]
  omega


private theorem tower_lt {j k : ℕ} (hk : 0 < k) : tower j < tower (j+k) :=
  Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (by omega))

theorem sameSuffix {D j k : ℕ} (hj : D ≤ j) (hk : 0 < k)
    (hv : D ≤ 2 + padicValNat 5 k) : tower j ≡ tower (j+k) [MOD 10^D] := by
  have he (m : ℕ) (hm : D ≤ m) : tower m ≡ 0 [MOD 2^D] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (hm.trans (Nat.lt_pow_self (by decide)).le))
  rw [show 10^D = 2^D * 5^D by rw [← mul_pow]; rfl]
  refine (Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 2 5 by decide).pow D D)).mp
    ⟨(he j hj).trans (he _ (by omega)).symm, ?_⟩
  rw [Nat.modEq_iff_dvd' (tower_lt hk).le,
    padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (tower_lt hk)), jump _ _ hk]
  exact hv

/-- Two lifts of the same low D digits differ even modulo five
in their next digit. -/
theorem nextDigit {D j k : ℕ} (hj : D ≤ j) (hk : 0 < k)
    (he : D = 2 + padicValNat 5 k) :
    tower j / 10^D % 5 ≠ tower (j+k) / 10^D % 5 := by
  have low := sameSuffix hj hk he.le
  intro hh
  have hm : tower j ≡ tower (j+k) [MOD 10^D * 5] := by
    unfold Nat.ModEq at low ⊢
    rw [Nat.mod_mul, Nat.mod_mul (x := tower (j+k)), low, hh]
  have dvd : 5^(D+1) ∣ 10^D * 5 := by
    rw [pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (show 5 ∣ 10 by decide) D) (dvd_refl 5)
  have hv := (padicValNat_dvd_iff_le (p := 5) (n := D+1)
    (Nat.sub_ne_zero_of_lt (tower_lt (j := j) hk))).mp (dvd.trans hm.dvd')
  rw [jump _ _ hk] at hv
  omega

/-- Nonzero decimal suffix of length D. -/
def good (D j : ℕ) := ∀ i < D, tower j / 10^i % 10 ≠ 0

def stride (D : ℕ) := 5^(D-2)

private theorem addVal {u v D : ℕ} (hd : 2 ≤ D) (h : u < v) (hv : v < 5) :
    2 + padicValNat 5 (stride D * (v-u)) = D := by
  have hu : ¬ 5 ∣ v-u := by omega
  unfold stride
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hu]
  omega

def digit (D j u : ℕ) := tower (j + stride D * u) / 10^D % 5

theorem different {D j : ℕ} (hj : D ≤ j) (hd : 2 ≤ D) {u v : ℕ}
    (huv : u < v) (hv : v < 5) : digit D j u ≠ digit D j v := by
  have hp : 0 < stride D := by unfold stride; positivity
  have h := nextDigit (show D ≤ j + stride D * u by omega)
    (show 0 < stride D * (v-u) by exact Nat.mul_pos hp (by omega))
    (addVal hd huv hv).symm
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le huv.le] at h
  exact h

theorem options {D j : ℕ} (hj : D ≤ j) (hd : 2 ≤ D) :
    ((range 5).filter fun u => digit D j u ≠ 0).card = 4 := by
  have inj : Set.InjOn (digit D j) ↑(range 5) := by
    intro u hu v hv h
    rcases lt_trichotomy u v with hlt | h' | hgt
    · exact (different hj hd hlt (mem_range.mp hv) h).elim
    · exact h'
    · exact (different hj hd hgt (mem_range.mp hu) h.symm).elim
  have cover : (range 5).image (digit D j) = range 5 := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · rw [card_image_of_injOn inj]
  have hz : 0 ∈ (range 5).image (digit D j) := by rw [cover]; decide
  obtain ⟨w, hw, hw'⟩ := mem_image.mp hz
  have hcard : ((range 5).filter fun u => digit D j u = 0).card = 1 := by
    apply card_eq_one.mpr
    refine ⟨w, ?_⟩
    ext x
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hx,hx'⟩ => inj hx hw (hx'.trans hw'.symm), by rintro rfl; exact ⟨hw,hw'⟩⟩
  have h := card_filter_add_card_filter_not (s := range 5) (fun u => digit D j u = 0)
  rw [hcard, card_range] at h
  exact Nat.add_left_cancel (show 1 + ((range 5).filter fun u => digit D j u ≠ 0).card =
      1 + 4 from h)


theorem low {D j u : ℕ} (hj : D ≤ j) (hd : 2 ≤ D) (hu : u < 5) (hg : good D j)
    (h : digit D j u ≠ 0) : good (D+1) (j + stride D * u) := by
  intro i hi
  by_cases he : i = D
  · subst i
    intro hz
    apply h
    unfold digit
    rw [← Nat.mod_mod_of_dvd _ (show 5 ∣ 10 by decide), hz]
  have hh : tower j ≡ tower (j + stride D * u) [MOD 10^D] := by
    by_cases hz : u = 0
    · simp [hz, Nat.ModEq]
    apply sameSuffix hj (Nat.mul_pos (by unfold stride; positivity) (by omega))
    simpa using (addVal hd (show 0 < u by omega) hu).ge
  have dvd : 10^i * 10 ∣ 10^D := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self, ← show tower j % (10^i * 10) =
      tower (j + stride D * u) % (10^i * 10) from hh.of_dvd dvd,
    Nat.mod_mul_right_div_self]
  exact hg i (by omega)

theorem initial {j : ℕ} (hj : 2 ≤ j) : good 2 j := by
  have hm : 2 ^ 81 ≡ 2 [MOD 25] := by decide
  have hk (t : ℕ) : tower t ≡ 2 [MOD 25] := by
    induction t with
    | zero => simp [tower, Nat.ModEq]
    | succ t ih =>
      unfold tower
      rw [pow_succ, pow_mul]
      exact (ih.pow _).trans hm
  have h4 : tower j ≡ 0 [MOD 4] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (hj.trans (Nat.lt_pow_self (by decide)).le))
  have hs : tower j ≡ 52 [MOD 100] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 4 25 by decide)).mp
      ⟨h4.trans (by decide), (hk j).trans (by decide)⟩
  intro i hi
  have he : 10^i * 10 ∣ 100 := by interval_cases i <;> decide
  rw [← Nat.mod_mul_right_div_self, show tower j % (10^i*10) = 52 % (10^i*10)
    from hs.of_dvd he]
  interval_cases i <;> decide


def follow (D j : ℕ) :=
  ((range 5).filter fun u => digit D j u ≠ 0).image (fun u => j + stride D * u)

theorem spread (D K : ℕ) (hd : 2 ≤ D) (hk : D ≤ K) :
    ∃ S : Finset ℕ, S.card = 4^(D-2) ∧ ∀ j ∈ S, K ≤ j ∧ j < K + stride D ∧ good D j := by
  induction D, hd using Nat.le_induction with
  | base =>
    exact ⟨{K}, by simp, fun j hj => by
      rw [mem_singleton.mp hj]
      exact ⟨le_rfl, by simp [stride], initial hk⟩⟩
  | succ D hd ih =>
    obtain ⟨A,hc,ha⟩ := ih (by omega)
    have hp : 0 < stride D := by unfold stride; positivity
    have mult : stride (D+1) = stride D * 5 := by
      unfold stride
      rw [show D + 1 - 2 = D - 2 + 1 by omega, pow_succ]
    have dis : (A : Set ℕ).PairwiseDisjoint (follow D) := by
      intro j hj l hl hjl
      have bj := ha j hj
      have bl := ha l hl
      apply disjoint_left.mpr
      intro m hm hn
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
      obtain ⟨v, hv, he⟩ := mem_image.mp hn
      rcases lt_trichotomy u v with h | h | h
      · have hb := Nat.mul_le_mul_left (stride D) h
        rw [Nat.mul_succ] at hb
        omega
      · subst v; omega
      · have hb := Nat.mul_le_mul_left (stride D) h
        rw [Nat.mul_succ] at hb
        omega
    refine ⟨A.biUnion (follow D), ?_, ?_⟩
    · rw [card_biUnion dis, sum_const_nat (m := 4), hc,
        show D + 1 - 2 = D - 2 + 1 by omega, pow_succ]
      intro j hj
      unfold follow
      rw [card_image_of_injOn]
      · exact options (by have := (ha j hj).1; omega) hd
      intro u _ v _ h
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
    intro m hm
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    have hu5 := mem_range.mp hu
    have hb := Nat.mul_le_mul_left (stride D) hu5
    rw [Nat.mul_succ] at hb
    obtain ⟨hj1,hj2,hj3⟩ := ha j hj
    rw [mult]
    exact ⟨by omega, by omega, low (by omega) hd hu5 hj3 hu'⟩


/-- For each suffix width, power exponents 81^j obtained from actual decimal
inputs survive that suffix test arbitrarily far out. This says nothing
about zeros in digits earlier than the suffix. -/
theorem reachable_suffix (D B : ℕ) :
    ∃ j > B, 10^D < step (word j) ∧ ∀ i < D, step (word j) / 10^i % 10 ≠ 0 := by
  let L := D + 2
  obtain ⟨S,hc,hs⟩ := spread L (B + 4*L) (by unfold L; omega) (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by rw [hc]; positivity)
  obtain ⟨hj1,_,goodj⟩ := hs j hj
  refine ⟨j, by unfold L at hj1; omega, ?_⟩
  rw [reachable]
  refine ⟨?_, fun i hi => goodj i (by unfold L; omega)⟩
  calc
    10 ^ D ≤ (2^4)^D := Nat.pow_le_pow_left (by decide) _
    _ = 2^(4*D) := (pow_mul _ _ _).symm
    _ < tower j := Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt
      (show 4*D ≤ j by unfold L at hj1; omega) (Nat.lt_pow_self (by decide)))

/-- A form of Furstenberg's topological orbit theorem, Corollary 1
of Roman Urban's 2008 survey. This section uses it as an explicit input. -/
def OrbitDensity : Prop :=
  ∀ p q : ℕ, 1 < p → 1 < q → p.Coprime q →
    ∀ x : ℝ, Irrational x → ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∃ a b : ℕ, u < Int.fract (↑(p^a*q^b : ℕ) * x) ∧
        Int.fract (↑(p^a*q^b : ℕ) * x) < v

open Real in
theorem logIrr : Irrational (log 2 / log 10) := by
  rintro ⟨q,hq⟩
  have hp : 0 < log 2 / log 10 := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have hq0 : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q by rw [hq]; exact hp.le)
  let a := q.num.toNat
  have he : (a:ℝ) / q.den = log 2 / log 10 := by
    rw [Rat.cast_def] at hq
    have ha : (a:ℝ) = (q.num:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    rwa [ha]
  have he' : (a:ℝ) * log 10 = q.den * log 2 := by
    have dn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [div_eq_div_iff dn (log_pos (by norm_num : (1:ℝ) < 10)).ne'] at he
    exact he.trans (mul_comm _ _)
  have heq : (10 : ℝ)^a = 2^q.den := by
    apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [log_pow, log_pow, he']
  have eq : (10:ℕ)^a = 2^q.den := by exact_mod_cast heq
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at eq
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) q.den_ne_zero).ne eq
  have bad : 5 ∣ 2^q.den :=
    eq ▸ (dvd_trans (by decide : 5 ∣ (10:ℕ)) (dvd_pow_self _ ha))
  exact (by decide : ¬5 ∣ (2:ℕ)) (Nat.prime_five.dvd_of_dvd_pow bad)

theorem holdSuffix {D E M : ℕ} (hD : 0 < D) (hE : D ≤ E) (hM : 0 < M)
    (hm : M ≡ 1 [MOD (5^D).totient]) :
    2 ^ E ≡ 2 ^ (E*M) [MOD 10^D] := by
  rw [show 10^D = 2^D * 5^D by rw [← mul_pow]; rfl]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 2 5 by decide).pow D D)).mp
  have he : E ≡ E*M [MOD (5^D).totient] := by simpa using hm.symm.mul_left E
  constructor
  · have h : E ≤ E*M := Nat.le_mul_of_pos_right _ hM
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hE)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (hE.trans h))).symm
  have hx : 1 < 5^D := one_lt_pow₀ (by decide) hD.ne'
  have hu := (show Nat.Coprime 2 5 by decide).pow_right D
  unfold Nat.ModEq at he ⊢
  rw [Nat.pow_totient_mod (k := E) hx hu, Nat.pow_totient_mod (k := E*M) hx hu, he]

def pairWord (r s : ℕ) :=
  Nat.ofDigits (10 : ℕ) ((List.replicate s 7 ++ List.replicate r 3) ++ [2])

theorem reachPair (r s : ℕ) : step (pairWord r s) = 2^(3^r * 7^s) := by
  have hd : Nat.digits 10 (pairWord r s) =
      (List.replicate s 7 ++ List.replicate r 3) ++ [2] := by
    refine Nat.digits_ofDigits _ (by decide) _ ?_ ?_
    · intro l hl
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hl
      rcases hl with (⟨_,rfl⟩|⟨_,rfl⟩)|rfl <;> decide
    · simp
  unfold step
  rw [hd]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [hfold, List.prod_append, List.prod_reverse, List.prod_reverse,
    List.prod_replicate, List.prod_replicate]


/-- Both ends of the same output can be constrained. No density result
is needed for the unbounded suffix statement above. -/
theorem ends (H : OrbitDensity) (D B : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) (hv' : v ≤ 1) :
    ∃ r s : ℕ, let y := step (pairWord r s)
               10^(2*D+B) < y ∧
               (∀ i < D, y / 10^i % 10 ≠ 0) ∧
               u < Int.fract (Real.log y / Real.log 10) ∧
               Int.fract (Real.log y / Real.log 10) < v := by
  let L := D + 2
  obtain ⟨S,hc,hs⟩ := spread L (4*(2*L+B)) (by unfold L; omega) (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by rw [hc]; positivity)
  obtain ⟨hj1,_,goodj⟩ := hs j hj
  let E := 81^j
  have he : j < E := Nat.lt_pow_self (by decide)
  have he' : 0 < E := by omega
  have hl : 0 < L := by unfold L; omega
  let m := (5^L).totient
  let t := m.totient
  have ht : 0 < t := Nat.totient_pos.mpr (Nat.totient_pos.mpr (by positivity))
  have cm3 : Nat.Coprime 3 m := by
    unfold m
    rw [Nat.totient_prime_pow Nat.prime_five hl, Nat.coprime_mul_iff_right]
    exact ⟨(show Nat.Coprime 3 5 by decide).pow_right _, by decide⟩
  have cm7 : Nat.Coprime 7 m := by
    unfold m
    rw [Nat.totient_prime_pow Nat.prime_five hl, Nat.coprime_mul_iff_right]
    exact ⟨(show Nat.Coprime 7 5 by decide).pow_right _, by decide⟩
  let p := 3^t
  let q := 7^t
  obtain ⟨a,b,ha,hb⟩ := H p q (one_lt_pow₀ (by decide) ht.ne') (one_lt_pow₀ (by decide) ht.ne')
    ((show Nat.Coprime 3 7 by decide).pow t t) _ (logIrr.natCast_mul he'.ne') u v hu hv hv'
  let M := p^a*q^b
  have hm : 0 < M := by unfold M p q; positivity
  have hM : M ≡ 1 [MOD m] := by
    have hc : p ≡ 1 [MOD m] := Nat.ModEq.pow_totient cm3
    have hd : q ≡ 1 [MOD m] := Nat.ModEq.pow_totient cm7
    simpa [M] using (hc.pow a).mul (hd.pow b)
  refine ⟨4*j+t*a,t*b,?_⟩
  have heq : step (pairWord (4*j+t*a) (t*b)) = 2^(E*M) := by
    rw [reachPair, pow_add, pow_mul 3 4, show 3^4 = 81 by decide, pow_mul 3 t, pow_mul 7 t,
      mul_assoc]
  dsimp only
  rw [heq]
  refine ⟨?_,?_,?_⟩
  · have h := Nat.le_mul_of_pos_right E hm
    calc
      10 ^ (2*D+B) ≤ (2^4)^(2*D+B) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(4*(2*D+B)) := (pow_mul _ _ _).symm
      _ < 2^(E*M) := Nat.pow_lt_pow_right (by decide) (by unfold L at hj1; omega)
  · intro i hi
    have h := holdSuffix hl (show L ≤ E by omega) hm hM
    have hd : 10^i * 10 ∣ 10^L := by rw [← pow_succ]; exact pow_dvd_pow _ (by unfold L; omega)
    rw [← Nat.mod_mul_right_div_self, ← show tower j % (10^i * 10) = 2^(E*M) % (10^i * 10)
      from h.of_dvd hd, Nat.mod_mul_right_div_self]
    exact goodj i (by unfold L; omega)
  · have h : Real.log ((2^(E*M):ℕ) : ℝ) / Real.log 10 = M * (E * (Real.log 2 / Real.log 10)) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    rw [h]
    exact ⟨ha,hb⟩


open Real in
private theorem fractLog {y : ℕ} (hy : 0 < y) :
    Int.fract (log y / log 10) = logb 10 y - (Nat.log 10 y : ℝ) := by
  have hc : log y / log 10 = logb 10 y := rfl
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
  rw [hc, Int.fract, ← Int.natCast_floor_eq_floor (logb_nonneg (by norm_num) hy')]
  have h := natFloor_logb_natCast 10 y
  norm_num only [Nat.cast_ofNat] at h
  rw [h, Int.cast_natCast]

open Real in
/-- Every specified nonempty decimal prefix is possible while the same
nonoverlapping suffix of arbitrary prescribed length avoids zero. Here
the prefix is specified by its integer value A. -/
theorem prescribed_prefix (H : OrbitDensity) {A : ℕ} (hA : 0 < A) (D B : ℕ) :
    ∃ r s k : ℕ, D+B ≤ k ∧ step (pairWord r s) / 10^k = A ∧
      ∀ i < D, step (pairWord r s) / 10^i % 10 ≠ 0 := by
  let L := Nat.log 10 A
  have hb : (1:ℝ) < 10 := by norm_num
  have ha : (0:ℝ) < A := by exact_mod_cast hA
  have hp (n : ℕ) : logb 10 ((10:ℝ)^n) = n := by
    rw [logb_pow, logb_self_eq_one hb, mul_one]
  have hu : 0 ≤ logb 10 A - L := by
    rw [sub_nonneg, ← hp L, logb_le_logb hb (by positivity) ha]
    exact_mod_cast Nat.pow_log_le_self 10 hA.ne'
  have hv : logb 10 A - L < logb 10 (A+1) - L :=
    sub_lt_sub_right (logb_lt_logb hb ha (by linarith)) _
  have hv' : logb 10 (A+1) - L ≤ 1 := by
    have hupp : (A:ℝ) + 1 ≤ 10^(L+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 10) A
    have h := logb_le_logb_of_le hb (by positivity) hupp
    rw [hp, Nat.cast_add, Nat.cast_one] at h
    linarith
  obtain ⟨r,s,hy,hd,h1,h2⟩ := ends H D (B+L) hu hv hv'
  let y := step (pairWord r s)
  have hy' : 0 < y := lt_trans (by positivity) hy
  have hyR : (0:ℝ) < y := by exact_mod_cast hy'
  have hl : 2*D+(B+L) ≤ Nat.log 10 y := Nat.le_log_of_pow_le (by decide) hy.le
  let k := Nat.log 10 y - L
  have hk : Nat.log 10 y = k + L := by unfold k; omega
  rw [fractLog hy', hk, Nat.cast_add] at h1 h2
  refine ⟨r,s,k,by omega,?_,hd⟩
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hi : (y:ℝ) < (A+1)*10^k := by
      rw [← logb_lt_logb_iff hb hyR (by positivity), logb_mul (by positivity) (by positivity), hp]
      linarith
    exact_mod_cast hi
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    have hi : (A:ℝ)*10^k < y := by
      rw [← logb_lt_logb_iff hb (by positivity) hyR, logb_mul (by positivity) (by positivity), hp]
      linarith
    exact_mod_cast hi.le

#print axioms prescribed_prefix

#print axioms reachable
#print axioms jump
#print axioms sameSuffix
#print axioms nextDigit
#print axioms different
#print axioms options
#print axioms low
#print axioms initial
#print axioms spread
#print axioms reachable_suffix
#print axioms ends
#print axioms logIrr
#print axioms holdSuffix
#print axioms reachPair
end DecimalTail
