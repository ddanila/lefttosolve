import OMAReductions.R_oeis_a338929_R1
import Mathlib

/-!
The density conjecture in OEIS A338929, https://oeis.org/A338929.

At time t = (p-1)/2 the two Brun forms are p and twice (p+1)/2.
Sieving odd primes gives a bound of order N / log(N)^2. Chebyshev's
lower bound suffices for the denominator. See @nijv (desk #526768)
and @GearoidDC (#970039) for earlier observations on omissions.

The upper sieve is extracted from the merged Erdos675 Brun proof
proofs/Erdos675.erdos_675.variants.brun.R1.H2.lean at 4b3042832c,
which credits @LordMike (PR #7395). The Euler product and scale
estimates also appear in our MO 288759 proof (PR #272075).
-/
namespace OMA.BrunH2

open Finset Asymptotics Filter
open scoped Classical

/- ## Part 1: Shifted upper-bound Brun-Hooley sieve on `range L` -/

/-- `W` is an admissible set of moduli: pairwise coprime, larger than `N`, coprime to `M'`. -/
def Adm (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M' b

/-- Indicator that every modulus in `S` divides some `a + s + M' * k` with `a ∈ A`. -/
noncomputable def ind (A : Finset ℕ) (s M' : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
  if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k then 1 else 0

/-- Weight of a block `P`; the coefficient of `S ⊆ P` is `c S.card`. -/
noncomputable def phi (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ind A s M' S k

/-- Density of a block weight. -/
noncomputable def dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))

/-- Mass of a block weight (bounds the remainder). -/
noncomputable def mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, |c S.card| * g ^ S.card

/-- Number of moduli in `P` that divide some `a + s + M' * k` with `a ∈ A`. -/
def nu (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
  (P.filter (fun b => ∃ a ∈ A, b ∣ a + s + M' * k)).card

/-- Coefficients of the inclusion-exclusion sum truncated at order `m`. -/
noncomputable def cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0

/-- Coefficients of the first omitted term of order `m + 1`. -/
noncomputable def cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0

/-- Elementary symmetric sum of degree `i` of the numbers `t b`, `b ∈ P`. -/
noncomputable def esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b

/-- Lower end (exclusive) of block `j`. -/
def lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j

/-- Upper end (inclusive) of block `j`. -/
def hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)

/-- Block `j` of the moduli: those in `(lo j, hi j]`. -/
def blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)

/-- Truncation order of block `j` when there are `n` blocks. Always even. -/
def mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))

/-- The integers `k ∈ range L` such that no modulus in `W` divides any `a + s + M' * k`. -/
def siftR (A : Finset ℕ) (s M' : ℕ) (W : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (range L).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k)

theorem adm_card_lt (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) :
    ∀ b ∈ W, A.card < b := by
  intro b hb
  have h1 : A.card ≤ N := by
    have := Finset.card_le_card hadm.1
    simpa using this
  have h2 := (hadm.2.2 b hb).1
  omega

theorem hit_mod_s (b a s M' k : ℕ) : b ∣ a + s + M' * (k % b) ↔ b ∣ a + s + M' * k :=
  Nat.ModEq.dvd_iff (((Nat.mod_modEq k b).mul_left M').add_left (a + s)) dvd_rfl

theorem hit_mod_of_dvd_s (b d a s M' k : ℕ) (hbd : b ∣ d) :
    b ∣ a + s + M' * (k % d) ↔ b ∣ a + s + M' * k :=
  Nat.ModEq.dvd_iff ((((Nat.mod_modEq k d).of_dvd hbd).mul_left M').add_left (a + s)) dvd_rfl

theorem hit_unique_s (A : Finset ℕ) (N s M' b k a a' : ℕ) (hA : A ⊆ Icc 1 N) (hb : N < b)
    (ha : a ∈ A) (ha' : a' ∈ A) (h : b ∣ a + s + M' * k) (h' : b ∣ a' + s + M' * k) : a = a' := by
  have hA1 := Finset.mem_Icc.mp (hA ha)
  have hA2 := Finset.mem_Icc.mp (hA ha')
  rcases le_total a a' with hle | hle
  · have key : b ∣ (a' + s + M' * k) - (a + s + M' * k) := Nat.dvd_sub h' h
    have e : (a' + s + M' * k) - (a + s + M' * k) = a' - a := by omega
    rw [e] at key
    have := Nat.eq_zero_of_dvd_of_lt key (by omega)
    omega
  · have key : b ∣ (a + s + M' * k) - (a' + s + M' * k) := Nat.dvd_sub h h'
    have e : (a + s + M' * k) - (a' + s + M' * k) = a - a' := by omega
    rw [e] at key
    have := Nat.eq_zero_of_dvd_of_lt key (by omega)
    omega

theorem hit_exists_s (s M' b a : ℕ) (hb : 0 < b) (hc : Nat.Coprime M' b) :
    ∃ r, r < b ∧ b ∣ a + s + M' * r := by
  have : NeZero b := ⟨hb.ne'⟩
  refine ⟨(-((a + s : ℕ) : ZMod b) * ((ZMod.unitOfCoprime M' hc)⁻¹ : (ZMod b)ˣ)).val,
    ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M' hc,
    mul_comm (-((a : ZMod b) + (s : ZMod b))) _, Units.mul_inv_cancel_left]
  exact add_neg_cancel _

theorem hit_inj_s (s M' b a r r' : ℕ) (hc : Nat.Coprime M' b) (hr : r < b) (hr' : r' < b)
    (h : b ∣ a + s + M' * r) (h' : b ∣ a + s + M' * r') : r = r' := by
  rcases le_total r r' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + s + M' * (r + d) = (a + s + M' * r) + M' * d := by ring
    rw [e] at h'
    have h2 : b ∣ M' * d := (Nat.dvd_add_right h).mp h'
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + s + M' * (r' + d) = (a + s + M' * r') + M' * d := by ring
    rw [e] at h
    have h2 : b ∣ M' * d := (Nat.dvd_add_right h').mp h
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega

theorem res_card_s (A : Finset ℕ) (N s M' b : ℕ) (hA : A ⊆ Icc 1 N) (hb : N < b)
    (hc : Nat.Coprime M' b) :
    ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + s + M' * r)).card = A.card := by
  choose f hf using fun a => hit_exists_s s M' b a (by omega) hc
  have himg : (range b).filter (fun r => ∃ a ∈ A, b ∣ a + s + M' * r) = A.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, a, ha, hdvd⟩
      exact ⟨a, ha, (hit_inj_s s M' b a r (f a) hc hr (hf a).1 hdvd (hf a).2).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hf a).1, a, ha, (hf a).2⟩
  rw [himg, Finset.card_image_of_injOn]
  intro a ha a' ha' heq
  have h1 := (hf a).2
  rw [heq] at h1
  exact hit_unique_s A N s M' b (f a') a a' hA hb ha ha' h1 (hf a').2

theorem crt_card (m n : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter (fun k => P (k % m) ∧ Q (k % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun k _ => (k % m, k % n))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, hk.2.1⟩, Nat.mod_lt _ hn, hk.2.2⟩
  · intro k hk k' hk' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    simp only [Prod.mk.injEq] at heq
    have h1 : k ≡ k' [MOD m] := heq.1
    have h2 : k ≡ k' [MOD n] := heq.2
    have h3 : k ≡ k' [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt hk'.1] at h3
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrs
    obtain ⟨⟨hrm, hPr⟩, hsn, hQs⟩ := hrs
    have hex : ∃ c, c < m * n ∧ c % m = r ∧ c % n = s := by
      refine ⟨(Nat.chineseRemainder h r s).1, Nat.chineseRemainder_lt_mul h r s hm.ne' hn.ne', ?_, ?_⟩
      · have := (Nat.chineseRemainder h r s).2.1
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hrm)
      · have := (Nat.chineseRemainder h r s).2.2
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hsn)
    obtain ⟨c, hlt, hcm, hcn⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by rw [hcm, hcn]; exact ⟨hPr, hQs⟩⟩,
      by simp [hcm, hcn]⟩

theorem period_card_s (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (S : Finset ℕ) (hS : S ⊆ W) :
    ((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k)).card =
      A.card ^ S.card := by
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert b S hbS ih =>
    intro hS
    have hbW : b ∈ W := hS (Finset.mem_insert_self b S)
    have hSW : S ⊆ W := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hSW
    have hbN := (hadm.2.2 b hbW).1
    have hc : Nat.Coprime M' b := (hadm.2.2 b hbW).2
    have hbpos : 0 < b := by omega
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => by
      have := (hadm.2.2 x (hSW hx)).1
      omega)
    have hcop : Nat.Coprime b (∏ x ∈ S, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      apply hadm.2.1 (Finset.mem_coe.mpr hbW) (Finset.mem_coe.mpr (hSW hx))
      rintro rfl
      exact hbS hx
    have hfilt : (range (b * ∏ x ∈ S, x)).filter (fun k => ∀ y ∈ insert b S, ∃ a ∈ A, y ∣ a + s + M' * k) =
        (range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + s + M' * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * (k % ∏ x ∈ S, x))) := by
      apply Finset.filter_congr
      intro k _
      have hb' : (∃ a ∈ A, b ∣ a + s + M' * k) ↔ (∃ a ∈ A, b ∣ a + s + M' * (k % b)) := by
        simp only [hit_mod_s]
      have hS' : (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * k) ↔
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * (k % ∏ x ∈ S, x)) := by
        constructor
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd_s y _ a s M' k hdv).mpr hd⟩
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd_s y _ a s M' k hdv).mp hd⟩
      simp only [Finset.forall_mem_insert]
      exact and_congr hb' hS'
    have hcrt : ((range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + s + M' * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * (k % ∏ x ∈ S, x)))).card =
        ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + s + M' * r)).card *
          ((range (∏ x ∈ S, x)).filter (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * r)).card :=
      crt_card b (∏ x ∈ S, x) hcop hbpos hSpos (fun r => ∃ a ∈ A, b ∣ a + s + M' * r)
        (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * r)
    rw [Finset.prod_insert hbS, Finset.card_insert_of_notMem hbS, pow_succ', hfilt, hcrt,
      res_card_s A N s M' b hadm.1 hbN hc, ih']

theorem periodic_count_ico (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s : ℕ) :
    ((Ico s (s + d)).filter P).card = ((range d).filter P).card := by
  have hP : Function.Periodic P d := fun k => propext (hper k)
  rw [Nat.filter_Ico_card_eq_of_periodic s d P hP, Nat.count_eq_card_filter_range]

theorem periodic_count_mul_zero (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (q : ℕ) :
    ((Ico 0 (q * d)).filter P).card = q * ((range d).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : (q + 1) * d = q * d + d := by ring
    rw [e, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, periodic_count_ico P d hper (q * d)]
    ring

theorem periodic_window (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s r : ℕ) (hr : r ≤ d) :
    ((Ico s (s + r)).filter P).card ≤ ((range d).filter P).card := by
  rw [← periodic_count_ico P d hper s]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))

theorem periodic_count_range_nat (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (L : ℕ) :
    L / d * ((range d).filter P).card ≤ ((range L).filter P).card ∧
      ((range L).filter P).card ≤
        L / d * ((range d).filter P).card + ((range d).filter P).card := by
  have hI : range L = Ico 0 (L / d * d) ∪ Ico (L / d * d) (L / d * d + L % d) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have h := Nat.div_add_mod' L d
    omega
  have hsplit : (range L).filter P = (Ico 0 (L / d * d)).filter P ∪
      (Ico (L / d * d) (L / d * d + L % d)).filter P := by
    rw [hI, Finset.filter_union]
  have hA := periodic_count_mul_zero P d hper (L / d)
  have hB := periodic_window P d hper (L / d * d) (L % d) (Nat.mod_lt L hd).le
  have hU := Finset.card_union_le ((Ico 0 (L / d * d)).filter P)
    ((Ico (L / d * d) (L / d * d + L % d)).filter P)
  have hL := Finset.card_le_card (Finset.subset_union_left
    (s₁ := (Ico 0 (L / d * d)).filter P)
    (s₂ := (Ico (L / d * d) (L / d * d + L % d)).filter P))
  rw [← hsplit] at hU hL
  constructor <;> omega

theorem periodic_count_range (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (L : ℕ) :
    |(((range L).filter P).card : ℝ) - L * ((((range d).filter P).card : ℝ) / d)| ≤
      (((range d).filter P).card : ℝ) := by
  obtain ⟨h1, h2⟩ := periodic_count_range_nat P d hd hper L
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hq := Nat.div_add_mod' L d
  have hr := Nat.mod_lt L hd
  have h1R : ((L / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) ≤
      (((range L).filter P).card : ℝ) := by exact_mod_cast h1
  have h2R : (((range L).filter P).card : ℝ) ≤
      ((L / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) + (((range d).filter P).card : ℝ) := by
    exact_mod_cast h2
  have hLR : (L : ℝ) = ((L / d : ℕ) : ℝ) * d + ((L % d : ℕ) : ℝ) := by exact_mod_cast hq.symm
  have hrd : ((L % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ ((L % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcdiv0 : (0 : ℝ) ≤ (((range d).filter P).card : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) hdR.le
  have hE : (d : ℝ) * ((((range d).filter P).card : ℝ) / d) = (((range d).filter P).card : ℝ) := by
    field_simp
  have he0 : 0 ≤ ((L % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) :=
    mul_nonneg hr0 hcdiv0
  have he1 : ((L % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) ≤
      (((range d).filter P).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hrd hcdiv0
    linarith
  have hkey : (L : ℝ) * ((((range d).filter P).card : ℝ) / d) =
      ((L / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) +
        ((L % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) := by
    rw [hLR]
    linear_combination ((L / d : ℕ) : ℝ) * hE
  rw [abs_le]
  constructor <;> linarith

theorem cnt_bound_range (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (S : Finset ℕ) (hS : S ⊆ W) (L : ℕ) :
    |∑ k ∈ range L, ind A s M' S k - L * ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ))| ≤
      (A.card : ℝ) ^ S.card := by
  have hdpos : 0 < ∏ b ∈ S, b := Finset.prod_pos (fun b hb => by
    have := (hadm.2.2 b (hS hb)).1
    omega)
  have key : ∀ k, ∀ b ∈ S, ∀ a, b ∣ a + s + M' * (k + ∏ c ∈ S, c) ↔ b ∣ a + s + M' * k := by
    intro k b hb a
    have hbd : b ∣ ∏ c ∈ S, c := Finset.dvd_prod_of_mem (fun c => c) hb
    have h := hit_mod_of_dvd_s b (∏ c ∈ S, c) a s M' (k + ∏ c ∈ S, c) hbd
    rw [Nat.add_mod_right, hit_mod_of_dvd_s b (∏ c ∈ S, c) a s M' k hbd] at h
    exact h.symm
  have hper : ∀ k, (∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * (k + ∏ c ∈ S, c)) ↔
      (∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k) := by
    intro k
    constructor
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mp hd⟩
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mpr hd⟩
  have hpc := periodic_count_range (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k)
    (∏ c ∈ S, c) hdpos hper L
  have hcard : ((((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k)).card : ℕ) : ℝ) =
      (A.card : ℝ) ^ S.card := by
    rw [period_card_s A N s M' W hadm S hS]
    push_cast
    ring
  have hprod : ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ)) =
      (A.card : ℝ) ^ S.card / ((∏ b ∈ S, b : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  simp only [ind, Finset.sum_boole]
  rw [hprod]
  rw [hcard] at hpc
  exact hpc

theorem ind_union (A : Finset ℕ) (s M' : ℕ) (R S : Finset ℕ) (k : ℕ) :
    ind A s M' (R ∪ S) k = ind A s M' R k * ind A s M' S k := by
  simp only [ind, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem block_lhs (A : Finset ℕ) (s M' : ℕ) (R P : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ range L, ind A s M' R k * (F k * phi A s M' P c k) =
      ∑ S ∈ P.powerset, c S.card * ∑ k ∈ range L, ind A s M' (R ∪ S) k * F k := by
  have h : ∀ k, ind A s M' R k * (F k * phi A s M' P c k) =
      ∑ S ∈ P.powerset, c S.card * (ind A s M' (R ∪ S) k * F k) := by
    intro k
    simp only [phi, Finset.mul_sum, ind_union]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

theorem block_rhs (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (δ X : ℝ) :
    X * (∏ b ∈ R, (g / (b : ℝ))) * (δ * dens g P c) =
      ∑ S ∈ P.powerset, c S.card * (X * (∏ b ∈ R ∪ S, (g / (b : ℝ))) * δ) := by
  simp only [dens, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.prod_union (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP)]
  ring

theorem block_err (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (E : ℝ) :
    ∑ S ∈ P.powerset, |c S.card| * (g ^ (R ∪ S).card * E) = g ^ R.card * (E * mass g P c) := by
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP),
    pow_add]
  ring

theorem block_step (A : Finset ℕ) (s M' : ℕ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ)
    (F : ℕ → ℝ) (δ E : ℝ) (L : ℕ)
    (h : ∀ S, S ⊆ P → |∑ k ∈ range L, ind A s M' (R ∪ S) k * F k
        - L * (∏ b ∈ R ∪ S, ((A.card : ℝ) / (b : ℝ))) * δ| ≤ (A.card : ℝ) ^ (R ∪ S).card * E) :
    |∑ k ∈ range L, ind A s M' R k * (F k * phi A s M' P c k)
        - L * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * (δ * dens A.card P c)| ≤
      (A.card : ℝ) ^ R.card * (E * mass A.card P c) := by
  rw [block_lhs, block_rhs _ _ _ hRP, ← block_err _ _ _ hRP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (abs_nonneg _)

theorem prod_main (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (L n : ℕ) (R : Finset ℕ) (hR : R ⊆ W) (hRP : ∀ j, j < n → Disjoint R (P j)) :
    |∑ k ∈ range L, ind A s M' R k * ∏ j ∈ range n, phi A s M' (P j) (c j) k
        - L * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := by
  induction n generalizing R with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one]
    exact cnt_bound_range A N s M' W hadm R hR L
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact block_step A s M' R (P n) (hRP n (Nat.lt_succ_self n)) (c n)
      (fun k => ∏ j ∈ range n, phi A s M' (P j) (c j) k)
      (∏ j ∈ range n, dens A.card (P j) (c j)) (∏ j ∈ range n, mass A.card (P j) (c j)) L
      (fun S hS => ih (R ∪ S) (Finset.union_subset hR (hS.trans (hPW n)))
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hRP j (by omega), Finset.disjoint_of_subset_left hS (hdisj n j (by omega))⟩))

theorem sum_prod_phi (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (L n : ℕ) :
    |∑ k ∈ range L, ∏ j ∈ range n, phi A s M' (P j) (c j) k
        - L * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      ∏ j ∈ range n, mass A.card (P j) (c j) := by
  have h := prod_main A N s M' W hadm P hPW hdisj c L n ∅ (Finset.empty_subset _)
    (fun j _ => Finset.disjoint_empty_left _)
  simpa [ind] using h

theorem phi_eq_sum (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    phi A s M' P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, b ∣ a + s + M' * k)).powerset, c S.card := by
  simp only [phi, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

theorem phi_eq_choose (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A s M' P k ≤ L) :
    phi A s M' P c k = ∑ i ∈ range (L + 1), c i * ((nu A s M' P k).choose i : ℝ) := by
  have hc : (P.filter (fun b => ∃ a ∈ A, b ∣ a + s + M' * k)).card = nu A s M' P k := rfl
  have hsub : Finset.range (nu A s M' P k + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [phi_eq_sum, Finset.sum_powerset_apply_card, hc, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (show nu A s M' P k < i by omega), zero_smul]

theorem phiU_eq (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (m k : ℕ) :
    phi A s M' P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A s M' P k).choose i : ℝ) := by
  have hL : nu A s M' P k ≤ nu A s M' P k + m := Nat.le_add_right _ _
  rw [phi_eq_choose A s M' P (cU m) k (nu A s M' P k + m) hL]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (nu A s M' P k + m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
    simp only [cU, if_pos hi']
  · intro i _ hi
    have hi' : ¬ i ≤ m := by rw [Finset.mem_range, not_lt] at hi; omega
    simp only [cU, if_neg hi', zero_mul]

theorem alt_choose_ge (m n : ℕ) (hm : Even m) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) := by
  rcases n with _ | n
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    rw [hs]; simp
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) = (n.choose m : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
      push_cast at h2
      simpa [hm.neg_one_pow] using h2
    rw [hs, if_neg (by omega : ¬ (n + 1 = 0))]
    exact Nat.cast_nonneg _

theorem ind_sift (A : Finset ℕ) (s M' : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j) (k : ℕ) :
    (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k then (1 : ℝ) else 0) =
      ∏ j ∈ range n, (if nu A s M' (P j) k = 0 then (1 : ℝ) else 0) := by
  have hiff : (∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k) ↔ (∀ j ∈ range n, nu A s M' (P j) k = 0) := by
    constructor
    · intro h j _
      unfold nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hex
      obtain ⟨a, ha, hdiv⟩ := hex
      exact h b (hPW j hb) a ha hdiv
    · intro h b hb a ha hdiv
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      have h0 := h j (Finset.mem_range.mpr hj)
      have hpos : 0 < nu A s M' (P j) k := by
        unfold nu
        apply Finset.card_pos.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbj, a, ha, hdiv⟩⟩
      omega
  rw [Finset.prod_boole]
  by_cases h : ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem sieve_upper (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : ℕ → Finset ℕ) (n : ℕ) (hPW : ∀ j, P j ⊆ W)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (L : ℕ) :
    ((siftR A s M' W L).card : ℝ) ≤
      (L : ℝ) * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
        + ∏ j ∈ range n, mass A.card (P j) (cU (m j)) := by
  have hpt : ∀ k ∈ range L,
      (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k then (1 : ℝ) else 0) ≤
        ∏ j ∈ range n, phi A s M' (P j) (cU (m j)) k := by
    intro k _
    rw [ind_sift A s M' W P n hPW hcov k]
    apply Finset.prod_le_prod
    · intro j _; split_ifs <;> norm_num
    · intro j _
      rw [phiU_eq]
      exact alt_choose_ge (m j) _ (hm j)
  have hsum : ((siftR A s M' W L).card : ℝ) ≤
      ∑ k ∈ range L, ∏ j ∈ range n, phi A s M' (P j) (cU (m j)) k := by
    unfold siftR
    rw [Finset.natCast_card_filter]
    exact Finset.sum_le_sum hpt
  have hphi := sum_prod_phi A N s M' W hadm P hPW hdisj (fun j => cU (m j)) L n
  linarith [(abs_le.mp hphi).2]

/- ## Remainder and main term bounds (adapted from H1) -/

theorem mass_nonneg (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ mass g P c := by
  unfold mass
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (abs_nonneg _) (pow_nonneg hg _))

theorem mass_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := by
  unfold mass
  rw [Finset.sum_powerset_apply_card (fun i => |c i| * g ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]

theorem choose_sum_le (p m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ range (m + 2), (p.choose i : ℝ) * t ^ i ≤ (1 + t * p) ^ (m + 1) := by
  rw [add_comm 1, add_pow (t * (p : ℝ)) 1 (m + 1)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m + 1 := by rw [Finset.mem_range] at hi; omega
  have h1 : (p.choose i : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow p i
  have h2 : (1 : ℝ) ≤ ((m + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have h3 : 0 ≤ t ^ i := pow_nonneg ht i
  have h4 : (p.choose i : ℝ) * t ^ i ≤ (p : ℝ) ^ i * t ^ i := mul_le_mul_of_nonneg_right h1 h3
  have h5 : t ^ i * (p : ℝ) ^ i * 1 ≤ t ^ i * (p : ℝ) ^ i * ((m + 1).choose i : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (pow_nonneg (Nat.cast_nonneg p) i))
  rw [one_pow, mul_one, mul_pow]
  nlinarith [h4, h5]

theorem mass_cU_le (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (m : ℕ) :
    mass g P (cU m) ≤ (1 + g * P.card) ^ (m + 1) := by
  have hterm : ∀ i, (P.card.choose i : ℝ) * (|cU m i| * g ^ i) =
      if i ≤ m then (P.card.choose i : ℝ) * g ^ i else 0 := by
    intro i
    unfold cU
    by_cases h1 : i ≤ m <;> simp [h1, abs_pow]
  rw [mass_eq]
  calc ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|cU m i| * g ^ i)
      = ∑ i ∈ range (P.card + 1), (if i ≤ m then (P.card.choose i : ℝ) * g ^ i else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i ∈ (range (P.card + 1)).filter (fun i => i ≤ m), (P.card.choose i : ℝ) * g ^ i :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ range (m + 2), (P.card.choose i : ℝ) * g ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _)
    _ ≤ (1 + g * (P.card : ℝ)) ^ (m + 1) := choose_sum_le P.card m g hg

theorem one_add_le (g Z : ℕ) (hZ : 2 ≤ Z) : 1 + g * Z ≤ Z ^ (g + 1) := by
  induction g with
  | zero => simp <;> omega
  | succ g ih =>
    have h1 : Z ≤ Z ^ (g + 1) := le_self_pow (by omega) (by omega)
    have h3 : 2 * Z ^ (g + 1) ≤ Z * Z ^ (g + 1) := Nat.mul_le_mul_right _ hZ
    have h4 : Z ^ (g + 1 + 1) = Z * Z ^ (g + 1) := by ring
    rw [h4]
    nlinarith [ih, h1, h3]

theorem wsum_le (c n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j)) ≤ 2 ^ (n + 1) * (c + 4) := by
  have key : ∀ n : ℕ, (∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j))) + 2 * c + 4 * n + 8
      = 2 ^ (n + 1) * (c + 4) := by
    intro n
    induction n with
    | zero => simp <;> ring
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have h : ∀ j ∈ range n, 2 ^ (j + 1 + 1) * (c + 2 * (n + 1 - (j + 1)))
          = 2 * (2 ^ (j + 1) * (c + 2 * (n - j))) := by
        intro j _
        have hj : n + 1 - (j + 1) = n - j := by omega
        rw [hj]; ring
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
      simp only [Nat.sub_zero, zero_add, pow_one]
      rw [pow_succ 2 (n + 1)]
      nlinarith [ih]
  linarith [key n]

theorem mm_even (a n j : ℕ) : Even (mm a n j) := by
  unfold mm; exact even_two_mul _

theorem rem_factor (g a n j : ℕ) (P : Finset ℕ) (hP : P.card ≤ hi j) :
    (1 + (g : ℝ) * P.card) ^ (mm a n j + 1) ≤
      (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
  have h2 : 2 ≤ hi j := by
    unfold hi
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hn : 1 + g * P.card ≤ (hi j) ^ (g + 1) :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left g hP) 1) (one_add_le g (hi j) h2)
  have hR : (1 + (g : ℝ) * P.card) ≤ ((hi j : ℕ) : ℝ) ^ (g + 1) := by exact_mod_cast hn
  have hmm : mm a n j + 1 = (2 * a + 1) + 2 * (n - j) := by unfold mm; omega
  have hhi : ((hi j : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (j + 1)) := by unfold hi; norm_num
  calc (1 + (g : ℝ) * P.card) ^ (mm a n j + 1)
      ≤ (((hi j : ℕ) : ℝ) ^ (g + 1)) ^ (mm a n j + 1) :=
        pow_le_pow_left₀ (by positivity) hR _
    _ = (2 : ℝ) ^ (2 ^ (j + 1) * ((g + 1) * (mm a n j + 1))) := by
        rw [hhi, ← pow_mul, ← pow_mul]
    _ ≤ (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [← hmm]; apply le_of_eq; ring

theorem rem_bound (g a n : ℕ) (P : ℕ → Finset ℕ) (hP : ∀ j, (P j).card ≤ hi j) :
    ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1) ≤
      ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by
  have hE : ∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))
      ≤ 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by
    rw [← Finset.mul_sum]
    calc (g + 1) * ∑ j ∈ range n, 2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j))
        ≤ (g + 1) * (2 ^ (n + 1) * (2 * a + 1 + 4)) :=
          Nat.mul_le_mul_left _ (wsum_le (2 * a + 1) n)
      _ = 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by ring
  calc ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1)
      ≤ ∏ j ∈ range n, (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) :=
        Finset.prod_le_prod (fun j _ => by positivity)
          (fun j _ => rem_factor g a n j (P j) (hP j))
    _ = (2 : ℝ) ^ (∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (2 : ℝ) ^ (2 ^ n * (2 * (g + 1) * (2 * a + 5))) :=
        pow_le_pow_right₀ (by norm_num) hE
    _ = ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by rw [← pow_mul]

theorem esym_zero (t : ℕ → ℝ) (P : Finset ℕ) : esym t P 0 = 1 := by
  unfold esym; simp

theorem esym_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ) :
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := by
  have hdisj : Disjoint (P.powersetCard (i + 1)) ((P.powersetCard i).image (insert b)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS'
    exact hb ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self b T))
  have hinj : Set.InjOn (insert b) ((P.powersetCard i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h')
    have hT'b : b ∉ T' := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT')).1 h')
    have h1 : (insert b T).erase b = (insert b T').erase b := by rw [h]
    rwa [Finset.erase_insert hTb, Finset.erase_insert hT'b] at h1
  unfold esym
  rw [Finset.powersetCard_succ_insert hb, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp hT).1 h')
  rw [Finset.prod_insert hTb]

theorem esym_nonneg (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    0 ≤ esym t P i := by
  unfold esym
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro b hb
  exact ht b ((Finset.mem_powersetCard.mp hS).1 hb)

theorem dens_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := by
  unfold dens esym
  have hmaps : ∀ S ∈ P.powerset, S.card ∈ range (P.card + 1) := fun S hS => by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

theorem dens_cU (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
  have hz : ∀ x, P.card < x → esym (fun b => g / (b : ℝ)) P x = 0 := by
    intro x hx
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hx, Finset.sum_empty]
  rw [dens_eq]
  calc ∑ i ∈ range (P.card + 1), cU m i * esym (fun b => g / (b : ℝ)) P i
      = ∑ i ∈ range (P.card + m + 2), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_subset
        · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        · intro x _ hx; simp only [Finset.mem_range, not_lt] at hx; rw [hz x (by omega), mul_zero]
    _ = ∑ i ∈ range (m + 1), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        symm
        apply Finset.sum_subset
        · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        · intro x _ hx; simp only [Finset.mem_range, not_lt] at hx
          simp [cU, show ¬ x ≤ m by omega]
    _ = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≤ m := by simp only [Finset.mem_range] at hx; omega
        simp [cU, hx']

theorem dens_cE (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := by
  rw [dens_eq, Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi; simp [cE, hi]
  · intro hn
    have hn' : P.card < m + 1 := by simp only [Finset.mem_range, not_lt] at hn; omega
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hn', Finset.sum_empty]
    simp

theorem altsum_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (m : ℕ) :
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t (insert b P) i =
      ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t P i
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
  have e1 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t (insert b P) (i + 1)
      = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t P (i + 1)
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [esym_insert t P b hb i]
    ring
  rw [show m + 2 = m + 1 + 1 from rfl]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t (insert b P) i) (m + 1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t P i) (m + 1)]
  rw [e1]
  simp only [esym_zero]
  ring

theorem bonf_aux1 (t : ℕ → ℝ) (i : ℕ) : esym t ∅ (i + 1) = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < i + 1 by simp)]
  simp

theorem bonf_aux2 (t : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := by
  rw [Finset.sum_range_succ']
  simp [bonf_aux1, esym_zero]

theorem bonf (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b ≤ 1) (m : ℕ) :
    (Even m → ∏ b ∈ P, (1 - t b) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i) ∧
      (Odd m → ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i ≤ ∏ b ∈ P, (1 - t b)) := by
  revert ht m
  refine Finset.induction_on P ?_ ?_
  · intro ht m
    rw [Finset.prod_empty, bonf_aux2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro b P hb ih ht m
    have htb : 0 ≤ t b ∧ t b ≤ 1 := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c ∧ t c ≤ 1 := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    rw [Finset.prod_insert hb]
    have hP1 : ∏ c ∈ P, (1 - t c) ≤ 1 :=
      Finset.prod_le_one (fun c hc => by linarith [(hPt c hc).2])
        (fun c hc => by linarith [(hPt c hc).1])
    have hP0 : 0 ≤ ∏ c ∈ P, (1 - t c) :=
      Finset.prod_nonneg (fun c hc => by linarith [(hPt c hc).2])
    cases m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero, pow_zero, one_mul]
      refine ⟨fun _ => ?_, fun h => absurd (Nat.odd_iff.mp h) (by norm_num)⟩
      nlinarith [mul_nonneg htb.1 hP0]
    | succ m' =>
      have hA : ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t (insert b P) i =
          ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t P i
            - t b * ∑ i ∈ range (m' + 1), (-1 : ℝ) ^ i * esym t P i :=
        altsum_insert t P b hb m'
      have ihA := ih hPt (m' + 1)
      have ihB := ih hPt m'
      rw [hA]
      rcases Nat.even_or_odd m' with he | ho
      · have hodd : Odd (m' + 1) := he.add_one
        refine ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hodd), fun _ => ?_⟩
        nlinarith [ihA.2 hodd, ihB.1 he, mul_nonneg htb.1 (sub_nonneg.2 (ihB.1 he))]
      · have hev : Even (m' + 1) := ho.add_one
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hev)⟩
        nlinarith [ihA.1 hev, ihB.2 ho, mul_nonneg htb.1 (sub_nonneg.2 (ihB.2 ho))]

theorem pow_succ_add_le (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (i : ℕ) :
    s ^ (i + 1) + (i + 1) * u * s ^ i ≤ (s + u) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hu)
    have h2 : 0 ≤ ((k : ℝ) + 1) * u * u * s ^ k := by positivity
    have e1 : (s + u) ^ (k + 1 + 1) = (s + u) ^ (k + 1) * (s + u) := pow_succ _ _
    have e2 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
    have e3 : s ^ (k + 1) = s ^ k * s := by ring
    rw [e3] at h1
    rw [e1, e2, e3]
    nlinarith [h1, h2]

theorem esym_le (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    esym t P i ≤ (∑ b ∈ P, t b) ^ i / (i.factorial : ℝ) := by
  revert ht i
  refine Finset.induction_on P ?_ ?_
  · intro ht i
    cases i with
    | zero => simp [esym_zero]
    | succ k => rw [bonf_aux1]; simp
  · intro b P hb ih ht i
    have htb : 0 ≤ t b := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    have hS : 0 ≤ ∑ c ∈ P, t c := Finset.sum_nonneg hPt
    rw [Finset.sum_insert hb]
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert t P b hb k]
      have ih1 := ih hPt (k + 1)
      have ih0 := ih hPt k
      have key := pow_succ_add_le (∑ c ∈ P, t c) (t b) hS htb k
      have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have eq1 : (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
          + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ))
          = ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
              / ((k + 1).factorial : ℝ) := by
        rw [hfac]; field_simp
      have hle : ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
            / ((k + 1).factorial : ℝ)
          ≤ (t b + ∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hF.le
        rw [add_comm (t b) (∑ c ∈ P, t c)]
        exact key
      calc esym t P (k + 1) + t b * esym t P k
          ≤ (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
              + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 htb)
        _ = _ := eq1
        _ ≤ _ := hle

theorem one_sub_ge_exp (G t : ℝ) (hG : 0 ≤ G) (ht : 0 ≤ t) (h : t * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * t)) ≤ 1 - t := by
  have h1 : 0 ≤ 1 - t := by nlinarith
  have h2 := Real.add_one_le_exp ((G + 1) * t)
  have key : 1 ≤ (1 - t) * Real.exp ((G + 1) * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg ht (sub_nonneg.mpr h)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem V_ge_exp (G : ℝ) (hG : 0 ≤ G) (t : ℕ → ℝ) (P : Finset ℕ)
    (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * ∑ b ∈ P, t b)) ≤ ∏ b ∈ P, (1 - t b) := by
  have hsum : -((G + 1) * ∑ b ∈ P, t b) = ∑ b ∈ P, -((G + 1) * t b) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun b _ => Real.exp_nonneg _)
    (fun b hb => one_sub_ge_exp G (t b) hG (ht b hb).1 (ht b hb).2)

theorem block_V (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) (P : Finset ℕ)
    (hP : P ⊆ W) (m : ℕ) (hm : Even m) :
    0 < ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ∧
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤ dens A.card P (cU m) := by
  have hbd : ∀ b ∈ P, (A.card : ℝ) < (b : ℝ) ∧ 0 < (b : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M' W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    exact ⟨h2, lt_of_le_of_lt (Nat.cast_nonneg _) h2⟩
  constructor
  · apply Finset.prod_pos
    intro b hb
    have h3 : (A.card : ℝ) / (b : ℝ) < 1 := (div_lt_one (hbd b hb).2).mpr (hbd b hb).1
    linarith
  · rw [dens_cU]
    exact (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P
      (fun b hb => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (hbd b hb).2).mpr (hbd b hb).1.le⟩) m).1 hm

theorem block_dens_upper (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : Finset ℕ) (hP : P ⊆ W) (m' : ℕ) (hm' : Odd m') :
    dens A.card P (cU (m' + 1)) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) + dens A.card P (cE m') := by
  have hbd : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧ (A.card : ℝ) / (b : ℝ) ≤ 1 := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M' W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h2
    exact ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, (div_le_one hb0).mpr h2.le⟩
  rw [dens_cU, dens_cE, Finset.sum_range_succ]
  have hev : Even (m' + 1) := hm'.add_one
  rw [hev.neg_one_pow, one_mul]
  have hbonf := (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P hbd m').2 hm'
  linarith

theorem block_eps_num (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ)
    (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens g P (cE m) ∧
      dens g P (cE m) ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hnn : ∀ b ∈ P, 0 ≤ g / (b : ℝ) := fun b _ => div_nonneg hg (Nat.cast_nonneg _)
  rw [dens_cE]
  refine ⟨esym_nonneg _ P hnn (m + 1), ?_⟩
  have e : ∑ b ∈ P, g / (b : ℝ) = g * ∑ b ∈ P, 1 / (b : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  have hs : ∑ b ∈ P, g / (b : ℝ) ≤ 18 * g := by
    rw [e]; have := mul_le_mul_of_nonneg_left hsum hg; linarith
  have hs0 : 0 ≤ ∑ b ∈ P, g / (b : ℝ) := Finset.sum_nonneg hnn
  calc esym (fun b => g / (b : ℝ)) P (m + 1)
      ≤ (∑ b ∈ P, g / (b : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := esym_le _ P hnn (m + 1)
    _ ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by gcongr

theorem block_V_exp (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : Finset ℕ) (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) :
    Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hcond : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧
      (A.card : ℝ) / (b : ℝ) * ((A.card : ℝ) + 1) ≤ (A.card : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M' W hadm b (hP hb)
    have h3 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have h2 : (A.card : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h3
    refine ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hV := V_ge_exp (A.card : ℝ) (Nat.cast_nonneg _) (fun b => (A.card : ℝ) / (b : ℝ)) P hcond
  have hsum' : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) ≤ 18 * (A.card : ℝ) := by
    have e : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) = (A.card : ℝ) * ∑ b ∈ P, 1 / (b : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  have hle : Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      Real.exp (-(((A.card : ℝ) + 1) * ∑ b ∈ P, (A.card : ℝ) / (b : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℝ) ≤ (A.card : ℝ) + 1)
    linarith
  exact le_trans hle hV

theorem block_eps (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) (P : Finset ℕ)
    (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens A.card P (cE m) ∧
      dens A.card P (cE m) / ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤
        (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) := by
  obtain ⟨h0, hle⟩ := block_eps_num (A.card : ℝ) (Nat.cast_nonneg _) P hsum m
  have hV := block_V A N M' W hadm P hP 0 ⟨0, rfl⟩
  have hVe := block_V_exp A N M' W hadm P hP hsum
  refine ⟨h0, ?_⟩
  have h1 : Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 ≤ Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hVe (Real.exp_pos (((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))).le
    linarith
  have hQ : 0 ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hV.1]
  calc dens (A.card : ℝ) P (cE m)
      ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := hle
    _ ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          (Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ))) := le_mul_of_one_le_right hQ h2
    _ = (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by ring

/- ## Sparsity of pairwise coprime moduli (adapted from H1) -/

theorem lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ Real.exp (6 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.log 4 + 4 ≤ 6 := by
    have : (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith [mul_le_mul_of_nonneg_right h4 hn]

theorem prod_dvd_lcmUpto (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (n : ℕ)
    (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ n) : (∏ b ∈ W, b) ∣ Nat.lcmUpto n := by
  have hrel : (W : Set ℕ).Pairwise (fun a b : ℕ => IsRelPrime a b) := fun a ha b hb hab =>
    Nat.coprime_iff_isRelPrime.mp (hco ha hb hab)
  have hdvd : ∀ b ∈ W, (fun b : ℕ => b) b ∣ Nat.lcmUpto n := by
    intro b hb
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr (hW b hb))
  exact Finset.prod_dvd_of_isRelPrime hrel hdvd

theorem dyadic_card (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : (W.card : ℝ) * i ≤ 18 * 2 ^ i := by
  have hW' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ (i + 1) := fun b hb =>
    ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hW b hb).1), (hW b hb).2⟩
  have hnat : (2 ^ i) ^ W.card ≤ Nat.lcmUpto (2 ^ (i + 1)) := by
    calc (2 ^ i) ^ W.card ≤ ∏ b ∈ W, b :=
          Finset.pow_card_le_prod W (fun b => b) (2 ^ i) (fun b hb => (hW b hb).1.le)
      _ ≤ Nat.lcmUpto (2 ^ (i + 1)) :=
          Nat.le_of_dvd (Nat.lcmUpto_pos _) (prod_dvd_lcmUpto W hco _ hW')
  have hreal : ((2 : ℝ) ^ i) ^ W.card ≤ Real.exp (6 * (2 : ℝ) ^ (i + 1)) := by
    have h2 : (((2 ^ i) ^ W.card : ℕ) : ℝ) ≤ (Nat.lcmUpto (2 ^ (i + 1)) : ℝ) := by
      exact_mod_cast hnat
    have h3 := lcmUpto_le (2 ^ (i + 1))
    push_cast at h2 h3
    exact le_trans h2 h3
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  have e : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
  rw [e] at hlog
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hc : 0 ≤ (W.card : ℝ) * i := by positivity
  have h3 : (W.card : ℝ) * i * (2 / 3) ≤ (W.card : ℝ) * i * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hc
  nlinarith

theorem dyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ) (hi : 1 ≤ i)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 / i := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hc := dyadic_card W hco i hW
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hle : ∀ b ∈ W, 1 / (b : ℝ) ≤ 1 / (2 : ℝ) ^ i := by
    intro b hb
    have h1 : (2 : ℝ) ^ i < b := by exact_mod_cast (hW b hb).1
    exact one_div_le_one_div_of_le hpos h1.le
  have hsum := Finset.sum_le_card_nsmul W (fun b => 1 / (b : ℝ)) (1 / (2 : ℝ) ^ i) hle
  rw [nsmul_eq_mul] at hsum
  have hfin : (W.card : ℝ) * (1 / (2 : ℝ) ^ i) ≤ 18 / i := by
    rw [mul_one_div, div_le_div_iff₀ hpos (by linarith)]
    linarith
  exact le_trans hsum hfin

theorem dyadic_cover (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) :
    ∃ i, i ∈ Ico (2 ^ j) (2 ^ (j + 1)) ∧ 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) := by
  have hp1 : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  have hx1 : 2 ^ 2 ^ j ≤ b - 1 := by omega
  have hx0 : b - 1 ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 (b - 1) ≤ b - 1 := Nat.pow_log_le_self 2 hx0
  have hB : b - 1 < 2 ^ (Nat.log 2 (b - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hi1 : 2 ^ j < Nat.log 2 (b - 1) + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp (lt_of_le_of_lt hx1 hB)
  have hi2 : Nat.log 2 (b - 1) < 2 ^ (j + 1) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp
      (lt_of_le_of_lt hA (lt_of_lt_of_le (by omega) h2))
  exact ⟨Nat.log 2 (b - 1), Finset.mem_Ico.mpr ⟨by omega, hi2⟩, by omega, by omega⟩

theorem dyadic_split (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) (f : ℝ)
    (hf : 0 ≤ f) :
    f ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by
  obtain ⟨i, hI, hlt, hle⟩ := dyadic_cover j b h1 h2
  calc f = (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by rw [if_pos ⟨hlt, hle⟩]
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) :=
      Finset.single_le_sum (f := fun i => if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0)
        (fun k _ => by split_ifs <;> linarith) hI

theorem superdyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (j : ℕ)
    (hW : ∀ b ∈ W, 2 ^ 2 ^ j < b ∧ b ≤ 2 ^ 2 ^ (j + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 := by
  have hstep : ∀ b ∈ W, (1 / (b : ℝ)) ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := by
    intro b hb
    exact dyadic_split j b (hW b hb).1 (hW b hb).2 _ (by positivity)
  have hsum : ∑ b ∈ W, (1 / (b : ℝ)) ≤ ∑ b ∈ W, ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_comm] at hsum
  have hblock : ∀ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      ∑ b ∈ W, (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) ≤ 18 / 2 ^ j := by
    intro i hI
    have hI' : 2 ^ j ≤ i := (Finset.mem_Ico.mp hI).1
    have hpos : 1 ≤ i := le_trans Nat.one_le_two_pow hI'
    have hd := dyadic_sum (W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)))
      (Set.Pairwise.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hco) i hpos
      (fun b hb => (Finset.mem_filter.mp hb).2)
    rw [← Finset.sum_filter]
    have hcast : (2 : ℝ) ^ j ≤ (i : ℝ) := by exact_mod_cast hI'
    calc ∑ b ∈ W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)), (1 / (b : ℝ))
        ≤ 18 / (i : ℝ) := hd
      _ ≤ 18 / 2 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast
  have hc : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
  calc ∑ b ∈ W, (1 / (b : ℝ))
      ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), ∑ b ∈ W,
          (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := hsum
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (18 / 2 ^ j : ℝ) := Finset.sum_le_sum hblock
    _ = 18 := by
      rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
      push_cast; field_simp

theorem blk_sum (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) (j : ℕ) :
    ∑ b ∈ blk W j, (1 / (b : ℝ)) ≤ 18 := by
  have hsub : blk W j ⊆ W := Finset.filter_subset _ _
  have hco : (blk W j : Set ℕ).Pairwise Nat.Coprime :=
    Set.Pairwise.mono (Finset.coe_subset.mpr hsub) hadm.2.1
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hlo0 : lo 0 = 0 := by unfold lo; rw [if_pos rfl]
    have hhi0 : hi 0 = 4 := by unfold hi; norm_num
    have hI : blk W 0 ⊆ Icc 1 4 := by
      intro b hb
      unfold blk at hb
      obtain ⟨hbW, hb1, hb2⟩ := Finset.mem_filter.mp hb
      rw [hlo0] at hb1; rw [hhi0] at hb2
      have hN := (hadm.2.2 b hbW).1
      exact Finset.mem_Icc.mpr ⟨by omega, hb2⟩
    have hcard : (blk W 0).card ≤ 4 := by
      have h := Finset.card_le_card hI
      rw [Nat.card_Icc] at h; omega
    have hle1 : ∀ b ∈ blk W 0, 1 / (b : ℝ) ≤ 1 := by
      intro b hb
      have hbW := hsub hb
      have hN := (hadm.2.2 b hbW).1
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      rw [div_le_iff₀ (by linarith)]; linarith
    have h := Finset.sum_le_card_nsmul (blk W 0) (fun b => 1 / (b : ℝ)) 1 hle1
    rw [nsmul_eq_mul, mul_one] at h
    have hc : ((blk W 0).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith
  · have hlo : lo j = 2 ^ 2 ^ j := by unfold lo; rw [if_neg (by omega)]
    refine superdyadic_sum (blk W j) hco j (fun b hb => ?_)
    unfold blk at hb
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [hlo] at hb1
    exact ⟨hb1, hb2⟩

theorem blk_sub (W : Finset ℕ) (j : ℕ) : blk W j ⊆ W := Finset.filter_subset _ _

theorem blk_disj (W : Finset ℕ) (i j : ℕ) (hij : i ≠ j) : Disjoint (blk W i) (blk W j) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (blk W p) (blk W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro b hbp hbq
    unfold blk at hbp hbq
    have h1 := (Finset.mem_filter.mp hbp).2.2
    have h2 := (Finset.mem_filter.mp hbq).2.1
    have hq : q ≠ 0 := by omega
    have hlo : lo q = 2 ^ 2 ^ q := by unfold lo; rw [if_neg hq]
    have hle : hi p ≤ lo q := by
      rw [hlo]; unfold hi
      have h3 : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.pow_le_pow_right (by norm_num) h3
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem blk_cover_aux1 (b : ℕ) (hb : 1 ≤ b) (m : ℕ) :
    b ≤ 2 ^ 2 ^ (m + 1) → ∃ j, j < m + 1 ∧ lo j < b ∧ b ≤ hi j := by
  induction m with
  | zero =>
    intro hm
    refine ⟨0, by norm_num, ?_, hm⟩
    show (if (0 : ℕ) = 0 then 0 else 2 ^ 2 ^ 0) < b
    rw [if_pos rfl]; omega
  | succ m ih =>
    intro hm
    by_cases h : b ≤ 2 ^ 2 ^ (m + 1)
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · refine ⟨m + 1, by omega, ?_, hm⟩
      unfold lo; rw [if_neg (by omega)]; omega

theorem blk_cover (W : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n) :
    ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j := by
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, h1, h2⟩ := blk_cover_aux1 b (hW b hb).1 m (hW b hb).2
  exact ⟨j, hj, by unfold blk; exact Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩

theorem blk_card (W : Finset ℕ) (j : ℕ) : (blk W j).card ≤ hi j := by
  have hsub : blk W j ⊆ Ioc (lo j) (hi j) := by
    intro b hb
    unfold blk at hb
    rw [Finset.mem_filter] at hb
    exact Finset.mem_Ioc.mpr hb.2
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at h1
  omega

theorem prod_blk (W : Finset ℕ) (n : ℕ) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (f : ℕ → ℝ) : ∏ j ∈ range n, ∏ b ∈ blk W j, f b = ∏ b ∈ W, f b := by
  have hU : (range n).biUnion (blk W) = W := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact blk_sub W j hj
    · intro hb
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hbj⟩
  have hdisj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk W) :=
    fun i _ j _ hij => blk_disj W i j hij
  conv_rhs => rw [← hU]
  rw [Finset.prod_biUnion hdisj]

theorem pow_fact_le (s : ℝ) (hs : 0 ≤ s) (q0 q : ℕ) (h0 : 2 * s ≤ q0) (hq : q0 ≤ q) :
    s ^ q / (q.factorial : ℝ) ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := Real.pow_div_factorial_le_exp s hs q0
    have e : Real.exp s * 2 ^ q0 / 2 ^ q0 = Real.exp s := by field_simp
    rw [e]; exact h
  | succ q hq ih =>
    have hfac : s ^ (q + 1) / ((q + 1).factorial : ℝ) = s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hqR : (q0 : ℝ) ≤ q := by exact_mod_cast hq
    have hratio : s / ((q : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnn : 0 ≤ s / ((q : ℝ) + 1) := by positivity
    have hE : 0 ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by positivity
    rw [hfac]
    calc s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1))
        ≤ (Real.exp s * 2 ^ q0 / 2 ^ q) * (1 / 2) := mul_le_mul ih hratio hnn hE
      _ = Real.exp s * 2 ^ q0 / 2 ^ (q + 1) := by rw [pow_succ]; field_simp

theorem geom_tail (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) ≤ 1 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∑ j ∈ range (n + 1), (1 / 4 : ℝ) ^ (n + 1 - j)
        = 1 / 4 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) + 1 / 4 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
      · simp
    rw [key]; linarith

theorem exists_params (g : ℕ) :
    ∃ q0 a : ℕ, 2 * (18 * (g : ℝ)) ≤ q0 ∧ q0 ≤ 2 * a + 1 ∧
      Real.exp (((g : ℝ) + 2) * (18 * (g : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a) := by
  obtain ⟨a0, ha0⟩ := pow_unbounded_of_one_lt
    (Real.exp (((g : ℝ) + 2) * (18 * (g : ℝ))) * 2 ^ (36 * g)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨36 * g, a0 + 36 * g, ?_, by omega, ?_⟩
  · push_cast; linarith
  · have h4 : (4 : ℝ) ^ a0 ≤ 4 ^ (a0 + 36 * g) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (2 * (a0 + 36 * g)) = 4 ^ (a0 + 36 * g) := by rw [pow_mul]; norm_num
    rw [e]; linarith

theorem ratio_term_upper (s G : ℝ) (hs : 0 ≤ s) (q0 a n j : ℕ) (h0 : 2 * s ≤ q0)
    (ha1 : q0 ≤ 2 * a + 1) (ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    s ^ (2 * (a + (n - j)) + 2) / ((2 * (a + (n - j)) + 2).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
  have hq : q0 ≤ 2 * (a + (n - j)) + 2 := by omega
  have h1 := pow_fact_le s hs q0 (2 * (a + (n - j)) + 2) h0 hq
  have hE : Real.exp s * Real.exp ((G + 1) * s) = Real.exp ((G + 2) * s) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ Real.exp ((G + 1) * s) := (Real.exp_pos _).le
  have h4 : (4 : ℝ) ^ (n - j) = 2 ^ (2 * (n - j)) := by rw [pow_mul]; norm_num
  have hpow : (2 : ℝ) ^ (2 * (a + (n - j)) + 2) = 2 ^ (2 * a) * 4 * 4 ^ (n - j) := by
    rw [h4]; ring
  calc s ^ (2 * (a + (n - j)) + 2) / ((2 * (a + (n - j)) + 2).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ (Real.exp s * 2 ^ q0 / 2 ^ (2 * (a + (n - j)) + 2)) * Real.exp ((G + 1) * s) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = Real.exp ((G + 2) * s) * 2 ^ q0 / 2 ^ (2 * (a + (n - j)) + 2) := by
        rw [← hE]; ring
    _ ≤ 2 ^ (2 * a) / 2 ^ (2 * (a + (n - j)) + 2) := by gcongr
    _ = 1 / 4 * (1 / 4 : ℝ) ^ (n - j) := by rw [hpow, one_div_pow]; field_simp
    _ ≤ 1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
        have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (n - j) := by positivity
        linarith

theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

theorem dens_prod_upper (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (n q0 a : ℕ) (hn : 1 ≤ n) (hWn : ∀ b ∈ W, b ≤ 2 ^ 2 ^ n)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    ∏ j ∈ range n, dens A.card (blk W j) (cU (mm (a + 1) n j)) ≤
      2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWn b hb⟩
  have hcov := blk_cover W n hn hn'
  have hWeq : ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) =
      ∏ j ∈ range n, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) :=
    (prod_blk W n hcov _).symm
  let Vj : ℕ → ℝ := fun j => ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ))
  let ej : ℕ → ℝ := fun j => dens A.card (blk W j) (cE (2 * (a + (n - j)) + 1))
  have hVpos : ∀ j, 0 < Vj j := fun j =>
    (block_V A N M' W hadm (blk W j) (blk_sub W j) 0 ⟨0, rfl⟩).1
  have hfactor : ∀ j, dens A.card (blk W j) (cU (mm (a + 1) n j)) ≤
      Vj j * Real.exp (ej j / Vj j) := by
    intro j
    have hm_eq : mm (a + 1) n j = (2 * (a + (n - j)) + 1) + 1 := by unfold mm; omega
    have hodd : Odd (2 * (a + (n - j)) + 1) := ⟨a + (n - j), by ring⟩
    have hdu := block_dens_upper A N M' W hadm (blk W j) (blk_sub W j) _ hodd
    rw [← hm_eq] at hdu
    have hexp : 1 + ej j / Vj j ≤ Real.exp (ej j / Vj j) := by
      linarith [Real.add_one_le_exp (ej j / Vj j)]
    have hmul : Vj j * (1 + ej j / Vj j) = Vj j + ej j := by
      have hne : Vj j ≠ 0 := (hVpos j).ne'
      field_simp
    calc dens A.card (blk W j) (cU (mm (a + 1) n j))
        ≤ Vj j + ej j := hdu
      _ = Vj j * (1 + ej j / Vj j) := hmul.symm
      _ ≤ Vj j * Real.exp (ej j / Vj j) := mul_le_mul_of_nonneg_left hexp (hVpos j).le
  have hdens_nn : ∀ j, 0 ≤ dens A.card (blk W j) (cU (mm (a + 1) n j)) := fun j =>
    le_trans (hVpos j).le
      (block_V A N M' W hadm (blk W j) (blk_sub W j) (mm (a + 1) n j) (mm_even (a + 1) n j)).2
  have hsum_eps : ∑ j ∈ range n, ej j / Vj j ≤ 1 / 2 := by
    calc ∑ j ∈ range n, ej j / Vj j
        ≤ ∑ j ∈ range n, (18 * (A.card : ℝ)) ^ (2 * (a + (n - j)) + 2) /
            ((2 * (a + (n - j)) + 2).factorial : ℝ) *
              Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) := by
          apply Finset.sum_le_sum
          intro j _
          exact (block_eps A N M' W hadm (blk W j) (blk_sub W j) (blk_sum A N M' W hadm j)
            (2 * (a + (n - j)) + 1)).2
      _ ≤ ∑ j ∈ range n, 1 / 2 * (1 / 4 : ℝ) ^ (n - j) :=
          Finset.sum_le_sum fun j _ =>
            ratio_term_upper (18 * (A.card : ℝ)) (A.card : ℝ) (by positivity) q0 a n j h0 ha1 ha2
      _ = 1 / 2 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) := by rw [Finset.mul_sum]
      _ ≤ 1 / 2 * (1 / 3) := mul_le_mul_of_nonneg_left (geom_tail n) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hVprod_nn : 0 ≤ ∏ j ∈ range n, Vj j := Finset.prod_nonneg (fun j _ => (hVpos j).le)
  calc ∏ j ∈ range n, dens A.card (blk W j) (cU (mm (a + 1) n j))
      ≤ ∏ j ∈ range n, (Vj j * Real.exp (ej j / Vj j)) :=
        Finset.prod_le_prod (fun j _ => hdens_nn j) (fun j _ => hfactor j)
    _ = (∏ j ∈ range n, Vj j) * Real.exp (∑ j ∈ range n, ej j / Vj j) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ (∏ j ∈ range n, Vj j) * Real.exp (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_eps) hVprod_nn
    _ ≤ (∏ j ∈ range n, Vj j) * 2 := mul_le_mul_of_nonneg_left exp_half_le_two hVprod_nn
    _ = 2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by rw [← hWeq]; ring

theorem prod_Ioc_choose (g y : ℕ) (hgy : g ≤ y) :
    (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) = 1 := by
  induction y, hgy using Nat.le_induction with
  | base => simp
  | succ y hgy ih =>
    have hyne : (y : ℝ) + 1 ≠ 0 := by positivity
    have hc : (y.choose g : ℝ) * ((y : ℝ) + 1) = ((y + 1).choose g : ℝ) * ((y : ℝ) + 1 - g) := by
      have h := Nat.choose_mul_succ_eq y g
      have h' : ((y.choose g * (y + 1) : ℕ) : ℝ) = (((y + 1).choose g * (y + 1 - g) : ℕ) : ℝ) := by
        rw [h]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : g ≤ y + 1)] at h'
      push_cast at h'
      linear_combination h'
    rw [Finset.prod_Ioc_succ_top hgy]
    have key : (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ) = (y.choose g : ℝ) := by
      push_cast
      rw [one_sub_div hyne, div_mul_eq_mul_div, div_eq_iff hyne]
      linear_combination (-1 : ℝ) * hc
    calc (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ))
          * ((y + 1).choose g : ℝ)
        = (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) *
            ((1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ)) := by ring
      _ = 1 := by rw [key]; exact ih

theorem V_ge (g y : ℕ) (hy : 1 ≤ y) (W : Finset ℕ) (hW : ∀ b ∈ W, g < b ∧ b ≤ y) :
    1 ≤ (y : ℝ) ^ g * ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
  by_cases hgy : g ≤ y
  · have hsub : W ⊆ Ioc g y := fun b hb => Finset.mem_Ioc.mpr (hW b hb)
    have hfac : ∀ b : ℕ, g < b → 0 ≤ 1 - (g : ℝ) / (b : ℝ) := by
      intro b hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hgb : (g : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
      have : (g : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbpos).mpr hgb
      linarith
    have hprod : ∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ)) ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
      apply Finset.prod_le_prod_of_subset_of_le_one hsub
      · intro b hb; exact hfac b (Finset.mem_Ioc.mp hb).1
      · intro b _ _
        have : (0 : ℝ) ≤ (g : ℝ) / (b : ℝ) := by positivity
        linarith
    have hPW0 : 0 ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) :=
      Finset.prod_nonneg fun b hb => hfac b (hW b hb).1
    have hC := prod_Ioc_choose g y hgy
    have hCle : ((y.choose g : ℕ) : ℝ) ≤ (y : ℝ) ^ g := by exact_mod_cast Nat.choose_le_pow y g
    have hC0 : (0 : ℝ) ≤ (y.choose g : ℝ) := Nat.cast_nonneg _
    have h1 : (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) :=
      mul_le_mul_of_nonneg_right hprod hC0
    have h2 : (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y : ℝ) ^ g :=
      mul_le_mul_of_nonneg_left hCle hPW0
    rw [hC] at h1
    linarith
  · have hempty : ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) = 1 := by
      apply Finset.prod_eq_one
      intro b hb; exfalso; have := hW b hb; omega
    rw [hempty, mul_one]
    exact one_le_pow₀ (by exact_mod_cast hy)

/-- Packaged upper-bound sieve on `range L` with double-exponential cutoff `2 ^ 2 ^ k`. -/
theorem upper_sieve_core (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (k q0 a L : ℕ) (hk : 1 ≤ k) (hWk : ∀ b ∈ W, b ≤ 2 ^ 2 ^ k)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a))
    (hL : (2 ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7) + A.card) ≤ L) :
    ((siftR A s M' W L).card : ℝ) ≤
      3 * (L : ℝ) * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hk' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ k := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWk b hb⟩
  have hcov := blk_cover W k hk hk'
  have hup := sieve_upper A N s M' W hadm (blk W) k (blk_sub W) (blk_disj W) hcov
    (fun j => mm (a + 1) k j) (fun j => mm_even (a + 1) k j) L
  have hdens := dens_prod_upper A N M' W hadm k q0 a hk hWk h0 ha1 ha2
  have hmass : ∏ j ∈ range k, mass A.card (blk W j) (cU (mm (a + 1) k j)) ≤
      ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) := by
    have h1 : ∏ j ∈ range k, mass A.card (blk W j) (cU (mm (a + 1) k j)) ≤
        ∏ j ∈ range k, (1 + (A.card : ℝ) * ((blk W j).card : ℝ)) ^ (mm (a + 1) k j + 1) :=
      Finset.prod_le_prod (fun j _ => mass_nonneg _ (Nat.cast_nonneg _) _ _)
        (fun j _ => mass_cU_le _ (Nat.cast_nonneg _) _ _)
    have h2 := rem_bound A.card (a + 1) k (blk W) (blk_card W)
    have heq : 2 * (A.card + 1) * (2 * (a + 1) + 5) = 2 * (A.card + 1) * (2 * a + 7) := by ring
    rw [heq] at h2
    exact le_trans h1 h2
  have hV := V_ge A.card (2 ^ 2 ^ k) Nat.one_le_two_pow W
    (fun b hb => ⟨adm_card_lt A N M' W hadm b hb, hWk b hb⟩)
  have hLR : ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7) + A.card) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have hrem_le : ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) ≤
      (L : ℝ) * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have hV0 : 0 ≤ ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
      apply Finset.prod_nonneg
      intro b hb
      have h1 : A.card < b := adm_card_lt A N M' W hadm b hb
      have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
      have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h2
      linarith [(div_le_one hb0).mpr h2.le]
    have hpow0 : (0 : ℝ) ≤ ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) := by positivity
    calc ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7))
        ≤ ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) *
            (((2 ^ 2 ^ k : ℕ) : ℝ) ^ A.card * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ))) :=
          le_mul_of_one_le_right hpow0 hV
      _ = ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7) + A.card) *
            ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
          push_cast; rw [pow_add]; ring
      _ ≤ (L : ℝ) * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hLR hV0
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hmain := mul_le_mul_of_nonneg_left hdens hLnn
  linarith
end OMA.BrunH2

namespace ShiftedPrimes
open Finset OMA.BrunH2

lemma two_sieve (s M X m : ℕ) (W : Finset ℕ)
    (adm : Adm {1,2} 2 M W) (hm : 1 ≤ m)
    (hw : ∀ p ∈ W, p ≤ 2 ^ 2 ^ m)
    (hx : (2 ^ 2 ^ m) ^ 3116 ≤ X) :
    ((siftR {1,2} s M W X).card : ℝ) ≤
      3 * X * ∏ p ∈ W, (1 - 2 / (p : ℝ)) := by
  have c : ({1,2} : Finset ℕ).card = 2 := by decide
  have e : Real.exp 144 * 2^72 ≤ (2:ℝ)^(2*256) := by
    have e1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have e2 := pow_le_pow_left₀ (Real.exp_pos 1).le e1 144
    rw [← Real.exp_nat_mul] at e2
    rw [Nat.cast_ofNat, mul_one, show (4:ℝ) = 2^2 by norm_num, ← pow_mul] at e2
    refine (mul_le_mul_of_nonneg_right e2 (by norm_num : (0:ℝ) ≤ 2^72)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have h := upper_sieve_core {1,2} 2 s M W adm m 72 256 X hm hw
    (by norm_num [c]) (by decide) (by rw [c]; push_cast; convert e using 2; norm_num) (by rw [c]; exact hx)
  simpa only [c, Nat.cast_ofNat] using h

noncomputable def factor (p : ℕ) : ℝ := (1 - (p:ℝ)⁻¹)⁻¹
noncomputable def F (n : ℕ) := ∏ p ∈ n.primeFactors, factor p

lemma euler (z : ℕ) : Real.log (z+1) ≤ ∏ p ∈ (z+1).primesBelow, factor p := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n:ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have sm := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) (by
      intro p hp
      change ‖(p:ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (z+1)).2
  let g : ↥(Icc 1 z) → (z+1).smoothNumbers := fun n =>
    ⟨n, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun y : (z+1).smoothNumbers => y.val) h)
  have bd := sum_le_hasSum ((Icc 1 z).attach.image g)
    (fun n _ => show 0 ≤ (n.val:ℝ)⁻¹ by positivity) sm
  rw [sum_image inj.injOn] at bd
  have h := log_add_one_le_harmonic z
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,Nat.cast_add,
    Nat.cast_one] at h
  refine h.trans ?_
  rw [← sum_attach]
  exact bd

lemma factor_bounds {p : ℕ} (h : Nat.Prime p) :
    1 ≤ factor p ∧ factor p ≤ 2 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have i : (p:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; gcongr
  unfold factor
  rw [← one_div,le_div_iff₀ (by linarith),div_le_iff₀ (by linarith)]
  constructor <;> linarith [show (0:ℝ) ≤ (p:ℝ)⁻¹ by positivity]

lemma F_one (n : ℕ) : 1 ≤ F n :=
  one_le_prod (fun _ hp => (factor_bounds (Nat.prime_of_mem_primeFactors hp)).1)

lemma F_mono {s t : Finset ℕ} (st : s ⊆ t) (ht : ∀ p ∈ t, Nat.Prime p) :
    ∏ p ∈ s, factor p ≤ ∏ p ∈ t, factor p :=
  prod_le_prod_of_subset_of_one_le st
    (fun p hp => zero_le_one.trans (factor_bounds (ht p (st hp))).1)
    (fun p hp _ => (factor_bounds (ht p hp)).1)

def good (D z : ℕ) := (z+1).primesBelow.filter fun p => ¬ p ∣ D

lemma density {D z : ℕ} (hd : D ≠ 0) :
    (∏ p ∈ good D z, (1 - 2 / (p:ℝ))) * Real.log (z+1)^2 ≤ F D ^ 2 := by
  let W := good D z
  let U := (z+1).primesBelow
  have sub : W ⊆ U := filter_subset ..
  have pr : ∀ p ∈ W, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesBelow (sub hp)
  have nn : ∀ p ∈ W, 0 ≤ 1 - 2 / (p:ℝ) := by
    intro p hp
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (pr p hp).two_le) (by positivity))
  have sub' : U \ W ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hu,hw⟩ := mem_sdiff.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow hu,
      Classical.byContradiction fun h => hw (mem_filter.mpr ⟨hu,h⟩),hd⟩
  have b := F_mono sub' (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have l := euler z
  rw [← prod_sdiff sub] at l
  have h : (∏ p ∈ W, (1 - 2 / (p:ℝ))) * (∏ p ∈ W, factor p)^2 ≤ 1 := by
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_le_one
    · exact fun p hp => mul_nonneg (nn p hp) (sq_nonneg _)
    intro p hp
    unfold factor
    rw [inv_pow,mul_inv_le_iff₀ (by
      have : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (pr p hp).one_lt)
      positivity)]
    rw [div_eq_mul_inv]
    nlinarith [sq_nonneg (p:ℝ)⁻¹]
  have lg : 0 ≤ Real.log (z+1) := Real.log_nonneg (by simp)
  have pos := zero_le_one.trans (one_le_prod fun p hp => (factor_bounds (pr p hp)).1)
  have l' := l.trans (mul_le_mul_of_nonneg_right b pos)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lg l' 2) (prod_nonneg nn)).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_of_le_one_right (sq_nonneg _) h

lemma F_prime {q : ℕ} (h : Nat.Prime q) : F q ≤ 2 := by
  simpa [F,h.primeFactors] using (factor_bounds h).2

lemma scale {L : ℕ} (h : 8192 ≤ L) :
    ∃ m : ℕ, 1 ≤ m ∧ (2 ^ 2 ^ m : ℕ) ^ 3116 ≤ 2 ^ (4*L) ∧
      (2 ^ 2 ^ m : ℕ) ≤ 2^L ∧ (L:ℝ) ≤ 16384 * Real.log (↑(2 ^ 2 ^ m : ℕ) + 1) := by
  let m := Nat.log 2 L - 12
  have lg : 13 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) h
  have lo := Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  rw [show (Nat.log 2 L).succ = m + 13 by unfold m; omega,pow_add] at hi
  rw [show Nat.log 2 L = m + 12 by unfold m; omega,pow_add] at lo
  refine ⟨m,by unfold m; omega,?_,Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (show 3116 ≤ 2^12 by decide)).trans (lo.trans (by omega)))
  push_cast
  have hi' : (L:ℝ) < 2^m * 2^13 := by exact_mod_cast hi
  have l := Real.log_le_log (by positivity : (0:ℝ)<2^(2^m : ℕ))
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  rw [Real.log_pow] at l
  push_cast at l
  linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (show (0:ℝ) ≤ 2^m by positivity)]

end ShiftedPrimes

namespace A338929Pairs
open Finset Filter OMA.BrunH2 ShiftedPrimes OMA.R_oeis_a338929_R1

def B (N : ℕ) := (range (N+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime ((p+1)/2))

lemma size (N z : ℕ) :
    (B N).card ≤ 2*z+3 + (siftR {1,2} 0 2 (good 2 z) N).card := by
  let T := (B N).filter (fun p => 2*z+3 ≤ p)
  let f := fun p : ℕ => p / 2
  have eq (p) (hp : p ∈ T) : p = 2*f p+1 := by
    obtain ⟨hb,hl⟩ := mem_filter.mp hp
    obtain ⟨i,hi⟩ := (mem_filter.mp hb).2.1.odd_of_ne_two (by omega)
    unfold f
    omega
  have inj : Set.InjOn f ↑T := by
    intro p hp q hq h
    exact (eq p hp).trans (by rw [h,← eq q hq])
  have sub : T.image f ⊆ siftR {1,2} 0 2 (good 2 z) N := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    have ep := eq p hp
    obtain ⟨hb,hl⟩ := mem_filter.mp hp
    obtain ⟨hr,pp,pq⟩ := mem_filter.mp hb
    have := mem_range.mp hr
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro b hb a ha d
    obtain ⟨hs,nd⟩ := mem_filter.mp hb
    obtain ⟨bl,bp⟩ := Nat.mem_primesBelow.mp hs
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · rw [show 1+0+2*f p=p by omega] at d
      exact (pp.eq_one_or_self_of_dvd _ d).elim bp.ne_one (by omega)
    · rw [show 2+0+2*f p=2*((p+1)/2) by omega] at d
      exact (pq.eq_one_or_self_of_dvd _ ((bp.dvd_mul.mp d).resolve_left nd)).elim
        bp.ne_one (by omega)
  have ss : B N ⊆ range (2*z+3) ∪ T := by
    intro p hp
    exact mem_union.mpr ((lt_or_ge p _).imp mem_range.mpr (fun h => mem_filter.mpr ⟨hp,h⟩))
  have c := card_le_card sub
  rw [card_image_of_injOn inj] at c
  exact (card_le_card ss).trans ((card_union_le _ _).trans (by rw [card_range]; omega))

lemma at_scale {N L : ℕ} (hl : 8192 ≤ L) (lo : 16^L ≤ N) (grow : 128*L^2 ≤ 2^L) :
    (L:ℝ)^2 * (B N).card ≤ 4000000000 * N := by
  obtain ⟨m,hm,hx,hz,hlog⟩ := scale hl
  let z := 2 ^ 2 ^ m
  let W := good 2 z
  have pr {p} (hp : p ∈ W) : Nat.Prime p :=
    Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
  have adm : Adm {1,2} 2 2 W := by
    refine ⟨by decide,?_,?_⟩
    · exact fun _ hp _ hq h => (Nat.coprime_primes (pr hp) (pr hq)).mpr h
    intro p hp
    have nd := (mem_filter.mp hp).2
    exact ⟨lt_of_le_of_ne (pr hp).two_le (fun e => nd (by rw [e])),
      ((pr hp).coprime_iff_not_dvd.mpr nd).symm⟩
  have hn : 2^(4*L) ≤ N := by rw [pow_mul]; exact lo
  have up := two_sieve 0 2 N m W adm hm
    (fun p hp => Nat.le_of_lt_succ (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).1) (hx.trans hn)
  let P := ∏ p ∈ W, (1 - 2 / (p:ℝ))
  have pn : 0 ≤ P := prod_nonneg fun p hp => sub_nonneg.mpr (div_le_one_of_le₀
    (by exact_mod_cast (pr hp).two_le) (by positivity))
  have pd : P * (L:ℝ)^2 ≤ 16384^2 * (2:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 2) pn).trans ?_
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((density (by decide : 2 ≠ 0)).trans
      (pow_le_pow_left₀ (zero_le_one.trans (F_one _)) (F_prime Nat.prime_two) 2)) (by positivity)
  have tiny : L^2*(2*z+3) ≤ N := calc
    _ ≤ (128*L^2)*2^L := by
      change z ≤ _ at hz
      have := Nat.one_le_pow L 2 (by decide)
      nlinarith [Nat.mul_le_mul_left (L^2) (show 2*z+3 ≤ 128*2^L by omega)]
    _ ≤ 2^L*2^L := Nat.mul_le_mul_right _ grow
    _ ≤ _ := by rw [← pow_add]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hn
  have tiny' : (L:ℝ)^2 * ↑(2*z+3 : ℕ) ≤ N := by exact_mod_cast tiny
  have h := Nat.cast_le (α:=ℝ) |>.mpr (size N z)
  rw [Nat.cast_add] at h
  have b : ((B N).card : ℝ) ≤ ↑(2*z+3 : ℕ) + 3*N*P := h.trans (add_le_add le_rfl up)
  nlinarith only [tiny', mul_le_mul_of_nonneg_left b (sq_nonneg (L:ℝ)),
    mul_le_mul_of_nonneg_left pd (Nat.cast_nonneg N), Nat.cast_nonneg (α:=ℝ) N]

lemma lower {N L : ℕ} (hl : 8192 ≤ L) (lo : 16^L ≤ N) (hi : N < 16^(L+1))
    (grow : 128*L^2 ≤ 2^L) :
    (N:ℝ) ≤ 128*L*Nat.primeCounting N := by
  have large : 128*L^2 ≤ N := grow.trans ((Nat.pow_le_pow_left (by decide) L).trans lo)
  have ln : (128:ℝ)*L ≤ N := by
    exact_mod_cast (show 128*L ≤ N by nlinarith)
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have n1 : (1:ℝ) < N := by linarith
  have hi' : (N:ℝ)+1 ≤ 16^(L+1) := by exact_mod_cast hi
  have hlog := Real.log_le_log (by positivity) hi'
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have b : Real.log ((N:ℝ)+1) ≤ 32*L := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have l := Real.log_le_log (by linarith : (0:ℝ)<N) (le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 1))
  have p := (div_le_iff₀ (Real.log_pos n1)).mp (Chebyshev.pi_ge N)
  linarith [mul_le_mul_of_nonneg_left (l.trans b) (Nat.cast_nonneg (Nat.primeCounting N)),
    mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg N)]

theorem solve : H1 := by
  have t : Tendsto (Nat.log 16) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (16^k)] with N h
    exact Nat.le_log_of_pow_le (by decide) h
  have g : ∀ᶠ L : ℕ in atTop, 128*L^2 ≤ 2^L := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 2
      (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/128))] with L hl
    have := (div_lt_iff₀ (show (0:ℝ)<2^L by positivity)).mp hl
    exact_mod_cast (show (128:ℝ)*L^2 ≤ 2^L by linarith)
  have up : Tendsto (fun N => (4000000000*128:ℝ) / Nat.log 16 N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp t)
  unfold H1
  simp only [← Nat.count_eq_card_filter_range (p:=Nat.Prime)]
  change Tendsto (fun N => ((B N).card : ℝ) / Nat.primeCounting N) atTop (nhds 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [t.eventually g,t.eventually (eventually_ge_atTop 8192),
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N grow hl hp hn
  let L := Nat.log 16 N
  have lp : 0 < L := lt_of_lt_of_le (by decide) hl
  have lo := Nat.pow_log_le_self 16 hn.ne'
  have a := at_scale hl lo grow
  have b := lower hl lo (Nat.lt_pow_succ_log_self (by decide) N) grow
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  change (L:ℝ)^2 * (B N).card ≤ 4000000000 * N at a
  change (N:ℝ) ≤ 128*L*Nat.primeCounting N at b
  change (L:ℝ) * ((B N).card * (L:ℝ)) ≤ _
  nlinarith only [a,b]
end A338929Pairs

open scoped Classical in
theorem A338929Pairs.density_one :
    Filter.Tendsto (fun N : ℕ =>
      (((Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ OMA.S_oeis_a338929.IsTerm p)).card : ℝ) /
      (((Finset.range (N+1)).filter Nat.Prime).card : ℝ)) Filter.atTop (nhds 1) :=
  OMA.R_oeis_a338929_R1.density_of_pairs A338929Pairs.solve

theorem OMA.solution : OMA.R_oeis_a338929_R1.H1 := A338929Pairs.solve
