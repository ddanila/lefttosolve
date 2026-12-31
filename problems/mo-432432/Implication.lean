import OMAReductions.R_mo_432432_R2_H1_R1

/-!
MathOverflow 432432. Comparison with *Explicit gaps between cube-full and
powerful integers*, Corollary 2, and an independent two-sided finite test.
The classification, or alternatively the height bound and finite test,
is an explicit hypothesis. The site statement is used only for its type.

We use the base cases in R2 and lemmas of @NotAnonymous33 in R2.H1.R1.
The generated certificate uses only the height bound as a hypothesis.
-/

namespace CubicNeighbour

def Full (e n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^e ∣ n

def Adjacent (a b : ℕ) := a + 1 = b ∨ b + 1 = a

def Classification := ∀ a b : ℕ, 0 < a → 0 < b → Full 3 a → Full 2 b →
    Adjacent a b → (a = 8 ∧ b = 9) ∨ (a = 12167 ∧ b = 12168)

def Height := ∀ a b : ℕ, 0 < a → 0 < b → Full 3 a → Full 2 b →
    Adjacent a b → max a b < 2^84

def Good (z : ℤ) := z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23

def FiniteCheck := ∀ z : ℤ, z.natAbs < 2^28 → Full 2 (z^3+1).natAbs → Good z

theorem cast_criterion (n : ℤ) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → (p : ℤ)^2 ∣ n) ↔ Full 2 n.natAbs := by
  simp only [Full, ← Int.natCast_pow, Int.ofNat_dvd_left]

theorem cube (n : ℕ) : Full 3 (n^3) := by
  intro p hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _

theorem consecutive (z : ℤ) : Adjacent (z.natAbs^3) (z^3+1).natAbs := by
  have he : z.natAbs^3 = (z^3).natAbs := (Int.natAbs_pow z 3).symm
  unfold Adjacent
  rw [he]
  omega

theorem nonzero (z : ℤ) (hz : z ≠ 0) : 0 < z.natAbs^3 := by
  have : 0 < z.natAbs := by omega
  positivity

theorem nonzero_next {z : ℤ} (hz : z ≠ -1) : 0 < (z^3+1).natAbs := by
  rcases le_or_gt 0 z with p|p
  · have : 0 ≤ z^3 := by positivity
    omega
  · have he : z ≤ -2 := by omega
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) (show (2:ℤ) ≤ -z by omega) 3
    ring_nf at hl
    omega

theorem reduce (h : ∀ z : ℤ, z ≠ -1 → z ≠ 0 → Full 2 (z^3+1).natAbs → Good z) :
    type_of% @OMA.S_mo_432432.main := by
  apply OMA.R_mo_432432_R2.main
  · intro z hz p
    exact h z (by omega) (by omega) ((cast_criterion _).mp p)
  · intro z hz p
    exact h z (by omega) (by omega) ((cast_criterion _).mp p)

theorem from_classification (h : Classification) : type_of% @OMA.S_mo_432432.main := by
  apply reduce
  intro z hm hz hp
  rcases h _ _ (nonzero z hz) (nonzero_next hm) (cube z.natAbs) hp (consecutive z)
      with ⟨a,b⟩ | ⟨a,b⟩
  · have : z.natAbs = 2 := (Nat.pow_left_injective (by decide : 3 ≠ 0)) a
    have : z = -2 ∨ z = 2 := by omega
    rcases this with rfl | rfl <;> norm_num [Good] at *
  · have : z.natAbs = 23 := (Nat.pow_left_injective (by decide : 3 ≠ 0)) a
    have : z = -23 ∨ z = 23 := by omega
    rcases this with rfl | rfl <;> norm_num [Good] at *

theorem below (h : Height) (z : ℤ) (hm : z ≠ -1) (hz : z ≠ 0)
    (hp : Full 2 (z^3+1).natAbs) : z.natAbs < 2^28 := by
  have ha := h _ _ (nonzero z hz) (nonzero_next hm) (cube z.natAbs) hp (consecutive z)
  by_contra! hge
  exact (not_le_of_gt ha) ((Nat.pow_le_pow_left hge 3).trans (le_max_left _ _))

theorem from_bound (h : Height) (hf : FiniteCheck) : type_of% @OMA.S_mo_432432.main := by
  apply reduce
  intro z hm hz hp
  exact hf z (below h z hm hz hp) hp

#print axioms cast_criterion
#print axioms cube
#print axioms consecutive
#print axioms from_classification
#print axioms below
#print axioms from_bound

open OMA.R_mo_432432_R2_H1_R1

def moveThree (t : ℕ) := if t % 3 = 0 then t*3 else t

/-- All primes other than three stay on their original side of the
factorization. Multiplying by three handles *all* positive orders there. -/
theorem linear {z : ℤ} (h : Full 2 (z^3+1).natAbs) : Full 2 (moveThree (z+1).natAbs) := by
  let t := (z+1).natAbs
  let m := (z^2-z+1).natAbs
  have prod : (z^3+1).natAbs = t*m := by
    rw [show z^3+1 = (z+1)*(z^2-z+1) by ring,Int.natAbs_mul]
  rw [prod] at h
  intro p hp hd
  change p ∣ moveThree t at hd
  change p^2 ∣ moveThree t
  by_cases he : p = 3
  · subst p
    unfold moveThree at hd ⊢
    split_ifs at hd ⊢ with ht
    · exact mul_dvd_mul (Nat.dvd_of_mod_eq_zero ht) (dvd_refl 3)
    · exact (ht (Nat.mod_eq_zero_of_dvd hd)).elim
  have ht : p ∣ t := by
    unfold moveThree at hd
    split_ifs at hd
    · exact (hp.dvd_mul.mp hd).resolve_right (fun k ↦ he ((Nat.prime_dvd_prime_iff_eq hp
        (by decide : Nat.Prime 3)).mp k))
    · exact hd
  have hn : ¬ p ∣ m := by
    intro hm
    have d := Int.ofNat_dvd_left.mpr (show p ∣ (z^2-z+1).natAbs from hm)
    have e := Int.ofNat_dvd_left.mpr (show p ∣ (z+1).natAbs from ht)
    have dp : (p:ℤ) ∣ (3:ℤ) := by
      rw [show (3:ℤ) = z^2-z+1-(z+1)*(z-2) by ring]
      exact dvd_sub d (dvd_mul_of_dvd_left e (z-2))
    exact he ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (by exact_mod_cast dp))
  have hs : p^2 ∣ t :=
    ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right
      (h p hp (dvd_mul_of_dvd_left ht m))
  unfold moveThree
  split_ifs
  · exact dvd_mul_of_dvd_left hs _
  · exact hs

theorem candidates (z : ℤ) (hz : z ≠ -1) (hl : z.natAbs < 2^28)
    (h : Full 2 (z^3+1).natAbs) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ a^2*b^3 ≤ 3*2^28 ∧
      (z+1).natAbs = (if a^2*b^3 % 3 = 0 then a^2*b^3 / 3 else a^2*b^3) := by
  have hp : 0 < moveThree (z+1).natAbs := by unfold moveThree; split <;> omega
  obtain ⟨a,b,ha,hb,hb',he⟩ := powerful_nat_eq_sq_mul_cube _ hp (linear h)
  refine ⟨a,b,ha,hb,hb',?_⟩
  rw [← he]
  unfold moveThree
  split_ifs <;> omega

/-- Trial division may stop once no prime below the cube root remains. -/
theorem square_test {v : ℕ} (hv : 0 < v) (hf : Full 2 v)
    (hk : ∀ p : ℕ, p.Prime → p ∣ v → v < p^3) : ∃ t : ℕ, v = t^2 := by
  obtain ⟨a,b,ha,hb,_,h⟩ := powerful_nat_eq_sq_mul_cube _ hv hf
  by_cases he : b = 1
  · exact ⟨a,by simpa [he] using h⟩
  have hd : b.minFac^3 ∣ v := by
    rw [h]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.minFac_dvd b) 3) _
  exact ((hk _ (Nat.minFac_prime he) (dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) hd)).not_ge
    (Nat.le_of_dvd hv hd)).elim

#print axioms linear
#print axioms candidates
#print axioms square_test


def fact (k t : ℕ) : ℕ :=
  match k with
  | 0 => t+1
  | j+1 => fact j t * fact j (t+2^j)

theorem fac_div (k t p : ℕ) (h1 : t < p) (h2 : p ≤ t+2^k) : p ∣ fact k t := by
  induction k generalizing t with
  | zero =>
    have : p=t+1 := by rw [pow_zero] at h2; omega
    rw [fact,this]
  | succ k ih =>
    rw [fact]
    rw [pow_succ] at h2
    rcases le_or_gt p (t+2^k) with h | h
    · exact dvd_mul_of_dvd_left (ih _ h1 h) _
    · exact dvd_mul_of_dvd_right (ih _ h (by omega)) _

def fifth (d : ℕ) :=
  if d < 2^5 then 0 else
  if d < 5^5 then 2 else
  if d < 17^5 then 4 else
  if d < 257^5 then 8 else 12

def witness (v w : ℕ) : Bool :=
  let d := w % 2^57
  let r := w / 2^57 % 2^29
  let c := w / 2^86
  let g := fifth d
  decide (1 < d ∧ v%d = 0 ∧ Nat.gcd d (v/d) = 1 ∧
     d < (2^g+1)^5 ∧ Nat.gcd d (fact g 0) = 1 ∧
     r^2 < d ∧ d < (r+1)^2 ∧ c^3 < d ∧ d < (c+1)^3)

theorem no_between {r d : ℕ} (e : ℕ) (lo : r^e < d) (hi : d < (r+1)^e)
    (n : ℕ) : d ≠ n^e := by
  rintro rfl
  rcases le_or_gt n r with a|a
  · exact lo.not_ge (Nat.pow_le_pow_left a e)
  · exact hi.not_ge (Nat.pow_le_pow_left a e)

theorem witness_sound {v w : ℕ} (h : witness v w) : ¬Full 2 v := by
  intro hv
  unfold witness at h
  dsimp only at h
  obtain ⟨hl,hd,hc,hb,hg,h1,h2,h3,h4⟩ := of_decide_eq_true h
  let d := w % 2^57
  have hp : Full 2 d := by
    refine inherit_powerful (show d.Coprime (v/d) from hc) ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
    exact hv
  have high : ∀ p : ℕ, p.Prime → p ∣ d → d < p^5 := by
    intro p pp hpd
    have big : 2^(fifth d) < p := by
      by_contra! hle
      have hr : p ∣ fact (fifth d) 0 :=
        fac_div _ _ _ pp.pos (by simpa using hle)
      exact pp.ne_one (Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd hpd hr))
    exact hb.trans_le (Nat.pow_le_pow_left big 5)
  rcases rough_shape (show 0<d by omega) le_rfl high hp with ⟨x,he⟩ | ⟨x,_,he⟩
  · exact no_between 2 h1 h2 x he
  · exact no_between 3 h3 h4 x he

def side (u w : ℕ) :=
  if u ≤ 25 then true else
    witness ((u-1)^3+1) (w % 2^105) && witness ((u+1)^3-1) (w / 2^105)

def entry (m w : ℕ) :=
  let u := if m % 3 = 0 then m/3 else m
  if 2^28 < u then true else side u w

/-- Most witnesses are small. A zero code skips an unused slot,
a short code packs 12, 6 and 4 bits, and a long code packs 105 bits. -/
def take (w : ℕ) : ℕ × ℕ :=
  if w % 2 = 0 then (0, w/2)
  else if w % 4 = 1 then
    (w/4 % 2^12 + w/2^14 % 2^6 * 2^57 + w/2^20 % 2^4 * 2^86, w/2^24)
  else (w/4 % 2^105, w/2^107)

def readTwo (w : ℕ) : ℕ × ℕ :=
  let (x,s) := take w
  let (y,t) := take s
  (x + y * 2^105, t)

def run (b a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, w => entry ((a+k+1)^2 * b^3) (readTwo w).1 && run b a k (readTwo w).2

def Band (b l h : ℕ) : Prop :=
  ∀ a, l < a → a ≤ h → ∃ w, entry (a^2*b^3) w = true

theorem band (b a k w : ℕ) (h : run b a k w = true) : Band b a (a+k) := by
  induction k generalizing w with
  | zero => intro n hn he; omega
  | succ k ih =>
    rw [run, Bool.and_eq_true] at h
    intro n hn he
    rcases eq_or_lt_of_le he with rfl | lt
    · exact ⟨(readTwo w).1,h.1⟩
    · exact ih (readTwo w).2 h.2 n hn (by omega)

theorem join {b l m r : ℕ} (a : Band b l m) (c : Band b m r) : Band b l r := by
  intro t ht hu
  rcases le_or_gt t m with p|p
  · exact a t ht p
  · exact c t p hu

def Rows (l h : ℕ) : Prop :=
  ∀ b, l < b → b ≤ h → ∀ a, 0 < a → a^2*b^3 ≤ 3*2^28 → ∃ w, entry (a^2*b^3) w = true

theorem single {b a : ℕ} (h : Band b 0 a) (limit : 3*2^28 < (a+1)^2*b^3) : Rows (b-1) b := by
  intro u hu hb x hx he
  have be : u=b := by omega
  subst u
  refine h x hx ?_
  by_contra! hlt
  exact limit.not_ge ((Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left hlt 2)).trans he)

theorem appendRows {l m r : ℕ} (a : Rows l m) (c : Rows m r) : Rows l r := by
  intro t ht hu
  rcases le_or_gt t m with p|p
  · exact a t ht p
  · exact c t p hu

theorem flat (allRows : Rows 0 930) (z : ℤ) (hl : z.natAbs < 2^28)
    (hz : 25 < (z+1).natAbs) (hp : Full 2 (z^3+1).natAbs) : False := by
  obtain ⟨a,b,ha,hb,_,hc,he⟩ := candidates z (by omega) hl hp
  have hmax : b ≤ 930 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h 3).trans
      ((Nat.le_mul_of_pos_left _ (show 0<a^2 by positivity)).trans hc)
    norm_num at this
  obtain ⟨w, hw⟩ := allRows b hb hmax a ha hc
  unfold entry at hw
  dsimp only at hw
  rw [← he, if_neg (by omega : ¬2^28 < (z+1).natAbs), side, if_neg hz.not_ge, Bool.and_eq_true] at hw
  by_cases hpos : 0 ≤ z
  · apply witness_sound hw.1
    have e : (z+1).natAbs-1 = z.natAbs := by omega
    rw [e, ← Int.natAbs_pow]
    have hn : 0 ≤ z^3 := by positivity
    have : (z^3+1).natAbs = (z^3).natAbs + 1 := by omega
    rwa [this] at hp
  · apply witness_sound hw.2
    have e : (z+1).natAbs+1 = z.natAbs := by omega
    rw [e, ← Int.natAbs_pow]
    have hn : z^3 < 0 := by
      have u : 0 < (-z)^3 := pow_pos (by omega) _
      rw [show (-z)^3 = -(z^3) by ring] at u
      omega
    have : (z^3+1).natAbs = (z^3).natAbs - 1 := by omega
    rwa [this] at hp


theorem finish (h : Height) (rows : Rows 0 930) : type_of% @OMA.S_mo_432432.main := by
  apply OMA.R_mo_432432_R2.main
  · intro z hz hp
    have hf := (cast_criterion _).mp hp
    exact (flat rows _ (below h z (by omega) (by omega) hf) (by omega) hf).elim
  · intro z hz hp
    have hf := (cast_criterion _).mp hp
    by_cases hz' : z < -26
    · exact (flat rows _ (below h z (by omega) (by omega) hf) (by omega) hf).elim
    have u : z = -26 ∨ z = -25 := by omega
    rcases u with rfl|rfl
    · have h19 := hp 19 (by decide) (by decide)
      norm_num at h19
    · have h7 := hp 7 (by decide) (by decide)
      norm_num at h7

#print axioms finish

set_option maxHeartbeats 1300000 in
theorem finite_of_rows (rows : Rows 0 930) : FiniteCheck := by
  intro z hl hp
  by_cases h : 25 < (z+1).natAbs
  · exact (flat rows _ hl h hp).elim
  have hn : -26 ≤ z := by omega
  have hm : z ≤ 24 := by omega
  let primes : List ℕ := [19, 7, 23, 2, 7, 5, 19, 2, 17, 307, 5, 2, 13, 61, 11, 2, 37,
    7, 7, 2, 5, 31, 7, 2, 7, 2, 2, 2, 2, 7, 5, 2, 7, 43, 19, 2, 7, 37, 7, 2, 5,
    211, 17, 2, 19, 5, 7, 2, 23, 2, 7]
  have check : ∀ i : Fin 51,
      let x : ℤ := i.val - 26
      let p := primes[i.val]?.getD 2
      (x = -1 ∨ x = 0 ∨ x = 2 ∨ x = 23) ∨
      (p.Prime ∧ p ∣ (x^3+1).natAbs ∧ ¬ p^2 ∣ (x^3+1).natAbs) := by
    unfold primes
    decide +kernel
  have hc := check ⟨(z+26).toNat, by omega⟩
  dsimp only at hc
  rw [show ((z+26).toNat:ℤ)-26 = z by omega] at hc
  exact hc.elim id fun ⟨p,d,e⟩ ↦ (e (hp _ p d)).elim

#print axioms witness_sound
end CubicNeighbour
