import Mathlib

/-!
P-0105. The sharp upper example, the ratio-32 obstruction, and a reduction
to the spaced product pairs. Enumeration is an explicit hypothesis.

The definitions are from the upstream statement. The LCM lemmas, product
comparison and rational arithmetic are adapted from the two R1 reductions
and the R1.H1.R1.H1 proof by @bigdegenenergy and @PaulClark4AWC,
with the statement by @cenyejinxi, at 4be6a5f21ae6d9e1ebfe2932be8507d08066c96f.
-/

namespace FiveLCM

def L (t : ℕ) : ℕ := (Finset.Icc (t + 1) (t + 5)).lcm id
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem L_pos (t : ℕ) : 0 < L t := by
  unfold L
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

def P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)

def defect (t : ℕ) : ℕ :=
  ((if t % 2 = 0 then 2 else if t % 4 = 1 then 4 else 8) : ℕ) *
    (if t % 3 = 0 then 1 else 3)

private theorem gcd_lcm_right {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hac := Nat.gcd_pos_of_pos_left c ha
  have hbc := Nat.lcm_pos hb hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ ha).ne'
    (Nat.lcm_pos hab hac).ne'
  simp only [Nat.factorization_gcd ha.ne' hbc.ne', Nat.factorization_gcd ha.ne' hb.ne',
    Nat.factorization_gcd ha.ne' hc.ne', Nat.factorization_lcm hb.ne' hc.ne',
    Nat.factorization_lcm hab.ne' hac.ne']
  intro p
  exact inf_sup_left _ _ _

private theorem gcd_offset (t i j : ℕ) :
    (t + i + j).gcd (t + i) = (t + i + j).gcd j := by
  calc
    _ = j.gcd (t + i) := by
      rw [show t + i + j = j + (t + i) by omega, Nat.gcd_add_self_left]
    _ = (t + i).gcd j := Nat.gcd_comm _ _
    _ = _ := (Nat.gcd_add_self_left j (t + i)).symm

private theorem L_fold (t : ℕ) :
    L t = (t + 5).lcm ((t + 4).lcm ((t + 3).lcm ((t + 2).lcm (t + 1)))) := by
  have hs : Finset.Icc (t + 1) (t + 5) = {t + 5, t + 4, t + 3, t + 2, t + 1} := by
    ext x
    simp
    omega
  simp [L, hs, Finset.lcm_insert, lcm_eq_nat_lcm]

private def d3 (t : ℕ) : ℕ := (t + 3).gcd 2
private def d4 (t : ℕ) : ℕ := ((t + 4).gcd 2).lcm ((t + 4).gcd 3)
private def d5 (t : ℕ) : ℕ := ((t + 5).gcd 2).lcm (((t + 5).gcd 3).lcm ((t + 5).gcd 4))

private theorem gcd_period (t k j : ℕ) (hj : j ∣ 12) :
    (t + k).gcd j = (t % 12 + k).gcd j := by
  rw [Nat.gcd_comm (t + k), Nat.gcd_comm (t % 12 + k),
    Nat.gcd_rec j (t + k), Nat.gcd_rec j (t % 12 + k)]
  congr 1
  rw [Nat.add_mod t k, Nat.add_mod (t % 12) k, Nat.mod_mod_of_dvd t hj]

private theorem defect_eq (t : ℕ) : defect t = d3 t * d4 t * d5 t := by
  have hmod (j : ℕ) (hj : j ∣ 12) : t % 12 % j = t % j := Nat.mod_mod_of_dvd t hj
  have hd : defect t = defect (t % 12) := by
    simp [defect, hmod 2 (by decide), hmod 3 (by decide), hmod 4 (by decide)]
  rw [hd]
  unfold d3 d4 d5
  rw [gcd_period t 3 2 (by decide), gcd_period t 4 2 (by decide),
    gcd_period t 4 3 (by decide), gcd_period t 5 2 (by decide),
    gcd_period t 5 3 (by decide), gcd_period t 5 4 (by decide)]
  have h : ∀ r : Fin 12, defect r.val = d3 r.val * d4 r.val * d5 r.val := by decide +kernel
  exact h ⟨t % 12, Nat.mod_lt _ (by decide)⟩

theorem product_lcm (t : ℕ) : L t * defect t = P t := by
  let a := t + 1
  let b := t + 2
  let c := t + 3
  let d := t + 4
  let e := t + 5
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have he : 0 < e := by dsimp [e]; omega
  have offsets (i j : ℕ) (hij : i < j) : (t + j).gcd (t + i) = (t + j).gcd (j - i) := by
    have h := gcd_offset t i (j - i)
    rwa [show t + i + (j - i) = t + j by omega] at h
  have hba : b.gcd a = 1 := by simpa [a, b] using offsets 1 2 (by decide)
  have hcb : c.gcd b = 1 := by simpa [b, c] using offsets 2 3 (by decide)
  have hd_c : d.gcd c = 1 := by simpa [c, d] using offsets 3 4 (by decide)
  have hed : e.gcd d = 1 := by simpa [d, e] using offsets 4 5 (by decide)
  have hc' : c.gcd (b.lcm a) = d3 t := by
    rw [gcd_lcm_right hc hb ha, hcb, Nat.lcm_one_left]
    exact offsets 1 3 (by decide)
  have hd' : d.gcd (c.lcm (b.lcm a)) = d4 t := by
    rw [gcd_lcm_right hd hc (Nat.lcm_pos hb ha), hd_c, Nat.lcm_one_left,
      gcd_lcm_right hd hb ha]
    rw [offsets 2 4 (by decide : 2 < 4), offsets 1 4 (by decide : 1 < 4)]
    rfl
  have he' : e.gcd (d.lcm (c.lcm (b.lcm a))) = d5 t := by
    rw [gcd_lcm_right he hd (Nat.lcm_pos hc (Nat.lcm_pos hb ha)), hed, Nat.lcm_one_left,
      gcd_lcm_right he hc (Nat.lcm_pos hb ha), gcd_lcm_right he hb ha]
    rw [offsets 3 5 (by decide : 3 < 5), offsets 2 5 (by decide : 2 < 5),
      offsets 1 5 (by decide : 1 < 5)]
    rfl
  have h2 := Nat.lcm_mul_gcd b a
  have h3 := Nat.lcm_mul_gcd c (b.lcm a)
  have h4 := Nat.lcm_mul_gcd d (c.lcm (b.lcm a))
  have h5 := Nat.lcm_mul_gcd e (d.lcm (c.lcm (b.lcm a)))
  rw [hba, mul_one] at h2
  rw [hc'] at h3
  rw [hd'] at h4
  rw [he'] at h5
  rw [defect_eq, L_fold]
  change e.lcm (d.lcm (c.lcm (b.lcm a))) * (d3 t * d4 t * d5 t) = a * b * c * d * e
  calc
    _ = e.lcm (d.lcm (c.lcm (b.lcm a))) * d5 t * d4 t * d3 t := by ac_rfl
    _ = e * (d.lcm (c.lcm (b.lcm a)) * d4 t) * d3 t := by rw [h5]; ac_rfl
    _ = e * d * (c.lcm (b.lcm a) * d3 t) := by rw [h4]; ac_rfl
    _ = _ := by rw [h3, h2]; ac_rfl

private theorem defect_mem (t : ℕ) :
    (let defect (t : ℕ) : ℕ :=
      ((if t % 2 = 0 then 2 else if t % 4 = 1 then 4 else 8) : ℕ) *
        (if t % 3 = 0 then 1 else 3)
    defect t ∈ ({2, 4, 6, 8, 12, 24} : Finset ℕ)) := by
  dsimp only
  split <;> split <;> (try split) <;> decide

private theorem product_mono : StrictMono (fun t : ℕ => (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)) := by
  intro x y hxy
  dsimp only
  gcongr

private theorem product_ne_scaled (n m : ℕ) :
    (let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
    P m ≠ 32 * P n) := by
  let P (t : ℕ) : ℕ := (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5)
  change P m ≠ 32 * P n
  have hlo : P (2 * n + 2) < 32 * P n := by
    have h : P (2 * n + 2) + 20 * (n + 3) * (n + 2) * (4 * n^2 + 18 * n + 11) =
        32 * P n := by unfold P; ring
    have hpos : 0 < 20 * (n + 3) * (n + 2) * (4 * n^2 + 18 * n + 11) := by positivity
    omega
  have hhi : 32 * P n < P (2 * n + 3) := by
    have h : 32 * P n + (120 * n^3 + 1080 * n^2 + 3120 * n + 2880) =
        P (2 * n + 3) := by unfold P; ring
    omega
  have hmono : StrictMono P := product_mono
  intro he
  by_cases hm : m ≤ 2 * n + 2
  · rw [← he] at hlo
    exact (not_lt_of_ge (hmono.monotone hm)) hlo
  · rw [← he] at hhi
    exact (not_lt_of_ge (hmono.monotone (show 2 * n + 3 ≤ m by omega))) hhi

theorem upper : height ((L 17 : ℚ) / (L 6 : ℚ)) = 19 := by decide +kernel

/-- This predicate allows independent choices for the two defects. -/
def Possible (cap n m : ℕ) : Prop :=
  ∃ a b dn dm : ℕ, 1 ≤ a ∧ a ≤ cap ∧ 1 ≤ b ∧ b ≤ cap ∧
    dn ∈ ({2, 4, 6, 8, 12, 24} : Finset ℕ) ∧ dm ∈ ({2, 4, 6, 8, 12, 24} : Finset ℕ) ∧
    b * dn < a * dm ∧ a * dm ≠ 32 * (b * dn) ∧
    (b * dn) * P m = (a * dm) * P n

theorem candidate (cap n m : ℕ) (hm : n + 5 ≤ m)
    (bound : height ((L m : ℚ) / (L n : ℚ)) ≤ cap) : Possible cap n m := by
  have hln := L_pos n
  have hlm := L_pos m
  let q : ℚ := (L m : ℚ) / (L n : ℚ)
  let a := q.num.natAbs
  let b := q.den
  have hq : 0 < q := div_pos (by exact_mod_cast hlm) (by exact_mod_cast hln)
  have hnum : (a : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
  have ha : 0 < a := by have := Rat.num_pos.mpr hq; omega
  have hb : 0 < b := q.den_pos
  have hnumQ : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast hnum
  have hratio : (a : ℚ) / (b : ℚ) = (L m : ℚ) / (L n : ℚ) := by
    rw [hnumQ, Rat.num_div_den]
  have cross : b * L m = a * L n := by
    have h := (div_eq_div_iff (show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne')
      (show (L n : ℚ) ≠ 0 by exact_mod_cast hln.ne')).mp hratio
    rw [mul_comm (L m : ℚ) (b : ℚ)] at h
    exact_mod_cast h.symm
  have hdef := product_lcm
  have hd : 0 < defect n := by unfold defect; split_ifs <;> decide
  have eqP : (b * defect n) * P m = (a * defect m) * P n := by
    calc
      _ = (b * L m) * (defect n * defect m) := by rw [← hdef m]; ac_rfl
      _ = (a * L n) * (defect n * defect m) := by rw [cross]
      _ = _ := by rw [← hdef n]; ac_rfl
  have ne32 : a * defect m ≠ 32 * (b * defect n) := by
    intro he
    have hscaled : (b * defect n) * P m = (b * defect n) * (32 * P n) := by
      rw [eqP, he]
      ac_rfl
    exact product_ne_scaled n m (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hb hd) hscaled)
  have grow : P n < P m := product_mono (show n < m by omega)
  have strict : b * defect n < a * defect m := by
    by_contra! h
    have := Nat.mul_le_mul_right (P n) h
    have greater := Nat.mul_lt_mul_of_pos_left grow (Nat.mul_pos hb hd)
    omega
  change max a b ≤ cap at bound
  exact ⟨a, b, defect n, defect m, ha, (max_le_iff.mp bound).1, hb,
    (max_le_iff.mp bound).2, defect_mem n, defect_mem m, strict, ne32, eqP⟩

def Listed (n m : ℕ) : Prop :=
    (n = 1 ∧ m = 7) ∨
    (n = 3 ∧ m = 11) ∨
    (n = 4 ∧ m = 13) ∨
    (n = 5 ∧ m = 11) ∨
    (n = 5 ∧ m = 13) ∨
    (n = 6 ∧ m = 13) ∨
    (n = 6 ∧ m = 17) ∨
    (n = 10 ∧ m = 17) ∨
    (n = 11 ∧ m = 23) ∨
    (n = 13 ∧ m = 31)

/-- Check every surviving spaced pair with the actual LCMs. -/
theorem inspect (n m : ℕ) (h : Listed n m) :
    19 ≤ height ((L m : ℚ) / (L n : ℚ)) ∧
    (height ((L m : ℚ) / (L n : ℚ)) = 19 ↔ n = 6 ∧ m = 17) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals decide +kernel

/-- Only the exhaustive search is assumed. The bound is on the first centre. -/
theorem of_enumeration (B : ℕ)
    (enumeration : ∀ n m : ℕ, 1 ≤ n → n + 5 ≤ m → n + 3 ≤ B →
      Possible 19 n m → Listed n m)
    (n m : ℕ) (hn : 1 ≤ n) (hm : n + 5 ≤ m) (hB : n + 3 ≤ B) :
    19 ≤ height ((L m : ℚ) / (L n : ℚ)) ∧
    (height ((L m : ℚ) / (L n : ℚ)) = 19 ↔ n = 6 ∧ m = 17) := by
  by_cases h : height ((L m : ℚ) / (L n : ℚ)) ≤ 19
  · exact inspect n m (enumeration n m hn hm hB (candidate 19 n m hm h))
  · refine ⟨by omega, ⟨by omega, ?_⟩⟩
    rintro ⟨rfl, rfl⟩
    exact upper

#print axioms upper
#print axioms candidate
#print axioms inspect
#print axioms of_enumeration

end FiveLCM
