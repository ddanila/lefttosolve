import ChordRoots

namespace A398490

/-- The seven ordinary fields and the Gaussian field remaining after the short-norm check. -/
def scoreField : Fin 8 → ℕ := ![59, 154, 219, 429, 1131, 2211, 2491, 1]

def angleWeight : Fin 8 → ℤ := ![5732, 9549, 15915, 22282, 5730, 1932, 4463, 487100]

def scoreFloor : Fin 8 → ℤ := ![500, 500, 500, 500, 500, 500, 500, 9990]

def weight₅ : Fin 8 → ℤ := ![-6, -74, 304, -122, -113, -170, 366, 3393]
def weight₁₇ : Fin 8 → ℤ := ![267, -119, -43, -145, -154, 218, 413, 1384]
def weight₁₈₁ : Fin 8 → ℤ := ![661, 456, 97, -192, 56, -41, 145, 3782]

def signedPower (d p e a b : ℕ) : ℤ :=
  let root := (liftedRoots d p 1).headD 0
  if (a + b*root) % p = 0 then e else -(e : ℤ)

def primeCharge (i : Fin 8) (e₅ e₁₇ e₁₈₁ a b : ℕ) : ℤ :=
  weight₅ i * signedPower (scoreField i) 5 e₅ a b +
    weight₁₇ i * signedPower (scoreField i) 17 e₁₇ a b +
    weight₁₈₁ i * signedPower (scoreField i) 181 e₁₈₁ a b

private abbrev LatticeVector := ℕ × ℤ

private def weightedNorm (d : ℕ) (vector : LatticeVector) : ℤ :=
  (vector.1 : ℤ)^2 + (d : ℤ)*vector.2^2

private def shorter (d : ℕ) (a b : LatticeVector) : LatticeVector :=
  if weightedNorm d a ≤ weightedNorm d b then a else b

private def euclidShort (d : ℕ) : ℕ → LatticeVector → LatticeVector → LatticeVector
  | 0, a, b => shorter d a b
  | fuel+1, a, b =>
    if b.1 = 0 then shorter d a b
    else shorter d a (euclidShort d fuel b (a.1 % b.1, a.2 - (a.1 / b.1 : ℕ)*b.2))

private def shortVector (d M root : ℕ) : LatticeVector :=
  let (u,v) := euclidShort d 256 (M^2, 0) (root, 1)
  if d = 1 ∧ v < 0 then (v.natAbs, u) else (u,v)

private def checkChord (i : Fin 8) (M e₅ e₁₇ e₁₈₁ a b : ℕ) : Bool :=
  if 0 < a ∧ 0 < b ∧ a^2 + scoreField i*b^2 = M^2 then
    let charge := primeCharge i e₅ e₁₇ e₁₈₁ a b
    decide (scoreFloor i * (M : ℤ) ≤ charge * (M : ℤ) + angleWeight i * (a : ℤ)) &&
      decide (2 * scoreFloor i ≤ -2 * charge + 3 * angleWeight i)
  else true

private def checkRoot (i : Fin 8) (M e₅ e₁₇ e₁₈₁ root : ℕ) : Bool :=
  let d := scoreField i
  let (u,v) := shortVector d M root
  decide ((M : ℤ)^2 ∣ (u : ℤ) - (root : ℤ)*v) &&
    decide (0 < weightedNorm d (u,v)) &&
    decide (weightedNorm d (u,v) ≤ (d : ℤ)*(M : ℤ)^2) &&
    decide (weightedNorm d (u,v) < (d : ℤ)*(M : ℤ)^2 ∨ 0 ≤ v) &&
    (if 0 < v then
      let g := Nat.gcd u v.natAbs
      checkChord i M e₅ e₁₇ e₁₈₁ (u/g) (v.natAbs/g)
    else true)

section

private def rootsTable2 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [1, 3]],
     [[0], []],
     [[0], [1, 3]],
     [[0], []],
     [[0], [1, 3]],
     [[0], [1, 3]],
     [[0], [1, 3]],
     [[0], []]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable2_eq : ∀ (i : Fin 8) (e : Fin 2),
    rootsTable2 i e.val = liftedRoots (scoreField i) 2 (2*e.val) := by
  decide +kernel

private def rootsTable5 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [21, 4], [396, 229], [14146, 1479]],
     [[0], [11, 14], [311, 314], [6561, 9064]],
     [[0], [16, 9], [216, 409], [216, 15409]],
     [[0], [11, 14], [611, 14], [10611, 5014]],
     [[0], [12, 13], [37, 588], [2537, 13088]],
     [[0], [17, 8], [17, 608], [11892, 3733]],
     [[0], [22, 3], [622, 3], [5622, 10003]],
     [[0], [7, 18], [182, 443], [14557, 1068]]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable5_eq : ∀ (i : Fin 8) (e : Fin 4),
    rootsTable5 i e.val = liftedRoots (scoreField i) 5 (2*e.val) := by
  decide +kernel

private def rootsTable17 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [88, 201], [35635, 47886], [24089683, 47886]],
     [[0], [55, 234], [75195, 8326], [3750119, 20387450]],
     [[0], [57, 232], [43985, 39536], [14409597, 9727972]],
     [[0], [212, 77], [35759, 47762], [16489396, 7648173]],
     [[0], [5, 284], [50002, 33519], [3474363, 20663206]],
     [[0], [123, 166], [10238, 73283], [10867968, 13269601]],
     [[0], [158, 131], [14608, 68913], [23400488, 737081]],
     [[0], [38, 251], [27493, 56028], [23747457, 390112]]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable17_eq : ∀ (i : Fin 8) (e : Fin 4),
    rootsTable17 i e.val = liftedRoots (scoreField i) 17 (2*e.val) := by
  decide +kernel

private def rootsTable181 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [20113, 12648], [789724018, 283559103]],
     [[0], [23612, 9149], [952975580, 120307541]],
     [[0], [2733, 30028], [90717942, 982565179]],
     [[0], [21784, 10977], [777604119, 295679002]],
     [[0], [9321, 23440], [246994500, 826288621]],
     [[0], [2079, 30682], [34073519, 1039209602]],
     [[0], [14542, 18219], [888296296, 184986825]],
     [[0], [3458, 29303], [282599844, 790683277]]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable181_eq : ∀ (i : Fin 8) (e : Fin 3),
    rootsTable181 i e.val = liftedRoots (scoreField i) 181 (2*e.val) := by
  decide +kernel

private def checkDenominator (i : Fin 8) (e₂ e₅ e₁₇ e₁₈₁ : ℕ) : Bool :=
  let M := 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁
  (combineDenominatorRoots (2*e₂) (2*e₅) (2*e₁₇) (2*e₁₈₁)
    (rootsTable2 i e₂) (rootsTable5 i e₅) (rootsTable17 i e₁₇) (rootsTable181 i e₁₈₁)).all
    (checkRoot i M e₅ e₁₇ e₁₈₁)


private def checkSlice (i : Fin 8) (e₂ : ℕ) : Bool :=
  (List.range 4).all fun e₅ =>
    (List.range 4).all fun e₁₇ =>
      (List.range 3).all fun e₁₈₁ => checkDenominator i e₂ e₅ e₁₇ e₁₈₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_0_0 : checkSlice 0 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_0_1 : checkSlice 0 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_1_0 : checkSlice 1 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_1_1 : checkSlice 1 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_2_0 : checkSlice 2 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_2_1 : checkSlice 2 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_3_0 : checkSlice 3 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_3_1 : checkSlice 3 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_4_0 : checkSlice 4 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_4_1 : checkSlice 4 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_5_0 : checkSlice 5 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_5_1 : checkSlice 5 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_6_0 : checkSlice 6 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_6_1 : checkSlice 6 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_7_0 : checkSlice 7 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_7_1 : checkSlice 7 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedSlice (i : Fin 8) (e₂ : Fin 2) : checkSlice i e₂.val = true := by
  fin_cases i <;> fin_cases e₂
  · exact checked_0_0
  · exact checked_0_1
  · exact checked_1_0
  · exact checked_1_1
  · exact checked_2_0
  · exact checked_2_1
  · exact checked_3_0
  · exact checked_3_1
  · exact checked_4_0
  · exact checked_4_1
  · exact checked_5_0
  · exact checked_5_1
  · exact checked_6_0
  · exact checked_6_1
  · exact checked_7_0
  · exact checked_7_1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked (i : Fin 8) (e₂ : Fin 2) (e₅ e₁₇ : Fin 4) (e₁₈₁ : Fin 3) :
    checkDenominator i e₂.val e₅.val e₁₇.val e₁₈₁.val = true := by
  have h := checkedSlice i e₂
  unfold checkSlice at h
  have h₅ := List.all_eq_true.mp h e₅.val (List.mem_range.mpr e₅.isLt)
  have h₁₇ := List.all_eq_true.mp h₅ e₁₇.val (List.mem_range.mpr e₁₇.isLt)
  exact List.all_eq_true.mp h₁₇ e₁₈₁.val (List.mem_range.mpr e₁₈₁.isLt)

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every primitive chord in a listed field satisfies both of the finite
minor-arc and major-arc score inequalities. -/
theorem primitive_chord_scores {i : Fin 8} {M a b : ℕ}
    (hM : 0 < M) (hdiv : M ∣ 2 * 20119349125)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hnorm : a^2 + scoreField i*b^2 = M^2) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ : ℕ,
      e₂ ≤ 1 ∧ e₅ ≤ 3 ∧ e₁₇ ≤ 3 ∧ e₁₈₁ ≤ 2 ∧
      M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ ∧
      scoreFloor i * (M : ℤ) ≤ primeCharge i e₅ e₁₇ e₁₈₁ a b * (M : ℤ) +
        angleWeight i * (a : ℤ) ∧
      2 * scoreFloor i ≤ -2 * primeCharge i e₅ e₁₇ e₁₈₁ a b + 3 * angleWeight i := by
  obtain ⟨e₂, e₅, e₁₇, e₁₈₁, r, h₂, h₅, h₁₇, h₁₈₁, he, hr, hc⟩ :=
    chord_root_in_enumeration hM hdiv hab hnorm
  have hslice := checked i ⟨e₂, by omega⟩ ⟨e₅, by omega⟩ ⟨e₁₇, by omega⟩ ⟨e₁₈₁, by omega⟩
  change checkDenominator i e₂ e₅ e₁₇ e₁₈₁ = true at hslice
  have hroot : checkRoot i M e₅ e₁₇ e₁₈₁ r = true := by
    unfold checkDenominator at hslice
    rw [rootsTable2_eq i ⟨e₂, by omega⟩, rootsTable5_eq i ⟨e₅, by omega⟩,
      rootsTable17_eq i ⟨e₁₇, by omega⟩, rootsTable181_eq i ⟨e₁₈₁, by omega⟩] at hslice
    rw [he]
    apply List.all_eq_true.mp hslice
    simpa only [Nat.mul_comm 2, denominatorRoots] using hr
  obtain ⟨u, v, huv⟩ : ∃ u : ℕ, ∃ v : ℤ, shortVector (scoreField i) M r = (u,v) := by
    exact ⟨_, _, rfl⟩
  have hparts :
      ((M : ℤ)^2 ∣ (u : ℤ) - (r : ℤ)*v) ∧
      0 < weightedNorm (scoreField i) (u,v) ∧
      weightedNorm (scoreField i) (u,v) ≤ (scoreField i : ℤ)*(M : ℤ)^2 ∧
      (weightedNorm (scoreField i) (u,v) < (scoreField i : ℤ)*(M : ℤ)^2 ∨ 0 ≤ v) ∧
      (if 0 < v then
        let g := Nat.gcd u v.natAbs
        checkChord i M e₅ e₁₇ e₁₈₁ (u/g) (v.natAbs/g)
      else true) = true := by
    simpa only [checkRoot, huv, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hroot
  obtain ⟨hvd, hp, hbound, hsmall, htest⟩ := hparts
  have hd : 0 < (scoreField i : ℤ) := by fin_cases i <;> decide
  have har : 0 < (a : ℤ) := by exact_mod_cast ha
  have hbr : 0 < (b : ℤ) := by exact_mod_cast hb
  have hur : 0 ≤ (u : ℤ) := by positivity
  have hsufficient : (u : ℤ)^2 + (scoreField i : ℤ)*v^2 < (scoreField i : ℤ)*(M : ℤ)^2 ∨
      (u : ℤ)*(a : ℤ) + (scoreField i : ℤ)*v*(b : ℤ) ≠ 0 := by
    rcases hsmall with hlt | hv
    · exact Or.inl hlt
    · apply Or.inr
      have hnonzero : 0 < (u : ℤ) ∨ 0 < v := by
        by_contra! hz
        have hu0 : u = 0 := by omega
        have hv0 : v = 0 := by omega
        simp [weightedNorm, hu0, hv0] at hp
      rcases hnonzero with hu | hv'
      · have hpositive : 0 < (u : ℤ)*(a : ℤ) + (scoreField i : ℤ)*v*(b : ℤ) := by positivity
        exact hpositive.ne'
      · have hpositive : 0 < (u : ℤ)*(a : ℤ) + (scoreField i : ℤ)*v*(b : ℤ) := by positivity
        exact hpositive.ne'
  have hdir := chord_lattice_collinear hd (by exact_mod_cast hM)
    (by exact_mod_cast hnorm) hbound hsufficient hc hvd
  have hv : 0 < v := by
    by_contra! hv
    have hprod := mul_nonneg hur hbr.le
    have hva : v = 0 := by
      by_contra hh
      have := mul_neg_of_neg_of_pos (lt_of_le_of_ne hv hh) har
      linarith
    have huz : u = 0 := by
      have hh : (u : ℤ) * (b : ℤ) = 0 := by simpa [hva] using hdir
      exact_mod_cast (mul_eq_zero.mp hh).resolve_right hbr.ne'
    simp [weightedNorm, huz, hva] at hp
  have hu : 0 < u := by
    by_contra! hu
    have := mul_pos hv har
    simp [Nat.eq_zero_of_le_zero hu] at hdir
    omega
  let g := u.gcd v.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hdira : u*b = v.natAbs*a := by
    have hvabs : (v.natAbs : ℤ) = v := by omega
    exact_mod_cast (show (u : ℤ)*(b : ℤ) = (v.natAbs : ℤ)*(a : ℤ) by rw [hvabs, hdir])
  have hcancel : (u/g)*b = (v.natAbs/g)*a := by
    apply Nat.mul_left_cancel hg
    have hu' : g * (u/g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v.natAbs)
    have hv' : g * (v.natAbs/g) = v.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v.natAbs)
    calc
      _ = u*b := by rw [← Nat.mul_assoc, hu']
      _ = v.natAbs*a := hdira
      _ = _ := by rw [← Nat.mul_assoc, hv']
  obtain ⟨ha', hb'⟩ := primitive_direction_eq ha hab (Nat.coprime_div_gcd_div_gcd hg) hcancel
  have hs : checkChord i M e₅ e₁₇ e₁₈₁ a b = true := by
    simpa only [hv, ↓reduceIte, ← ha', ← hb'] using htest
  refine ⟨e₂, e₅, e₁₇, e₁₈₁, h₂, h₅, h₁₇, h₁₈₁, he, ?_⟩
  simpa only [checkChord, ha, hb, hnorm, and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] using hs

end A398490
