import OMAReductions.R_oeis_a394514_R1_H2_R1

open OMA.S_oeis_a394514 OMA.R_oeis_a394514_R1_H2_R1
namespace A394514Intervals
noncomputable abbrev X (n : ℕ) := (terms n).getD 1 0
noncomputable abbrev Y (n : ℕ) := (terms n).getD 0 0
noncomputable abbrev Z (n : ℕ) := next (terms n)

lemma interval {n w : ℕ} (hw : 0 < w) (hg : 1 < Nat.gcd w (Y n))
    (lo : min (X n) (Z n) < w) (hi : w < max (X n) (Z n)) : w ∈ terms n := by
  by_contra hf
  by_cases h : X n < Z n
  · have le : Z n ≤ w := column_rise_le n w h hw hf hg
    omega
  have wl : w ≤ X n - 1 := by omega
  have wz : Z n < w := by omega
  have le := Nat.le_findGreatest
    (P := fun j => 0 < j ∧ j ∉ terms n ∧ 1 < Nat.gcd j ((terms n).getD 0 0))
    wl ⟨hw,hf,hg⟩
  unfold X at le
  unfold Z next at wz
  simp only at wz
  split_ifs at wz <;> omega

def Full := ∃ r : ℕ, r.Prime ∧ ∀ j : ℕ, 1 ≤ j → ∃ k, j*r ∈ terms k

lemma centre {a : ℕ} (ha : 2 < a) (k : ℕ) (h : a ∈ terms k) :
    ∃ n, 0 < n ∧ Y n = a := by
  induction k with
  | zero => simp [terms] at h; omega
  | succ k ih =>
    rw [terms, List.mem_cons] at h
    exact h.elim (fun e => ⟨k+1, by omega, e.symm⟩) ih

lemma moving (no : ¬Full) (m B : ℕ) (hm : 1 < m) :
    ∃ n r : ℕ, 0 < n ∧ r.Prime ∧ B < r ∧ Y n = m*r := by
  have missing (r : ℕ) : ∃ j : ℕ, 1 ≤ j ∧ (r.Prime → ∀ k, j*r ∉ terms k) := by
    by_cases hr : r.Prime
    · have h : ¬∀ j : ℕ, 1 ≤ j → ∃ k, j*r ∈ terms k := fun t => no ⟨r, hr, t⟩
      push Not at h
      obtain ⟨j,hj,hk⟩ := h
      exact ⟨j,hj,fun _ => hk⟩
    exact ⟨1, le_rfl, fun h => (hr h).elim⟩
  choose f hf using missing
  let K := max m ((Finset.range (B+1)).sup f)
  obtain ⟨r,hr,_,col⟩ := column K (by unfold K; omega)
  have greater : B < r := by
    by_contra! h
    have le : f r ≤ K := le_trans
      (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega : r < B+1))) (le_max_right ..)
    exact (hf r).2 hr _ (col _ (hf r).1 le)
  obtain ⟨n,hn,he⟩ := centre (a := m*r) (by nlinarith [hr.two_le]) _
    (col m (by omega) (le_max_left ..))
  exact ⟨n,r,hn,hr,greater,he⟩

def Recur := ∃ p : ℕ, p.Prime ∧ ∀ B : ℕ, ∃ n, B < Y n ∧ p ∣ Y n ∧ (p ∣ X n ∨ p ∣ Z n)

lemma full_recur (h : Full) : Recur := by
  obtain ⟨p,hp,col⟩ := h
  refine ⟨p,hp,fun B => ?_⟩
  have large : B < p^B := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left hp.two_le B)
  obtain ⟨k,hk⟩ := col (p^(B+1)) (Nat.one_le_pow _ _ hp.pos)
  have big : B + 2 < p^(B+1)*p := by rw [pow_succ]; nlinarith [hp.two_le, Nat.mul_le_mul_right (p^B) hp.two_le]
  obtain ⟨n,_,e⟩ := centre (a := p^(B+1)*p) (by omega) k hk
  have g : 1 < Nat.gcd (Z n) (Y n) := column_next_gcd n
  obtain ⟨d,hd,dg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (Z n) (Y n) ≠ 1)
  have dy := dg.trans (Nat.gcd_dvd_right _ _)
  rw [e, ← pow_succ] at dy
  have eq := (Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow dy)
  refine ⟨n,by omega,by rw [e]; exact dvd_mul_left ..,Or.inr ?_⟩
  rw [← eq]
  exact dg.trans (Nat.gcd_dvd_left _ _)

lemma recurrence_bound (no : ¬Recur) (p : ℕ) : ∃ B, p.Prime → ∀ n, B < Y n → p ∣ Y n → ¬(p ∣ X n ∨ p ∣ Z n) := by
    by_cases hp : p.Prime
    · by_contra h
      push Not at h
      exact no ⟨p,hp,fun B => by obtain ⟨_,n,a,b,c⟩ := h B; exact ⟨n,a,b,c⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩

lemma wide (no : ¬Recur) (m L : ℕ) (hm : 1 < m) :
    ∃ n r : ℕ, r.Prime ∧ L < r ∧ Y n = m*r ∧ r ≤ min (X n) (Z n) ∧
      ∀ w : ℕ, min (X n) (Z n) < w → w < min (X n) (Z n)+r →
        1 < Nat.gcd w m → w ∈ terms n := by
  choose f hf using recurrence_bound no
  obtain ⟨n,r,hn,hr,large,e⟩ := moving (fun h => no (full_recur h)) m
    (max L ((Finset.range (m+1)).sup f)) hm
  have ry : r ≤ Y n := by rw [e]; nlinarith
  have both (x : ℕ) (g : 1 < Nat.gcd x (Y n)) (hx : x = X n ∨ x = Z n) : r ∣ x := by
    obtain ⟨d,hd,dg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x (Y n) ≠ 1)
    have dx := dg.trans (Nat.gcd_dvd_left _ _)
    have dy := dg.trans (Nat.gcd_dvd_right _ _)
    rcases hd.dvd_mul.mp (e ▸ dy : d ∣ m*r) with dm|dr
    · have dm' := Nat.le_of_dvd (by omega : 0 < m) dm
      have le := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega : d < m+1))
      exact (hf d hd n (by omega) dy (by rcases hx with h|h; exact Or.inl (h ▸ dx); exact Or.inr (h ▸ dx))).elim
    rw [← (Nat.prime_dvd_prime_iff_eq hd hr).mp dr]
    exact dx
  have rx := both (X n) (by rw [Nat.gcd_comm]; exact column_adjacent_gcd n hn) (.inl rfl)
  have rz := both (Z n) (column_next_gcd n) (.inr rfl)
  have hx : 0 < X n := (A394514F.inv n).2.1 _ (column_prev_mem n)
  obtain ⟨fresh,hz⟩ := A394514F.next_spec (terms n) (A394514F.inv n).2.2.1
  change 2 ≤ Z n at hz
  change Z n ∉ terms n at fresh
  have ne : Z n ≠ X n := fun h => fresh (h.symm ▸ column_prev_mem n)
  have gap : r ∣ max (X n) (Z n) - min (X n) (Z n) := by
    rcases le_total (X n) (Z n) with h|h
    · rw [max_eq_right h,min_eq_left h]; exact Nat.dvd_sub rz rx
    rw [max_eq_left h,min_eq_right h]; exact Nat.dvd_sub rx rz
  have width := Nat.le_of_dvd (by omega : 0 < max (X n) (Z n) - min (X n) (Z n)) gap
  have := Nat.le_of_dvd hx rx
  have := Nat.le_of_dvd (by omega : 0 < Z n) rz
  refine ⟨n,r,hr,by omega,e,by omega,fun w lo hi g => interval (by omega) ?_ lo (by omega)⟩
  exact lt_of_lt_of_le g (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.dvd_gcd (Nat.gcd_dvd_left w m) ((Nat.gcd_dvd_right w m).trans (by rw [e]; exact dvd_mul_right ..))))

lemma strip (no : ¬Recur) (m L : ℕ) (hm : 1 < m) :
    ∃ u n : ℕ, L < u ∧ ∀ w : ℕ, u < w → w ≤ u+L → 1 < Nat.gcd w m → w ∈ terms n := by
  obtain ⟨n,r,_,hr,_,h,fill⟩ := wide no m L hm
  exact ⟨_,n,hr.trans_le h,fun w lo hi => fill w lo (by omega)⟩

lemma smooth_bound (no : ¬Recur) (T : ℕ) :
    ∃ B, ∀ w n : ℕ, w ∈ terms n → B < w → ∃ p : ℕ, p.Prime ∧ p ∣ w ∧ T < p := by
  choose f hf using recurrence_bound no
  refine ⟨max 2 ((Finset.range (T+1)).sup f),fun w n hw h => ?_⟩
  obtain ⟨i,_,e⟩ := centre (by omega : 2 < w) n hw
  have g : 1 < Nat.gcd (Z i) (Y i) := column_next_gcd i
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (Z i) (Y i) ≠ 1)
  have dy := d.trans (Nat.gcd_dvd_right _ _)
  refine ⟨p,hp,e ▸ dy,?_⟩
  by_contra! hle
  have := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega : p < T+1))
  exact hf p hp i (by omega) dy (.inr (d.trans (Nat.gcd_dvd_left _ _)))

theorem deep_valleys (no : ¬Recur) (m C L : ℕ) (hm : 1 < m) :
    ∃ n r : ℕ, r.Prime ∧ L < r ∧ Y n = m*r ∧ C * Y n < min (X n) (Z n) := by
  obtain ⟨B,hB⟩ := smooth_bound no (C*m*m + m + 1)
  obtain ⟨n,r,pr,hr,e,h,fill⟩ := wide no m (L+B+m) hm
  refine ⟨n,r,pr,by omega,e,?_⟩
  let u := min (X n) (Z n)
  change r ≤ u at h
  change C * Y n < u
  by_contra! small
  let k := Nat.log m (r-1)
  let q := m^k
  have hq : q ≤ r-1 := Nat.pow_log_le_self m (by omega)
  have up : r-1 < q*m := by
    simpa [q,k,pow_succ] using Nat.lt_pow_succ_log_self hm (r-1)
  have dk : m ∣ q := by
    have hk : k ≠ 0 := by
      intro hk
      have : q = 1 := by simp [q,hk]
      rw [this,one_mul] at up
      omega
    exact dvd_pow_self m hk
  have pos : 0 < q := pow_pos (by omega : 0 < m) _
  let j := u/q+1
  have hu : u < q*j ∧ q*j ≤ u+q := by
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div u q
    have := Nat.mod_lt u pos
    omega
  have uj : j ≤ C*m*m+1 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have aux := Nat.mul_le_mul_left (C*m) (show r ≤ q*m by omega)
    rw [e] at small
    nlinarith only [hu.2,aux,small]
  have dw : m ∣ q*j := dk.trans (dvd_mul_right ..)
  have mem := fill (q*j) hu.1 (by change q*j < u+r; omega) (by rwa [Nat.gcd_eq_right dw])
  obtain ⟨p,hp,d,large⟩ := hB _ _ mem (by omega)
  rcases hp.dvd_mul.mp d with dq|dj
  · have := Nat.le_of_dvd (by omega : 0 < m) (hp.dvd_of_dvd_pow dq)
    omega
  have := Nat.le_of_dvd (Nat.succ_pos (u/q)) dj
  omega

#print axioms deep_valleys

theorem dichotomy : Recur ∨ ∀ L : ℕ, ∃ b n : ℕ, L < b ∧
    ∀ i : ℕ, i < L → b+i ∈ terms n := by
  by_cases h : Recur
  · exact Or.inl h
  right
  intro L
  let m := Nat.factorial (L+2)
  have hm : 1 < m := Nat.lt_of_lt_of_le (by decide : 1 < Nat.factorial 2)
    (Nat.factorial_le (by omega))
  obtain ⟨u,n,hu,fill⟩ := strip h m (m+L+2) hm
  let a := m * (u/m+1)
  have ha : u < a ∧ a ≤ u+m := by
    unfold a
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div u m
    have := Nat.mod_lt u (by omega : 0 < m)
    omega
  refine ⟨a+2,n,by omega,fun i hi => fill _ (by omega) (by omega) ?_⟩
  have dm : 2+i ∣ m := Nat.dvd_factorial (by omega) (by omega)
  have da : 2+i ∣ a := dm.trans (dvd_mul_right ..)
  have dw : 2+i ∣ a+2+i := by rw [Nat.add_assoc]; exact dvd_add da dvd_rfl
  exact lt_of_lt_of_le (by omega : 1 < 2+i)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd dw dm))

#print axioms dichotomy
end A394514Intervals
