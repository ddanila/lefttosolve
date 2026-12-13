import OMAReductions.R_oeis_a344338_R1

/-! Disjoint interval test for OEIS A344338. -/
namespace PowerCollision
open Finset OMA.S_oeis_a344338

def B (a l n : ℕ) := ∑ i ∈ range l, (a+i)^n

lemma split (a l m n : ℕ) : B a (l+m) n = B a l n + B (a+l) m n := by
  simp only [B, sum_range_add, Nat.add_assoc]

lemma pos {a l : ℕ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) : 0 < B a l n := by
  exact sum_pos (fun i _ => by exact pow_pos (by omega : 0 < a+i) n) (nonempty_range_iff.mpr (by omega))

lemma mono {a l m : ℕ} (ha : 0 < a) (h : l < m) (n : ℕ) : B a l n < B a m n := by
  rw [← Nat.add_sub_of_le h.le, split]
  exact Nat.lt_add_of_pos_right (pos (by omega) (by omega) n)

lemma rise (x n : ℕ) : x^(n+1) + (n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    rw [pow_succ (x+1) (n+1)]
    refine le_trans ?_ h
    simp only [pow_succ]
    nlinarith [Nat.zero_le ((n+1)*x^n)]

lemma prefix_bound (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (n+1)*B 0 d n < d^(n+1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · simp [h, B, zero_pow hn.ne']
    have step := rise d n
    rw [B, sum_range_succ, Nat.zero_add, Nat.mul_add]
    exact lt_of_lt_of_le (Nat.add_lt_add_right (ih (by omega)) _) step

lemma cutoff {a u c v n : ℕ} (hn : 0 < n) (ha : 0 < a) (sep : a+u ≤ c)
    (eq : B c v n ≤ B a u n) : (n+1)*v < c := by
  have lower : v*c^n ≤ B c v n := by
    calc
      _ = ∑ _i ∈ range v, c^n := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega : c ≤ c+i) n
  have upper : B a u n ≤ B 0 (a+u) n := by rw [split, zero_add]; omega
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left (n+1) (lower.trans (eq.trans upper)))
    (prefix_bound n (a+u) hn (by omega))
  have g := lt_of_lt_of_le h (Nat.pow_le_pow_left sep (n+1))
  rw [← Nat.mul_assoc, pow_succ, Nat.mul_comm (c^n)] at g
  exact lt_of_not_ge fun bad => (not_le_of_gt g) (Nat.mul_le_mul_right _ bad)

/-- Once the right interval catches up, it leads at every higher exponent. -/
lemma crosses {a u c v n m : ℕ} (ha : 0 < a) (hu : 0 < u) (sep : a+u ≤ c)
    (eq : B a u n ≤ B c v n) (hlt : n < m) : B a u m < B c v m := by
  have step (k : ℕ) (hk : B a u k ≤ B c v k) : B a u (k+1) < B c v (k+1) := by
    calc
      _ < B a u k * c := by
        unfold B
        rw [sum_mul]
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hu.ne')
        intro i hi
        rw [pow_succ]
        simp only [mem_range] at hi
        exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
      _ ≤ B c v k * c := Nat.mul_le_mul_right c hk
      _ ≤ _ := by
        unfold B
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (by omega)
  induction m, hlt using Nat.le_induction with
  | base => exact step n eq
  | succ k _ ih => exact step k ih.le

/-- Cancel the intersection, preserving the difference of the lengths. -/
lemma cancel {a b l r n : ℕ} (ha : 0 < a) (hab : a < b) (hl : 2 ≤ l)
    (hr : 2 ≤ r) (eq : B a l n = B b r n) :
    ∃ u c v : ℕ, 0 < u ∧ 0 < v ∧ a+u ≤ c ∧ 2 ≤ c+v-(a+u) ∧
      l+v = r+u ∧ B c v n ≤ B b r n ∧ B a u n = B c v n := by
  by_cases dis : a+l ≤ b
  · exact ⟨l,b,r,by omega,by omega,dis,by omega,by omega,le_rfl,eq⟩
  let t := a+l-b
  have sp : B a l n = B a (b-a) n + B b t n := by
    have e : l = b-a+t := by unfold t; omega
    rw [e, split, Nat.add_sub_of_le hab.le]
  have lt : t < r := by
    have pp := pos ha (show 0 < b-a by omega) n
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [h] at eq; omega
    have := mono (show 0 < b by omega) h n
    omega
  have sp' := split b t (r-t) n
  rw [Nat.add_sub_of_le lt.le] at sp'
  refine ⟨b-a,b+t,r-t,by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
  unfold t
  omega

/-- The bound on n depends only on the start and length of the upper block.
The two disjoint blocks may be separated by a gap. -/
def Test : Prop :=
  ∀ a u c v n : ℕ, 0 < a → 0 < v → v < u → a+u ≤ c → 2 ≤ c+v-(a+u) →
    4 ≤ n → (n+1)*v < c → B a u n ≠ B c v n

lemma ordered (test : Test) {a b l r n : ℕ} (hn : 4 ≤ n) (ha : 0 < a)
    (hab : a < b) (hl : 2 ≤ l) (hr : 2 ≤ r) (eq : B a l n = B b r n) : False := by
  obtain ⟨u,c,v,hu,hv,sep,gap,_,_,e⟩ := cancel ha hab hl hr eq
  have vu : v < u := by
    by_contra! h
    have zero : B a u 0 ≤ B c v 0 := by simpa [B] using h
    exact (crosses ha hu sep zero (show 0 < n by omega)).ne e
  exact test a u c v n ha hv vu sep gap hn (cutoff (by omega) ha sep e.ge) e

theorem criterion : OMA.R_oeis_a344338_R1.H2 ↔ Test := by
  constructor
  · intro no a u c v n ha hv vu sep gap hn _ e
    let t := c-(a+u)
    have h : a+u+t = c := by unfold t; omega
    have eq : B a (u+t) n = B (a+u) (t+v) n := by
      rw [split, split (a+u), h, e, Nat.add_comm]
    apply no n (B a (u+t) n) a (u+t) (a+u) (t+v) hn
    · exact ⟨ha,by omega,rfl⟩
    · exact ⟨by omega,by omega,eq⟩
    · omega
  · rintro test n N a l b r hn ⟨ha,hl,h⟩ ⟨hb,hr,h'⟩ ne
    have eq : B a l n = B b r n := h.symm.trans h'
    rcases lt_trichotomy a b with ab|ab|ab
    · exact ordered test hn ha ab hl hr eq
    · subst b
      rcases lt_or_gt_of_ne ne with x|x
      · exact (mono ha x n).ne eq
      · exact (mono ha x n).ne eq.symm
    · exact ordered test hn hb ab hr hl eq.symm

/-- For any fixed shape there is a first exponent at least four
where the upper block catches up. -/
theorem first {a u c v : ℕ} (ha : 0 < a) (hv : 0 < v) (sep : a+u ≤ c) :
    ∃ k : ℕ, IsLeast {n : ℕ | 4 ≤ n ∧ B a u n ≤ B c v n} k ∧ k ≤ max 4 (c/v) := by
  let t := max 4 (c/v)
  have suff : B a u t ≤ B c v t := by
    by_contra! h
    have low : 4 ≤ t := le_max_left _ _
    have hi := cutoff (by omega : 0 < t) ha sep h.le
    have bad : t+1 ≤ c/v := (Nat.le_div_iff_mul_le hv).2 hi.le
    have : c/v ≤ t := le_max_right _ _
    omega
  let P := fun n => 4 ≤ n ∧ B a u n ≤ B c v n
  have ex : ∃ n, P n := ⟨t, le_max_left _ _, suff⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩,
    Nat.find_min' ex (show P t from ⟨le_max_left _ _, suff⟩)⟩

/-- At each shape only the sign at the first crossing is unresolved. -/
theorem single : OMA.R_oeis_a344338_R1.H2 ↔
    ∀ a u c v k : ℕ, 0 < a → 0 < v → v < u → a+u ≤ c → 2 ≤ c+v-(a+u) →
      IsLeast {n : ℕ | 4 ≤ n ∧ B a u n ≤ B c v n} k → B a u k < B c v k := by
  rw [criterion]
  constructor
  · intro test a u c v k ha hv vu sep gap hk
    obtain ⟨hn,h⟩ := hk.1
    refine lt_of_le_of_ne h fun e => ?_
    exact test a u c v k ha hv vu sep gap hn (cutoff (by omega) ha sep e.ge) e
  · intro strict a u c v n ha hv vu sep gap hn _ e
    obtain ⟨k,hk,_⟩ := first (u := u) ha hv sep
    rcases (hk.2 (show n ∈ {j : ℕ | 4 ≤ j ∧ B a u j ≤ B c v j} from ⟨hn,e.le⟩)).eq_or_lt with h|h
    · subst k
      exact (strict a u c v n ha hv vu sep gap hk).ne e
    · exact (crosses ha (by omega) sep hk.1.2 h).ne e

/-- A geometric-series bound from the ratio of neighboring powers.
In particular a collision requires (v+1)*(b-1)^n > v*b^n, b = a+u. -/
theorem geometric {a u c v n : ℕ} (ha : 0 < a) (hu : 0 < u) (sep : a+u ≤ c)
    (eq : B c v n ≤ B a u n) :
    let b := a+u
    v*b^n < (v+1)*(b-1)^n := by
  intro b
  have hb : 1 < b := by unfold b; omega
  have low : v*b^n ≤ B a u n := by
    refine le_trans ?_ eq
    calc
      _ = ∑ _i ∈ range v, b^n := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.pow_le_pow_left (by unfold b; omega : b ≤ c+i) n
  have slide : B a u n * b^n ≤ B (a+1) u n * (b-1)^n := by
    unfold B
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← mul_pow, ← mul_pow]
    apply Nat.pow_le_pow_left
    have h : a+i+1 ≤ b := by unfold b; simp only [mem_range] at hi; omega
    rw [Nat.mul_sub, mul_one]
    exact Nat.le_sub_of_add_le (by nlinarith)
  have change := split a 1 u n
  rw [Nat.add_comm 1 u, split a u 1] at change
  simp only [B, sum_range_one, Nat.add_zero] at change
  have hs : B (a+1) u n < B a u n + b^n := by
    change B a u n + b^n = a^n + B (a+1) u n at change
    rw [change]
    exact Nat.lt_add_of_pos_left (pow_pos ha _)
  have h := lt_of_le_of_lt slide (Nat.mul_lt_mul_of_pos_right hs (pow_pos (by omega) n))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le low
  rw [hd] at h
  have gap := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show b-1 ≤ b by omega) n)
  have gt : v*b^n*b^n < (v*b^n+b^n)*(b-1)^n := by
    simp only [Nat.add_mul] at h ⊢
    omega
  rw [← Nat.succ_mul, Nat.mul_right_comm (v+1) (b^n)] at gt
  exact lt_of_not_ge fun bad => (not_le_of_gt gt) (Nat.mul_le_mul_right _ bad)

/-- If the consecutive-power ratio reaches two at d, it does so at
every smaller positive base and at every higher exponent. -/
lemma ratio {b d k n : ℕ} (hb : 0 < b) (hbd : b ≤ d) (hkn : k ≤ n)
    (h : 2*(d-1)^k ≤ d^k) : 2*(b-1)^n ≤ b^n := by
  have hd : 0 < d := by omega
  have high : 2*(d-1)^n ≤ d^n := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [pow_add, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) r)
  apply le_of_not_gt
  intro bad
  have h1 := Nat.mul_lt_mul_of_pos_right bad (pow_pos hd n)
  have h2 : (b-1)*d ≤ b*(d-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    omega
  have h3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 n)
  rw [mul_pow,mul_pow] at h3
  have h4 := Nat.mul_le_mul_left (b^n) high
  nlinarith only [h1,h3,h4]

theorem lower {a b l r n d k : ℕ} (ha : 0 < a) (ab : a < b) (hl : 2 ≤ l)
    (hr : 2 ≤ r) (eq : B a l n = B b r n) (hkn : k ≤ n)
    (h : 2*(d-1)^k ≤ d^k) : (d+1)^n ≤ B b r n := by
  obtain ⟨u,c,v,hu,hv,sep,_,_,hsub,e⟩ := cancel ha ab hl hr eq
  have g : v*(a+u)^n < (v+1)*(a+u-1)^n := geometric ha hu sep e.ge
  have dc : d < c := by
    by_contra! hcd
    have q := ratio (show 0 < a+u by omega) (sep.trans hcd) hkn h
    have z := Nat.mul_le_mul_left v q
    have h' := Nat.mul_le_mul_right ((a+u-1)^n) (show v+1 ≤ v*2 by omega)
    rw [← Nat.mul_assoc] at z
    omega
  apply le_trans _ hsub
  calc
    _ ≤ c^n := Nat.pow_le_pow_left dc n
    _ = B c 1 n := by simp [B]
    _ ≤ _ := by
      rcases (show 1 ≤ v from hv).eq_or_lt with h|h
      · subst v; exact le_rfl
      · exact (mono (by omega) h n).le

private lemma eighteen {a b l r : ℕ} (ha : 0 < a) (ab : a < b) (hl : 2 ≤ l)
    (hr : 2 ≤ r) (eq : B a l 18 = B b r 18) (small : B b r 18 ≤ 10^27) : False := by
  obtain ⟨u,c,v,_,hv,sep,gap,_,hsub,e⟩ := cancel ha ab hl hr eq
  have hc : c^18 ≤ B c v 18 := by
    calc
      _ = B c 1 18 := by simp [B]
      _ ≤ _ := by
        rcases (show 1 ≤ v from hv).eq_or_lt with h|h
        · subst v; exact le_rfl
        · exact (mono (by omega) h 18).le
  have bound : c < 32 := by
    by_contra! h
    exact (by decide : ¬ (32:ℕ)^18 ≤ 10^27)
      ((Nat.pow_le_pow_left h 18).trans (hc.trans (hsub.trans small)))
  have lim := cutoff (by decide : 0 < 18) ha sep e.ge
  have one : v = 1 := by omega
  have step : a+u ≤ c-1 := by omega
  have prev : B a u 18 ≤ B 0 (a+u) 18 := by rw [split, zero_add]; omega
  have bad := lt_of_le_of_lt (Nat.mul_le_mul_left 19 (hc.trans (e.ge.trans prev)))
    (prefix_bound 18 (a+u) (by decide) (by omega))
  have table : ∀ i : Fin 32, (i.val-1)^19 ≤ 19*i.val^18 := by decide +kernel
  exact (not_le_of_gt bad) ((Nat.pow_le_pow_left step 19).trans (table ⟨c,bound⟩))

/-- All exponents at least 18 below the computational ceiling, independently
of enumeration of representations. -/
theorem tail (n N a l b r : ℕ) (hn : 18 ≤ n) (small : N ≤ 10^27)
    (h : IsRep n N a l) (h' : IsRep n N b r) : l = r := by
  obtain ⟨ha,hl,h⟩ := h
  obtain ⟨hb,hr,h'⟩ := h'
  change N = B a l n at h
  change N = B b r n at h'
  have eq := h.symm.trans h'
  have rule (x y i j : ℕ) (hx : 0 < x) (xy : x < y) (hi : 2 ≤ i)
      (hj : 2 ≤ j) (e : B x i n = B y j n) (hs : B y j n ≤ 10^27) : False := by
    rcases hn.eq_or_lt with hn|hn
    · subst n; exact eighteen hx xy hi hj e hs
    have base : 2*((27:ℕ)-1)^19 ≤ 27^19 := by decide
    have big : 10^27 < (27+1:ℕ)^n :=
      lt_of_lt_of_le (by decide : 10^27 < (27+1:ℕ)^19)
        (Nat.pow_le_pow_right (by decide) (show 19 ≤ n from hn))
    exact (not_le_of_gt big) ((lower hx xy hi hj e hn base).trans hs)
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (rule a b l r ha ab hl hr eq (by omega)).elim
  · subst b
    exact le_antisymm (le_of_not_gt fun h => (mono ha h n).ne eq.symm)
      (le_of_not_gt fun h => (mono ha h n).ne eq)
  · exact (rule b a r l hb ab hr hl eq.symm (by omega)).elim

end PowerCollision
