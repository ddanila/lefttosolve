import Mathlib

namespace RectangleRun
open Finset

/-- Distinct positive lattice steps with bounded total displacements. -/
theorem packing {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → ℕ)
    (pa : ∀ i ∈ s, 0 < a i) (pb : ∀ i ∈ s, 0 < b i)
    (inj : Set.InjOn (fun i => (a i,b i)) s) :
    s.card ^ 3 ≤ 32 * (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
  by_cases z : s.card = 0
  · simp [z]
  let t := s.card
  have ht : 0 < t := Nat.pos_of_ne_zero z
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  have large (f : ι → ℕ) (pf : ∀ i ∈ s, 0 < f i) :
      4 * (s.filter fun i => 4 * (∑ j ∈ s, f j) / t < f i).card ≤ t := by
    let F := ∑ j ∈ s, f j
    let u := s.filter fun i => 4 * F / t < f i
    have pos : 0 < F := sum_pos pf (card_pos.mp ht)
    have h : u.card * (4 * F) ≤ t * F := calc
      _ = ∑ _i ∈ u, 4 * F := by simp
      _ ≤ ∑ i ∈ u, t * f i := by
        apply sum_le_sum
        intro i hi
        exact (Nat.div_lt_iff_lt_mul ht |>.mp (mem_filter.mp hi).2).le.trans_eq (mul_comm _ _)
      _ ≤ t * F := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    apply Nat.le_of_mul_le_mul_right _ pos
    convert h using 1
    ring
  let u := s.filter fun i => 4 * A / t < a i
  let v := s.filter fun i => 4 * B / t < b i
  let w := s \ (u ∪ v)
  have sub : w ⊆ s := sdiff_subset
  have counts : t ≤ 2*w.card := by
    have hu : 4*u.card ≤ t := large a pa
    have hv : 4*v.card ≤ t := large b pb
    have h : t ≤ w.card + (u ∪ v).card := card_le_card_sdiff_add_card
    have := card_union_le u v
    omega
  have bound : w.card ≤ (4*A/t)*(4*B/t) := by
    rw [← card_image_of_injOn (inj.mono (show (w : Set ι) ⊆ s from sub))]
    have h : w.image (fun i => (a i,b i)) ⊆ Icc 1 (4*A/t) ×ˢ Icc 1 (4*B/t) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      have hs := sub hi
      have hn := (mem_sdiff.mp hi).2
      simp only [u,v,mem_union,mem_filter,hs,true_and,not_or,not_lt] at hn
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨pa i hs,hn.1⟩,mem_Icc.mpr ⟨pb i hs,hn.2⟩⟩
    simpa using card_le_card h
  change t^3 ≤ 32*A*B
  calc
    _ ≤ 2*((4*A/t)*(4*B/t))*t^2 := by rw [show t^3=t*t^2 by ring]; gcongr; omega
    _ = 2*((4*A/t)*t)*((4*B/t)*t) := by ring
    _ ≤ 2*(4*A)*(4*B) := by exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)
    _ = _ := by ring

/-- If consecutive areas increase by one and the side sum decreases,
the shorter side must grow and the longer side must shrink. -/
lemma move {x y u v : ℕ} (xy : x ≤ y) (_uv : u ≤ v)
    (area : u*v = x*y+1) (drop : u+v < x+y) : x < u ∧ v < y := by
  by_contra! h
  have le : u ≤ x := by omega
  zify at le xy area drop
  have up : (0 : ℤ) ≤ u := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (le.trans xy))]

/-- At most (32K)^(1/3) moves while the shorter side stays in [D,2D]
and the starting area is at most K. -/
theorem band (x y : ℕ → ℕ) (D K n : ℕ)
    (lo : D ≤ x 0) (hi : x n ≤ 2*D) (start : x 0 * y 0 ≤ K)
    (order : ∀ i ≤ n, x i ≤ y i)
    (areas : ∀ i < n, x (i+1)*y (i+1) = x i*y i+1)
    (drops : ∀ i < n, x (i+1)+y (i+1) < x i+y i) :
    n^3 ≤ 32*K := by
  let a := fun i => x (i+1) - x i
  let b := fun i => y i - y (i+1)
  have mv (i) (hi : i < n) := move (order i hi.le) (order (i+1) hi) (areas i hi) (drops i hi)
  have sep (i j : ℕ) (lt : i < j) (hj : j ≤ n) : x i < x j ∧ y j < y i := by
    change i+1 ≤ j at lt
    induction j, lt using Nat.le_induction with
    | base => exact mv i hj
    | succ j _ ih =>
      have h := ih (by omega)
      have g := mv j hj
      exact ⟨h.1.trans g.1,g.2.trans h.2⟩
  have eq (i) (hi : i < n) : a i*y i = b i*x (i+1)+1 := by
    have ax : a i + x i = x (i+1) := Nat.sub_add_cancel (mv i hi).1.le
    have by' : b i + y (i+1) = y i := Nat.sub_add_cancel (mv i hi).2.le
    nlinarith [areas i hi, congrArg (· * y i) ax, congrArg (· * x (i+1)) by']
  have diff (i j) (lt : i < j) (hj : j < n) (ha : a i = a j) (hb : b i = b j) : False := by
    have h := eq i (by omega)
    rw [ha,hb] at h
    have l := Nat.mul_lt_mul_of_pos_left (sep i j lt hj.le).2
      (show 0 < a j from Nat.sub_pos_of_lt (mv j hj).1)
    have r := Nat.mul_le_mul_left (b j) (sep (i+1) (j+1) (by omega) hj).1.le
    have := eq j hj
    omega
  have inj : Set.InjOn (fun i => (a i,b i)) (range n : Finset ℕ) := by
    intro i hi j hj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    rcases lt_trichotomy i j with l|e|g
    · exact (diff i j l (mem_range.mp hj) ha hb).elim
    · exact e
    · exact (diff j i g (mem_range.mp hi) ha.symm hb.symm).elim
  have h := packing (range n) a b
    (fun i hi => Nat.sub_pos_of_lt (mv i (mem_range.mp hi)).1)
    (fun i hi => Nat.sub_pos_of_lt (mv i (mem_range.mp hi)).2) inj
  rw [card_range] at h
  have tel (m) (hm : m ≤ n) :
      (∑ i ∈ range m, a i) + x 0 = x m ∧ (∑ i ∈ range m, b i) + y m = y 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := ih (by omega)
      have facts := mv m hm
      rw [sum_range_succ,sum_range_succ]
      unfold a b at *
      omega
  have := tel n le_rfl
  calc
    _ ≤ _ := h
    _ ≤ 32*x 0*y 0 := by gcongr <;> omega
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ start

/-- Same definition as the upstream statement. -/
noncomputable def semi (m : ℕ) : ℕ :=
  sInf {s | ∃ d ∈ Nat.divisors m, s = d + m / d}

lemma sides (m : ℕ) (hm : 0 < m) :
    ∃ x y : ℕ, x ≤ y ∧ x*y=m ∧ x+y=semi m := by
  have hh : {s | ∃ d ∈ Nat.divisors m, s = d + m / d}.Nonempty :=
    ⟨_,1,Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩,rfl⟩
  obtain ⟨d,hd,he⟩ := Nat.sInf_mem hh
  have eq : d*(m/d)=m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  change semi m = d + m/d at he
  rcases le_total d (m/d) with h|h
  · exact ⟨_,_,h,eq,he.symm⟩
  · exact ⟨_,_,h,(mul_comm _ _).trans eq,(add_comm _ _).trans he.symm⟩

/-- Each block of B drops more than doubles the shorter side.
So a run ending at area K has fewer than L*B drops if 4^L > K. -/
theorem run_bound {k n B L : ℕ} (hk : 0 < k)
    (drops : ∀ i < n, semi (k+(i+1)) < semi (k+i))
    (cube : 32 * (k+n) < B^3) (power : k+n < 4^L) : n < L*B := by
  choose x y ord prod sm using fun i : ℕ => sides (k+i) (by omega)
  have lower (j : ℕ) (hj : j*B ≤ n) : 2^j ≤ x (j*B) := by
    induction j with
    | zero =>
      simp only [pow_zero, zero_mul]
      have h := prod 0
      by_contra! h0
      rw [show x 0 = 0 by omega,zero_mul] at h
      omega
    | succ j ih =>
      rw [Nat.succ_mul] at hj ⊢
      have hh := ih (by omega)
      have dbl : 2*x (j*B) < x (j*B+B) := by
        by_contra! fail
        apply cube.not_ge
        apply band (fun i => x (j*B+i)) (fun i => y (j*B+i)) (x (j*B))
        · simp
        · exact fail
        · rw [prod]; omega
        · exact fun i _ => ord _
        · intro i _
          rw [prod,prod]; omega
        · intro i hi
          rw [sm,sm,← Nat.add_assoc (j*B) i 1]
          exact drops _ (by omega)
      rw [pow_succ]
      omega
  by_contra! hn
  specialize lower L hn
  have h := Nat.mul_le_mul lower (lower.trans (ord _))
  rw [prod,← pow_two,← pow_mul,mul_comm L, pow_mul] at h
  norm_num at h
  omega

#print axioms run_bound
end RectangleRun
