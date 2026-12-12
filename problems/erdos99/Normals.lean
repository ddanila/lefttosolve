import IndexedNetwork

namespace Erdos99Local.Normals
open Finset HalfTurn Indexed
noncomputable section

def dot (u v : ℂ) := u.re * v.re + u.im * v.im

/-- Two consecutive positive turns of strict support normals force a
positive turn of the three support points. Compare their distances
to the middle supporting line. -/
theorem supported_turn (x y z u v w : ℂ)
    (uv : 0 < det u v) (vw : 0 < det v w)
    (xy : 0 < dot u (x-y)) (xz : 0 < dot u (x-z))
    (yx : 0 < dot v (y-x)) (yz : 0 < dot v (y-z))
    (zx : 0 < dot w (z-x)) (zy : 0 < dot w (z-y)) :
    0 < area x y z := by
  rcases le_total (dot v (y-x)) (dot v (y-z)) with h|h
  · have eq : det u v * area x y z =
        dot u (x-y) * (dot v (y-z) - dot v (y-x)) + dot u (x-z) * dot v (y-x) := by
      simp only [area,det,dot,Complex.sub_re,Complex.sub_im]
      ring
    exact pos_of_mul_pos_right (eq.symm ▸ add_pos_of_nonneg_of_pos
      (mul_nonneg xy.le (sub_nonneg.mpr h)) (mul_pos xz yx)) uv.le
  · have eq : det v w * area x y z =
        dot w (z-y) * (dot v (y-x) - dot v (y-z)) + dot w (z-x) * dot v (y-z) := by
      simp only [area,det,dot,Complex.sub_re,Complex.sub_im]
      ring
    exact pos_of_mul_pos_right (eq.symm ▸ add_pos_of_nonneg_of_pos
      (mul_nonneg zy.le (sub_nonneg.mpr h)) (mul_pos zx yz)) vw.le

def upper (z : ℂ) := 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

theorem flip {z : ℂ} (nz : z ≠ 0) : upper (-z) ↔ ¬ upper z := by
  have h : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact nz (Complex.ext h.1 h.2)
  simp only [upper,Complex.neg_re,Complex.neg_im]
  grind

theorem upper_inj {x y : ℂ} (ux : upper x) (uy : upper y)
    (eq : Complex.normSq x = Complex.normSq y) (re : x.re = y.re) : x = y := by
  have e : x.im^2 = y.im^2 := by
    simp only [Complex.normSq_apply,re] at eq
    nlinarith
  have hx : 0 ≤ x.im := by unfold upper at ux; rcases ux with h|h <;> linarith
  have hy : 0 ≤ y.im := by unfold upper at uy; rcases uy with h|h <;> linarith
  exact Complex.ext re ((sq_eq_sq₀ hx hy).mp e)

theorem upper_det {x y : ℂ} (ux : upper x) (uy : upper y)
    (eq : Complex.normSq x = Complex.normSq y) (re : y.re < x.re) : 0 < det x y := by
  have hx : 0 ≤ x.im := by unfold upper at ux; rcases ux with h|h <;> linarith
  have hy : 0 ≤ y.im := by unfold upper at uy; rcases uy with h|h <;> linarith
  have up : 0 < x.im + y.im := by
    by_contra! bad
    unfold upper at ux uy
    have xp : 0 < x.re := by rcases ux with h|h <;> linarith
    have yp : 0 < y.re := by rcases uy with h|h <;> linarith
    rw [Complex.normSq_apply,Complex.normSq_apply,show x.im = 0 by linarith,
      show y.im = 0 by linarith] at eq
    nlinarith
  have id : 2 * det x y * (x.im + y.im) =
      (x.re - y.re) * ((x.re+y.re)^2 + (x.im+y.im)^2) := by
    rw [Complex.normSq_apply,Complex.normSq_apply] at eq
    unfold det
    linear_combination -(x.re+y.re) * eq
  have good : 0 < 2 * det x y * (x.im + y.im) := by
    rw [id]
    exact mul_pos (sub_pos.mpr re) (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
  exact pos_of_mul_pos_right (pos_of_mul_pos_left good up.le) (by norm_num)

variable {m : ℕ} [NeZero (2*m)]

theorem cyclic (p u : (Fin (2*m)) → ℂ)
    (support : ∀ i j, i ≠ j → 0 < dot (u i) (p i - p j))
    (anti : ∀ i, u (opp i) = -u i)
    (sorted : ∀ i j, i < j → j.val < m → 0 < det (u i) (u j)) :
    ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k) := by
  have pair (i j : (Fin (2*m))) (ij : i < j) (short : j.val < i.val + m) :
      0 < det (u i) (u j) := by
    have a := opposite i
    have b := opposite j
    split at a <;> split at b
    · exact sorted _ _ ij (by omega)
    · have h := sorted (opp j) i (by omega) (by omega)
      rw [anti] at h
      simp only [det, Complex.neg_re,Complex.neg_im] at *
      linarith
    · omega
    · have h := sorted (opp i) (opp j) (by omega) (by omega)
      rw [anti,anti] at h
      simpa [det] using h
  have good (i j k : (Fin (2*m))) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
      (a : 0 < det (u i) (u j)) (b : 0 < det (u j) (u k)) : 0 < area (p i) (p j) (p k) :=
    supported_turn _ _ _ _ _ _ a b (support _ _ ij) (support _ _ ki.symm)
      (support _ _ ij.symm) (support _ _ jk) (support _ _ ki) (support _ _ jk.symm)
  intro i j k ij jk
  have ik := ij.trans jk
  by_cases near : k.val ≤ i.val + m
  · exact good i j k ij.ne jk.ne ik.ne.symm (pair i j ij (by omega)) (pair j k jk (by omega))
  have wrap : 0 < det (u k) (u i) := by
    have hi := opposite i
    split at hi
    · have h := pair (opp i) k (by omega) (by omega)
      rw [anti] at h
      simp only [det,Complex.neg_re,Complex.neg_im] at *
      linarith
    omega
  by_cases close : k.val < j.val + m
  · rw [rotate_area]
    exact good j k i jk.ne ik.ne.symm ij.ne (pair j k jk close) wrap
  rw [rotate_area,rotate_area]
  exact good k i j ik.ne.symm ij.ne jk.ne wrap (pair i j ij (by omega))

variable {T : Type*}

theorem extend (mate : T → T) (inv : ∀ i, mate (mate i) = i)
    (U : T → Prop) (select : ∀ i, U (mate i) ↔ ¬ U i)
    (b : Fin m → T) (inj : Function.Injective b) (hi : ∀ i, U (b i))
    (surj : ∀ t, U t → ∃ i, b i = t) :
    ∃ e : (Fin (2*m)) ≃ T, (∀ i, e (opp i) = mate (e i)) ∧
      ∀ (i : (Fin (2*m))) (h : i.val < m), e i = b ⟨i.val,h⟩ := by
  let f := fun i : (Fin (2*m)) => if h : i.val < m then b ⟨i.val,h⟩ else mate (b ⟨i.val-m,by omega⟩)
  have low (i : (Fin (2*m))) (h : i.val < m) : f i = b ⟨i.val,h⟩ := by simp [f,h]
  have high (i : (Fin (2*m))) (h : ¬ i.val < m) : f i = mate (b ⟨i.val-m,by omega⟩) := by simp [f,h]
  have swap (i : (Fin (2*m))) : f (opp i) = mate (f i) := by
    have e := opposite i
    split at e
    · rw [high _ (by omega),low i (by omega)]
      congr 2
      exact Fin.ext (by simp; omega)
    · rw [low _ (by omega),high i (by omega),inv]
      exact congrArg b (Fin.ext e)
  have cut (i : (Fin (2*m))) : U (f i) ↔ i.val < m := by
    by_cases h : i.val < m
    · simp [low i h,hi,h]
    · simp [high i h,select,hi,h]
  have one : Function.Injective f := by
    intro i j e
    have h : i.val < m ↔ j.val < m := by rw [← cut,← cut,e]
    by_cases li : i.val < m
    · rw [low i li,low j (h.mp li)] at e
      exact Fin.ext (congrArg (@Fin.val m) (inj e))
    rw [high i li,high j (mt h.mpr li)] at e
    have same := congrArg Fin.val (inj (Function.LeftInverse.injective inv e))
    simp only at same
    omega
  have onto : Function.Surjective f := by
    have lift (t) (ht : U t) : ∃ i, f i = t := by
      obtain ⟨i,rfl⟩ := surj t ht
      exact ⟨⟨i.val,by omega⟩,low _ i.isLt⟩
    intro t
    by_cases h : U t
    · exact lift t h
    obtain ⟨i,e⟩ := lift (mate t) ((select _).mpr h)
    exact ⟨opp i,by rw [swap,e,inv]⟩
  exact ⟨Equiv.ofBijective f ⟨one,onto⟩,swap,low⟩

/-- Order a finite antipodally paired family by the real parts of its
upper normals, then append the partners in the same order. -/
theorem enumerate [Fintype T] [Nonempty T] (mate : T → T) (inv : ∀ i, mate (mate i) = i)
    (p u : T → ℂ) (nz : ∀ i, u i ≠ 0) (anti : ∀ i, u (mate i) = -u i)
    (length : ∀ i j, Complex.normSq (u i) = Complex.normSq (u j))
    (support : ∀ i j, i ≠ j → 0 < dot (u i) (p i - p j)) :
    ∃ (n : ℕ) (_ : NeZero (2*n)) (e : Fin (2*n) ≃ T),
      (∀ i, e (opp i) = mate (e i)) ∧
      ∀ i j k, i < j → j < k → 0 < area (p (e i)) (p (e j)) (p (e k)) := by
  classical
  let U := fun t => upper (u t)
  have select (i) : U (mate i) ↔ ¬ U i := by unfold U; rw [anti,flip (nz i)]
  let s := univ.filter U
  let key := fun i => -(u i).re
  let B := s.image key
  have unique (i j) (hi : U i) (hj : U j) (h : key i = key j) : i = j := by
    have e := upper_inj hi hj (length i j) (neg_injective h)
    by_contra ne
    have x := support i j ne
    have y := support j i (Ne.symm ne)
    rw [e] at x
    simp only [dot,Complex.sub_re,Complex.sub_im] at x y
    linarith
  have ne : B.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty T)
    have h : ∃ t, U t := by
      by_cases good : U i
      · exact ⟨i,good⟩
      exact ⟨mate i,(select i).mpr good⟩
    obtain ⟨t,ht⟩ := h
    exact ⟨key t,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩⟩
  have hn := card_pos.mpr ne
  let inst : NeZero (2*B.card) := ⟨by omega⟩
  let k := B.orderEmbOfFin rfl
  have pick (i : Fin B.card) : ∃ t, U t ∧ key t = k i := by
    obtain ⟨t,h,e⟩ := mem_image.mp (B.orderEmbOfFin_mem rfl i)
    exact ⟨t,(mem_filter.mp h).2,e⟩
  choose b hb hkey using pick
  have inj : Function.Injective b := by
    intro i j h
    exact k.injective (by rw [← hkey,← hkey,h])
  have surj (t) (ht : U t) : ∃ i, b i = t := by
    have mem : key t ∈ Set.range k := by
      unfold k
      rw [range_orderEmbOfFin]
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem
    exact ⟨i,unique _ _ (hb i) ht ((hkey i).trans hi)⟩
  obtain ⟨e,em,lo⟩ := extend mate inv U select b inj hb surj
  refine ⟨B.card,inst,e,em,cyclic (p ∘ e) (u ∘ e)
    (fun i j ne => support _ _ (e.injective.ne ne)) ?_ ?_⟩
  · intro i
    simp [em,anti]
  · intro i j ij jm
    have im : i.val < B.card := by omega
    simp only [Function.comp_apply,lo i im,lo j jm]
    apply upper_det (hb _) (hb _) (length _ _)
    apply neg_lt_neg_iff.mp
    change key (b _) < key (b _)
    rw [hkey,hkey]
    exact k.strictMono ij

theorem diam_order [Fintype T] [Nonempty T] (mate : T → T) (inv : ∀ i, mate (mate i) = i)
    (p : T → ℂ) (inj : Function.Injective p)
    (D : ℝ) (pos : 0 < D) (diam : ∀ i, dist (p i) (p (mate i)) = D)
    (bound : ∀ i j, dist (p i) (p j) ≤ D) :
    ∃ (n : ℕ) (_ : NeZero (2*n)) (e : Fin (2*n) ≃ T),
      (∀ i, e (opp i) = mate (e i)) ∧
      ∀ i j k, i < j → j < k → 0 < area (p (e i)) (p (e j)) (p (e k)) := by
  let u := fun i => p i - p (mate i)
  have size (i) : Complex.normSq (u i) = D^2 := by
    rw [Complex.normSq_eq_norm_sq,← diam i,dist_eq_norm]
  have nz (i) : u i ≠ 0 := by
    intro h
    have e := size i
    rw [h,Complex.normSq_zero] at e
    nlinarith
  refine enumerate mate inv p u nz (fun i => by simp [u,inv]) (fun i j => by rw [size,size]) ?_
  intro i j ne
  have far := Complex.normSq_pos.mpr (sub_ne_zero.mpr (inj.ne ne))
  have small : Complex.normSq (u i - (p i-p j)) ≤ D^2 := by
    rw [show u i - (p i-p j) = p j-p (mate i) by unfold u; ring,
      Complex.normSq_eq_norm_sq,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (bound _ _) _
  rw [Complex.normSq_sub,size,Complex.mul_re,Complex.conj_re,Complex.conj_im] at small
  unfold dot
  linarith

#print axioms diam_order
end
end Erdos99Local.Normals
