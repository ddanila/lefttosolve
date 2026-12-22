import ModularReturn

/-! A polynomial giving the reduced numerators must admit a cyclic walk
at every prime where it has a root. -/
namespace ResiduePath263
open Filter Topology Polynomial Joint263 ReducedSeries263 HistoryDecode263 ModularReturn263

def walk {p : ℕ} (a : ℕ → ZMod p) :=
  ∃ z c : ℕ → ZMod p, z p = z 0 ∧ z 0 ≠ 0 ∧
    ∀ j < p, c j*a j = z j+a (j+1) ∧ c j*z j = z (j+1)

def word (P : ℤ[X]) (p : ℕ) (t : ℤ) (j : ℕ) : ZMod p :=
  (P.eval (t+(j:ℤ)) : ℤ)

variable {b u v g U : ℕ → ℕ}

theorem cycle (h : Orbit b u v g U) {p : ℕ} (pr : p.Prime) (a : ℕ → ZMod p)
    (root : a 0 = 0) (repeat0 : a p = a 0) (repeat1 : a (p+1) = a 1)
    (m : ℕ) (clean : ∀ j ≤ p, g (m+j) = 1)
    (align : ∀ j, (u (m+j) : ZMod p) = a j) : walk a := by
  let z (j : ℕ) : ZMod p := v (m+j)
  let c (j : ℕ) : ZMod p := b (m+j)
  have step (j : ℕ) (hj : j ≤ p) : c j*a j = z j+a (j+1) ∧ c j*z j = z (j+1) := by
    obtain ⟨_,x,y⟩ := h.move (m+j)
    rw [clean j hj,one_mul] at x y
    rw [add_assoc] at x y
    unfold c z
    rw [← align,← align]
    exact ⟨by rw [← Nat.cast_mul,← Nat.cast_add,x],by rw [← Nat.cast_mul,y]⟩
  refine ⟨z,c,?_,?_,fun j hj => step j hj.le⟩
  · have x := (step 0 (Nat.zero_le _)).1
    have y := (step p le_rfl).1
    rw [root,mul_zero] at x
    rw [repeat0,root,mul_zero,repeat1] at y
    exact add_right_cancel (y.symm.trans x)
  intro bad
  have du := (ZMod.natCast_eq_zero_iff _ _).mp ((align 0).trans root)
  have dv := (ZMod.natCast_eq_zero_iff (v (m+0)) p).mp bad
  have e := Nat.dvd_gcd du dv
  rw [(h.data _).1.gcd_eq_one] at e
  exact pr.not_dvd_one e

theorem translate (P : ℤ[X]) {p : ℕ} {s t : ℤ} (d : (p:ℤ) ∣ s-t) (j : ℕ) :
    word P p s j = word P p t j := by
  apply Eq.symm
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  exact (show (p:ℤ) ∣ s+j-(t+j) by simpa using d).trans (sub_dvd_eval_sub _ _ P)

theorem necessary (h : Orbit b u v g U) (P : ℤ[X])
    (eq : ∀ᶠ i in atTop, (u i:ℤ) = P.eval (i:ℤ))
    {p : ℕ} (pr : p.Prime) (t : ℤ) (rt : word P p t 0 = 0) :
    walk (word P p t) := by
  have slow := ModularReturn263.monotone h.escape P eq
  have clean := ModularReturn263.stable h (slow.mono (by intro i hi; omega))
  obtain ⟨N,ok⟩ := eventually_atTop.1 (eq.and clean)
  obtain ⟨m,hm,d⟩ := residue p N pr.pos t
  have periodic (j : ℕ) : word P p t (p+j) = word P p t j := by
    have l := translate P (p := p) (s := t+p) (t := t) (by simp) j
    simpa only [word,Nat.cast_add,add_assoc] using l
  refine cycle h pr _ rt (by simpa using periodic 0) (periodic 1) m
    (fun j _ => (ok (m+j) (by omega)).2) ?_
  intro j
  rw [← translate P d j]
  unfold word
  rw [← Nat.cast_add,← (ok (m+j) (by omega)).1,Int.cast_natCast]

theorem obstruction (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (P : ℤ[X]) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval (i:ℤ))
    {p : ℕ} (pr : p.Prime) (t : ℤ) (rt : word P p t 0 = 0)
    (bad : ¬ walk (word P p t)) : Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨a,d,f,A',o⟩ := Joint263.necessary b hb lim rat
  apply bad
  refine ResiduePath263.necessary o P ?_ pr t rt
  filter_upwards [decoded hb lim o,eq] with i hi e
  rwa [← hi.1]

theorem three (a : ℕ → ZMod 3) (z : a 0 = 0) (one : a 1 = 1)
    (two : a 2 = 1) (last : a 3 = 0) : ¬ walk a := by
  rintro ⟨v,c,eq,_,step⟩
  have x := (step 0 (by decide)).1
  obtain ⟨y,w⟩ := step 2 (by decide)
  rw [z,mul_zero,one] at x
  rw [two,mul_one,last,add_zero] at y
  rw [y,eq] at w
  have test : ∀ a : ZMod 3, 0 ≠ a*a+1 := by decide
  exact test (v 2) (by rw [w]; exact x)

theorem shifted (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (P : ℤ[X]) (s : ℤ) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval ((i:ℤ)+s))
    {p : ℕ} (pr : p.Prime) (t : ℤ) (rt : word P p t 0 = 0)
    (bad : ¬ walk (word P p t)) : Irrational (∑' i, (1:ℝ)/b i) := by
  let Q := P.comp (X+C s)
  have e : ∀ᶠ i in atTop, (num b i:ℤ) = Q.eval (i:ℤ) := by
    simpa [Q,eval_comp] using eq
  have same : word Q p (t-s) = word P p t := by
    funext j
    simp only [word,Q,eval_comp,eval_add,eval_X,eval_C]
    rw [show t-s+j+s = t+(j:ℤ) by ring]
  exact obstruction hb lim Q e pr (t-s) (by rwa [same]) (by rwa [same])

theorem quadratic (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (s : ℤ) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = ((i:ℤ)+s)^2+(i+s)+1) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  let P : ℤ[X] := X^2+X+1
  have e : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval ((i:ℤ)+s) := by
    simpa [P] using eq
  have vals : word P 3 1 0 = 0 ∧ word P 3 1 1 = 1 ∧ word P 3 1 2 = 1 ∧ word P 3 1 3 = 0 := by
    simp only [word,P,eval_add,eval_one,eval_pow,eval_X]
    decide
  exact shifted hb lim P s e (by decide : Nat.Prime 3) 1 vals.1
    (three _ vals.1 vals.2.1 vals.2.2.1 vals.2.2.2)

/- Four steps already contradict the recurrence. The individual
square test at the zero alone would allow a square of six modulo 11. -/
set_option maxRecDepth 4096 in
theorem eleven (a : ℕ → ZMod 11) (h1 : a 1 = 8) (h2 : a 2 = 7)
    (h3 : a 3 = 8) (h4 : a 4 = 0) (h5 : a 5 = 5)
    (v c : ℕ → ZMod 11)
    (steps : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → c j*a j = v j + a (j+1) ∧ c j*v j = v (j+1)) :
    False := by
  obtain ⟨x,x'⟩ := steps 1 (by decide) (by decide)
  obtain ⟨y,y'⟩ := steps 2 (by decide) (by decide)
  obtain ⟨z,z'⟩ := steps 3 (by decide) (by decide)
  have w := (steps 4 (by decide) (by decide)).1
  rw [h1,h2] at x
  rw [h2,h3] at y
  rw [h3,h4,add_zero] at z
  rw [h4,h5,mul_zero] at w
  have inv : (8:ZMod 11)*7 = 1 := by decide
  have recover (b d i j : ZMod 11) (e : b*i = d) (ij : i*j = 1) : b = d*j := by
    rw [← e,mul_assoc,ij,mul_one]
  rw [recover _ _ _ _ x inv] at x'
  rw [recover _ _ _ _ y (by rw [mul_comm]; exact inv : (7:ZMod 11)*8 = 1)] at y'
  rw [recover _ _ _ _ z inv] at z'
  have test : ∀ r : ZMod 11,
      let s := (r+7)*7*r
      let t := (s+8)*8*s
      0 ≠ t*7*t+5 := by
    intro r
    fin_cases r <;> decide
  apply test (v 1)
  rw [x',y',z']
  exact w

theorem minusOne (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (s : ℤ) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = ((i:ℤ)+s)^2+(i+s)-1) : Irrational (∑' i, (1:ℝ)/b i) := by
  let P : ℤ[X] := X^2+X-1
  have e : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval ((i:ℤ)+s) := by
    simpa [P] using eq
  let a := word P 11 3
  have vals : a 0 = 0 ∧ a 1 = 8 ∧ a 2 = 7 ∧ a 3 = 8 ∧ a 4 = 0 ∧ a 5 = 5 := by
    simp only [a,word,P,eval_sub,eval_add,eval_one,eval_pow,eval_X]
    decide
  obtain ⟨rt,h1,h2,h3,h4,h5⟩ := vals
  refine shifted hb lim P s e (by decide : Nat.Prime 11) 3 rt ?_
  rintro ⟨v,c,_,_,steps⟩
  exact eleven a h1 h2 h3 h4 h5 v c (fun j _ hj => steps j (by omega))

#print axioms shifted
#print axioms eleven
#print axioms minusOne
#print axioms cycle
#print axioms translate
#print axioms necessary
#print axioms obstruction
#print axioms three
#print axioms quadratic
end ResiduePath263
