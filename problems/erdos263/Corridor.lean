import Merger

/-! Local square-class rigidity on intervals of bounded upward jumps. -/
namespace Corridor263
open Filter Topology Finset Joint263 ZMod

lemma liftCRT {a b m n : ℕ} (cp : m.Coprime n) (mp : 0 < m) (np : 0 < n)
    (ca : a.Coprime m) (cb : b.Coprime n) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ a [MOD m] ∧ p ≡ b [MOD n] := by
  obtain ⟨x,l,r⟩ := Nat.chineseRemainder cp a b
  have cop {t c : ℕ} (e : x ≡ c [MOD t]) (hc : c.Coprime t) : x.Coprime t := by
    apply Nat.coprime_of_dvd
    intro k pk kx kt
    exact pk.not_dvd_one (hc ▸ Nat.dvd_gcd ((e.dvd_iff kt).mp kx) kt)
  obtain ⟨p,hp,pr,e⟩ := frequently_atTop.mp (Nat.frequently_atTop_prime_and_modEq
    (Nat.mul_pos mp np).ne' ((cop l ca).mul_right (cop r cb))) (N+1)
  exact ⟨p,hp,pr,(e.of_dvd (dvd_mul_right _ _)).trans l,(e.of_dvd (dvd_mul_left _ _)).trans r⟩

lemma freshCore {n : ℕ} (sf : Squarefree n) (big : 1 < n) (N : ℕ) :
    ∃ p > N, p.Prime ∧ jacobiSym n p = -1 := by
  have flip {p m : ℕ} (pm : p % 4 = 1) (odd : Odd m) (e : p ≡ 1 [MOD m]) :
      jacobiSym m p = 1 := by
    have z := Int.natCast_modEq_iff.mpr e
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd pm,jacobiSym.mod_left' z]
    simp
  by_cases even : 2 ∣ n
  · obtain ⟨m,hm⟩ := even
    subst n
    have c := Nat.coprime_of_squarefree_mul sf
    have odd : Odd m := Nat.odd_iff.mpr (by
      have := Nat.prime_two.coprime_iff_not_dvd.mp c; omega)
    obtain ⟨p,hp,pr,l,r⟩ := liftCRT (show Nat.Coprime 8 m from c.pow_left 3)
      (by decide) (by omega) (by decide : Nat.Coprime 5 8) (Nat.coprime_one_left m) N
    change p % 8 = 5 % 8 at l
    refine ⟨p,hp,pr,?_⟩
    rw [Nat.cast_mul,jacobiSym.mul_left,flip (by omega) odd r,Nat.cast_ofNat,
      jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  obtain ⟨q,pr,m,hm⟩ := Nat.exists_prime_and_dvd big.ne'
  subst n
  have qm := Nat.coprime_of_squarefree_mul sf
  have odd : Odd (q*m) := Nat.odd_iff.mpr (by omega)
  obtain ⟨oq,om⟩ := Nat.odd_mul.mp odd
  have ne : q ≠ 2 := by have := Nat.odd_iff.mp oq; omega
  let : Fact q.Prime := ⟨pr⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rwa [ringChar_zmod_n])
  have ca : a.val.Coprime q := (pr.coprime_iff_not_dvd.mpr fun d => by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr d
    rw [ZMod.natCast_zmod_val] at e
    exact ha ⟨0,by simp [e]⟩).symm
  have qt : q.Coprime 2 := (Nat.coprime_primes pr Nat.prime_two).mpr ne
  obtain ⟨p,hp,pp,l,r⟩ := liftCRT (qm.mul_right (qt.pow_right 2)) pr.pos
    (Nat.mul_pos (Nat.pos_of_mul_pos_left (show 0 < q*m by omega)) (by decide)) ca
    (Nat.coprime_one_left _) N
  have pm : p % 4 = 1 := r.of_dvd (show 4 ∣ m*2^2 from dvd_mul_left _ _)
  have test : jacobiSym p q = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr l,ZMod.natCast_zmod_val]
    exact ha
  refine ⟨p,hp,pp,?_⟩
  rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.quadratic_reciprocity_one_mod_four' oq pm,
    test,flip pm om (r.of_dvd (dvd_mul_right _ _)),mul_one]

theorem fresh (n N : ℕ) (ns : ¬ IsSquare n) :
    ∃ p > N, p.Prime ∧ ¬ IsSquare (n : ZMod p) := by
  obtain ⟨a,b,ap,bp,e,sf⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < n by by_contra! h; exact ns ⟨0,by omega⟩)
  have big : 1 < a := by
    by_contra! h
    exact ns ⟨b,by rw [← e,show a=1 by omega,mul_one,sq]⟩
  obtain ⟨p,hp,pr,test⟩ := freshCore sf big (N+b)
  have cop : b.Coprime p := (pr.coprime_iff_not_dvd.mpr
    (fun d => by have := Nat.le_of_dvd bp d; omega)).symm
  have c : (b:ℤ).gcd p = 1 := by simpa [Int.gcd] using (show b.gcd p = 1 from cop)
  have t : jacobiSym n p = -1 := by
    rw [← e,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.sq_one' c,one_mul,test]
  exact ⟨p,by omega,pr,by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one t⟩

/-- The modulus can avoid any prescribed earlier factors. -/
def Supply (A : ℕ → Prop) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ P : ℕ, 0 < P ∧ B.Coprime P ∧ ∀ y, P ∣ y → A y

lemma viaPrime {A : ℕ → Prop}
    (h : ∀ B : ℕ, ∃ p > B, Nat.Prime p ∧ ∀ y, p ∣ y → A y) : Supply A := by
  intro B bp
  obtain ⟨p,hp,pr,e⟩ := h B
  exact ⟨p,pr.pos,(pr.coprime_iff_not_dvd.mpr
    (fun d => hp.not_ge (Nat.le_of_dvd bp d))).symm,e⟩

lemma both {A C : ℕ → Prop} (a : Supply A) (c : Supply C) :
    Supply (fun y => A y ∧ C y) := by
  intro B bp
  obtain ⟨p,hp,pc,f⟩ := a B bp
  obtain ⟨q,hq,qc,g⟩ := c B bp
  exact ⟨p*q,Nat.mul_pos hp hq,pc.mul_right qc,fun y d =>
    ⟨f y ((dvd_mul_right _ _).trans d),g y ((dvd_mul_left _ _).trans d)⟩⟩

theorem finite {ι : Type*} (S : Finset ι) (A : ι → ℕ → Prop)
    (test : ∀ i ∈ S, Supply (A i)) : Supply (fun y => ∀ i ∈ S, A i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun B _ => ⟨1,by decide,Nat.coprime_one_right _,by simp⟩
  | @insert i S out ih =>
    have t := both (test i (by simp)) (ih (fun j hj => test j (by simp [hj])))
    simpa only [Finset.forall_mem_insert] using t

theorem place {A : ℕ → Prop} (supply : Supply A) (H : ℕ) :
    ∃ C : ℕ, ∀ x : ℕ, ∃ T ≥ x, T < x+C ∧ ∀ y, T < y → y ≤ T+H → A y := by
  suffices ∃ P a : ℕ, 0 < P ∧ ∀ t, P ∣ t+a → ∀ y, t < y → y ≤ t+H → A y by
    obtain ⟨P,a,hp,e⟩ := this
    refine ⟨P+1,fun x => ⟨x+(P-(x+a)%P),by omega,by omega,e _ ?_⟩⟩
    rw [show x+(P-(x+a)%P)+a = P + (x+a-(x+a)%P) by
      have := Nat.mod_lt (x+a) hp; have := Nat.mod_le (x+a) P; omega]
    exact dvd_add (dvd_refl _) (by exact ⟨(x+a)/P,by have := Nat.div_add_mod (x+a) P; omega⟩)
  induction H with
  | zero => exact ⟨1,0,by decide,by intros; omega⟩
  | succ H ih =>
    obtain ⟨P,a,hp,e⟩ := ih
    obtain ⟨q,hq,cp,f⟩ := supply P hp
    obtain ⟨b,l,r⟩ := Nat.chineseRemainder cp a (H+1)
    refine ⟨P*q,b,Nat.mul_pos hp hq,?_⟩
    intro t div y lo hi
    by_cases last : y=t+(H+1)
    · subst y
      exact f _ (((r.add_left t).dvd_iff (dvd_refl _)).mp ((dvd_mul_left _ _).trans div))
    exact e t (((l.add_left t).dvd_iff (dvd_refl _)).mp ((dvd_mul_right _ _).trans div))
      y lo (by omega)

def Local (J H y : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ J → ∀ e z : ℤ, -(H:ℤ) ≤ e → e ≤ J → e ≠ 0 →
    e ≡ z^2*d [ZMOD y] → 0 < e ∧ IsSquare (d*e.toNat)

theorem localSupply (J H : ℕ) : Supply (Local J H) := by
  have neg : Supply (fun y => ∀ n : ℕ, 0 < n → n ≤ J*H →
      ∀ z : ℤ, ¬ -(n:ℤ) ≡ z^2 [ZMOD y]) := by
    apply viaPrime
    intro B
    obtain ⟨p,hp,pr,t⟩ := Nonresidue263.negative (J*H) B
    refine ⟨p,hp,pr,?_⟩
    intro y div n hn le z eq
    have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (eq.of_dvd (by exact_mod_cast div))
    rw [Int.cast_neg,Int.cast_natCast,Int.cast_pow,sq] at e
    exact t n hn le ⟨_,e⟩
  have pos := finite (range (J*J+1))
    (fun n y => ∀ z : ℤ, (n:ℤ) ≡ z^2 [ZMOD y] → IsSquare n) (by
      intro n _
      apply viaPrime
      intro B
      by_cases good : IsSquare n
      · obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (B+1)
        exact ⟨p,hp,pr,fun _ _ _ _ => good⟩
      obtain ⟨p,hp,pr,t⟩ := fresh n B good
      refine ⟨p,hp,pr,?_⟩
      intro y div z eq
      have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (eq.of_dvd (by exact_mod_cast div))
      rw [Int.cast_natCast,Int.cast_pow,sq] at e
      exact (t ⟨_,e⟩).elim)
  intro B bp
  obtain ⟨P,hp,cp,w⟩ := both neg pos B bp
  refine ⟨P,hp,cp,?_⟩
  intro y div d dp dj e z lo hi nz eq
  have s := eq.mul_left (d:ℤ)
  rw [show (d:ℤ)*(z^2*d)=(d*z)^2 by ring] at s
  by_cases en : e < 0
  · have t := (w y div).1 (d*(-e).toNat) (Nat.mul_pos dp (by omega)) (Nat.mul_le_mul dj (by omega)) (d*z)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega),mul_neg,neg_neg] at t
    exact (t s).elim
  refine ⟨by omega,(w y div).2 (d*e.toNat) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.mul_le_mul dj (by omega)))) (d*z) ?_⟩
  rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
  exact s

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem corridor {A : ℕ → Prop} (extra : Supply A) (J R : ℕ) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, u m+C ≤ u n →
      (∀ j, m ≤ j → j < n → u (j+1) ≤ u j+J) →
      ∃ i ≥ m, i+R+1 ≤ n ∧ ∀ j, i ≤ j → j ≤ i+R →
        g j = 1 ∧ u j < u (j+1) ∧ A (u (j+1)) ∧
        (j < i+R → IsSquare ((u (j+1)-u j)*(u (j+2)-u (j+1)))) := by
  let H := (R+2)*J
  obtain ⟨C,placeAt⟩ := place (both (localSupply J H) extra) H
  obtain ⟨N,hn⟩ := eventually_atTop.1
    ((h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num))).and
      (h.escape.eventually (eventually_gt_atTop (2*H+1))))
  refine ⟨C+H,eventually_atTop.2 ⟨N,?_⟩⟩
  intro m nm n mn gain cap
  obtain ⟨t,mt,lt,test⟩ := placeAt (u m)
  have big : 2*H+1 < u m := (hn m nm).2
  let P (k : ℕ) := m ≤ k ∧ u k ≤ t
  classical
  let i := Nat.findGreatest P n
  have hi : P i := Nat.findGreatest_spec mn (show P m from ⟨le_rfl,mt⟩)
  obtain ⟨mi,prev⟩ := hi
  have bound : i ≤ n := Nat.findGreatest_le n
  have after (j : ℕ) (ij : i < j) (jn : j ≤ n) : t < u j := by
    have bad : ¬ P j := Nat.findGreatest_is_greatest ij jn
    exact lt_of_not_ge (fun e => bad ⟨by omega,e⟩)
  have upper (j : ℕ) (ij : i ≤ j) (jn : j ≤ n) : u j ≤ t+(j-i)*J := by
    induction j,ij using Nat.le_induction with
    | base => simpa using prev
    | succ k ik ih =>
      rw [Nat.succ_sub ik,Nat.succ_mul]
      have := cap k (by omega) jn
      specialize ih (by omega)
      omega
  have small (j : ℕ) (ij : i ≤ j) (jn : j ≤ n) (lim : j ≤ i+R+2) : u j ≤ t+H :=
    (upper j ij jn).trans (Nat.add_le_add_left (Nat.mul_le_mul_right J
      (show j-i ≤ R+2 by omega)) t)
  have long : i+R+2 < n := by
    by_contra! e
    have := small n bound le_rfl e
    omega
  have clean (j : ℕ) (ij : i ≤ j) (lim : j ≤ i+R+1) : g j = 1 := by
    have rateBound : rate b j < 4/3 := (hn j (by omega)).1
    have pos := (h.move j).1
    have := small j ij (by omega) (by omega)
    have := after (j+1) (by omega) (by omega)
    by_contra bad
    have two : (2:ℝ) ≤ g j := by exact_mod_cast (show 2 ≤ g j by omega)
    have step : (2:ℝ)*u j < 3*u (j+1) :=
      by exact_mod_cast (show 2*u j < 3*u (j+1) by omega)
    nlinarith [h.ru j, mul_le_mul_of_nonneg_right two (Nat.cast_nonneg (α := ℝ) (u (j+1))),
      mul_le_mul_of_nonneg_right rateBound.le (Nat.cast_nonneg (α := ℝ) (u j))]
  have next (j : ℕ) (ij : i ≤ j) (lim : j ≤ i+R) (rise : u j < u (j+1)) :
      u (j+1) < u (j+2) ∧ IsSquare ((u (j+1)-u j)*(u (j+2)-u (j+1))) := by
    obtain ⟨_,x,y⟩ := h.move j
    have z := (h.move (j+1)).2.1
    rw [clean j ij (by omega),one_mul] at x y
    rw [clean (j+1) (by omega) (by omega),one_mul] at z
    have eq : b j^2*u j + u (j+2) = (b j+b (j+1))*u (j+1) := by
      rw [sq,mul_assoc,x,mul_add,y,add_mul,z]
      ring
    have e : (b j:ℤ)^2*u j + u (j+2) = ((b j:ℤ)+b (j+1))*u (j+1) := by exact_mod_cast eq
    have jump := Jump263.jump _ _ _ _ _ e
    have a := after (j+1) (by omega) (by omega)
    have c := small (j+1) (by omega) (by omega) (by omega)
    have := after (j+2) (by omega) (by omega)
    have := cap j (by omega) (by omega)
    have cap2 : u (j+2) ≤ u (j+1)+J := cap (j+1) (by omega) (by omega)
    have ne : u (j+1) ≠ u (j+2) := by
      intro he
      have cp : Nat.Coprime (u (j+1)) (u (j+2)) := OddCrossing263.adjacent h (j+1)
      rw [← he,Nat.coprime_self] at cp
      omega
    rw [← Nat.cast_sub rise.le] at jump
    obtain ⟨p,s⟩ := (test _ a c).1 _ (by omega) (by omega) _ _ (by omega)
      (by omega) (by omega) jump
    exact ⟨by omega,by simpa using s⟩
  refine ⟨i,mi,by omega,?_⟩
  intro j ij lim
  have rise : u j < u (j+1) := by
    induction j,ij using Nat.le_induction with
    | base => exact prev.trans_lt (after _ (by omega) (by omega))
    | succ k ik ih => exact (next k ik (by omega) (ih (by omega))).1
  exact ⟨clean j ij (by omega),rise,(test _ (after _ (by omega) (by omega))
    (small _ (by omega) (by omega) (by omega))).2,fun _ => (next j ij lim rise).2⟩

#print axioms fresh
#print axioms finite
#print axioms place
#print axioms localSupply
#print axioms corridor
end Corridor263
