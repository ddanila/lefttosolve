import Reflection

/-! Quadratic characters for both predecessor branches of a triple. -/
namespace Transition263
open Filter ZMod Overlap263

lemma same {p q : ℕ} (po : Odd p) (qo : Odd q) (n : ℕ)
    (h : p ≡ q [MOD 4*n]) : jacobiSym n p = jacobiSym n q := by
  rw [jacobiSym.mod_right' n po,jacobiSym.mod_right' n qo,show p%(4*n)=q%(4*n) from h]

lemma select (D E N : ℕ) (bad : ¬ IsSquare D) (ep : 0 < E)
    (failure : ¬ ∃ p > N, p.Prime ∧ ¬ IsSquare (D : ZMod p) ∧ ¬ IsSquare (E : ZMod p)) :
    ∃ q : ℕ, Odd q ∧ q.Coprime (4*D*E) ∧ jacobiSym D q = -1 ∧ jacobiSym E q = 1 := by
  have dp : 0 < D := by by_contra! h; exact bad ⟨0,by omega⟩
  obtain ⟨q,hq,pr,ns⟩ := Corridor263.fresh D (4*D*E+N+E+2) bad
  let : Fact q.Prime := ⟨pr⟩
  refine ⟨q,pr.odd_of_ne_two (by omega),pr.coprime_iff_not_dvd.mpr (fun d =>
    hq.not_ge ((Nat.le_of_dvd (by positivity) d).trans (by omega))),
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns),?_⟩
  have yes : IsSquare (E:ZMod q) := by
    by_contra h
    exact failure ⟨q,by omega,pr,ns,h⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  apply (legendreSym.eq_one_iff q ?_).mpr
  · simpa using yes
  simpa using (show (E:ZMod q) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun d => hq.not_ge ((Nat.le_of_dvd ep d).trans (by omega))))

theorem pair (D E N : ℕ) (d : ¬ IsSquare D) (e : ¬ IsSquare E) :
    ∃ p > N, p.Prime ∧ ¬ IsSquare (D : ZMod p) ∧ ¬ IsSquare (E : ZMod p) := by
  have dp : 0 < D := by by_contra! h; exact d ⟨0,by omega⟩
  have ep : 0 < E := by by_contra! h; exact e ⟨0,by omega⟩
  by_contra fail
  obtain ⟨q,qo,qc,qd,qe⟩ := select D E N d ep fail
  obtain ⟨r,ro,rc,re,rd⟩ := select E D N e dp (by
    rintro ⟨p,hp,pr,x,y⟩; exact fail ⟨p,hp,pr,y,x⟩)
  rw [mul_right_comm 4 E D] at rc
  obtain ⟨p,hp,pr,md⟩ := frequently_atTop.mp
    (Nat.frequently_atTop_prime_and_modEq (by positivity) (qc.mul_left rc)) (N+3)
  have po := pr.odd_of_ne_two (by omega)
  have f (m : ℕ) (dv : 4*m ∣ 4*D*E) : jacobiSym m p = jacobiSym m q * jacobiSym m r := by
    rw [same po (qo.mul ro) m (md.of_dvd dv),jacobiSym.mul_right' _ (by have := Nat.odd_iff.mp qo; omega) (by have := Nat.odd_iff.mp ro; omega)]
  have x := f D (dvd_mul_right _ _)
  have y := f E (by rw [mul_right_comm 4 D E]; exact dvd_mul_right _ _)
  rw [qd,rd,mul_one] at x
  rw [qe,re,one_mul] at y
  exact fail ⟨p,by omega,pr,by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one x,
    by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one y⟩

/-- This covers the remaining case where the second discriminant is nonnegative. -/
theorem triple (a b c t : ℕ) (bp : 0 < b) (root : t^2 = b*c)
    (bad : ¬ IsSquare (b^2+4*(a+b)*t))
    (other : ¬ IsSquare ((b:ℤ)^2-4*(a+b:ℤ)*t)) :
    Many [a,b] c := by
  by_cases large : b^2 < 4*(a+b)*t
  · exact Reflection263.triple a b c t bp root large bad
  have le := le_of_not_gt large
  have neg : ¬ IsSquare (b^2-4*(a+b)*t) := by
    intro sqr
    apply other
    have := sqr.map (Nat.castRingHom ℤ)
    simpa [Nat.cast_sub le] using this
  intro B
  obtain ⟨p,hp,prime,plus,minus⟩ := pair _ (b^2-4*(a+b)*t) (B+a+b) bad neg
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨p,by omega,‹Fact p.Prime›,List.all_eq_true.mpr ?_⟩
  intro k _
  have small (d : ℕ) (pos : 0 < d) (lt : d < p) : (d : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (fun h => lt.not_ge (Nat.le_of_dvd pos h))
  have bn := small b bp (by omega)
  have dn : -(b:ZMod p)-a ≠ 0 := by
    rw [show -(b:ZMod p)-a = -((a+b:ℕ):ZMod p) by push_cast; ring]
    exact neg_ne_zero.mpr (small _ (by omega) (by omega))
  let x := (k:ZMod p)
  let y := x*(x + -(b:ZMod p))/(- (b:ZMod p)-a)
  have stop : y*y/(-(b:ZMod p)) + c ≠ 0 := by
    intro eq
    have ry : y^2 = (t:ZMod p)^2 := by
      have rt : (t:ZMod p)^2 = (b:ZMod p)*c := by rw [← Nat.cast_pow,← Nat.cast_mul,root]
      rw [rt,sq]
      have f := (div_eq_iff (neg_ne_zero.mpr bn)).mp (eq_neg_of_add_eq_zero_left eq)
      rw [f]; ring
    have rel : x*(x + -(b:ZMod p)) = y*(-(b:ZMod p)-a) :=
      (div_eq_iff dn).mp rfl
    rw [Nat.cast_sub le] at minus
    push_cast at minus plus
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ry with pos | neg
    · apply minus
      refine ⟨2*x-b,?_⟩
      rw [pos] at rel
      linear_combination -4*rel
    apply plus
    refine ⟨2*x-b,?_⟩
    rw [neg] at rel
    linear_combination -4*rel
  simpa [WordTest263.rejects,bn,dn,y,x] using stop

lemma cancel {n s : ℕ} (sp : 0 < s) (h : IsSquare (s^2*n)) : IsSquare n := by
  obtain ⟨x,hx⟩ := h
  have dv : s^2 ∣ x^2 := ⟨n,by rw [sq x,← hx]⟩
  obtain ⟨y,hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv
  exact ⟨y,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < s^2)
    (by rw [hx,hy]; ring)⟩

lemma propagate {s a b : ℕ} (sf : Squarefree s) (sp : 0 < s)
    (ap : 0 < a) (hsq : IsSquare (a^2*s*b)) : ∃ c : ℕ, c^2*s = b := by
  have h := cancel ap (n := s*b) (by rwa [← mul_assoc])
  obtain ⟨x,hx⟩ := h
  have dv : s ∣ x^2 := ⟨b,by rw [sq,← hx]⟩
  obtain ⟨c,hc⟩ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dv
  exact ⟨c,Nat.eq_of_mul_eq_mul_left sp (by rw [hx,hc]; ring)⟩

theorem normalize {w : ℕ → ℕ} {R J : ℕ} (live : ∀ n, Live J R w n) :
    ∃ s : ℕ, 0 < s ∧ ∃ x : ℕ → ℕ, ∀ i, 0 < x i ∧ (x i)^2 ≤ J ∧ (x i)^2*s = w i := by
  have size (i : ℕ) := (live i).1 i le_rfl
  obtain ⟨s,a,sp,_,base,sf⟩ := Nat.sq_mul_squarefree_of_pos (size 0).1
  have ex (i : ℕ) : ∃ c, c^2*s = w i := by
    induction i with
    | zero => exact ⟨a,base⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      apply propagate sf sp (a := b)
      · by_contra! h
        have := (size i).1
        simp [show b=0 by omega] at hb
        omega
      rw [hb,mul_comm]
      exact (live (i+1)).2.1 i (Nat.lt_succ_self i)
  choose x hx using ex
  refine ⟨s,sp,x,fun i => ⟨?_,?_,hx i⟩⟩
  · have := (size i).1
    by_contra! h
    have t := hx i
    simp [show x i=0 by omega] at t
    omega
  · exact (Nat.le_mul_of_pos_right _ sp).trans ((hx i).le.trans (size i).2)

def Allowed (a b c : ℕ) : Prop :=
  IsSquare (b^4 + 4*(a^2+b^2)*(b*c)) ∨
    IsSquare ((b:ℤ)^4 - 4*((a:ℤ)^2+b^2)*(b*c))

theorem overlap {w : ℕ → ℕ} {R J s i a b c : ℕ} (live : ∀ n, Live J R w n)
    (sp : 0 < s) (ea : a^2*s = w (i+2)) (eb : b^2*s = w (i+1))
    (ec : c^2*s = w i) : Allowed a b c := by
  by_contra! h
  unfold Allowed at h
  push Not at h
  apply (live (i+2)).2.2.1 i 2 le_rfl
  simp only [past,Nat.add_zero,← ea,← eb,← ec]
  apply triple _ _ _ (b*c*s) (by rw [eb]; exact ((live (i+1)).1 _ le_rfl).1) (by ring)
  · intro test
    apply h.1
    apply cancel sp
    convert test using 1
    ring
  intro test
  obtain ⟨z,hz⟩ := test
  let d := (b:ℤ)^4 - 4*((a:ℤ)^2+b^2)*(b*c)
  have e : (s:ℤ)^2*d = z*z := by unfold d; push_cast at hz; rw [← hz]; ring
  have m : s^2*d.natAbs = z.natAbs*z.natAbs := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs e
  have dp : 0 ≤ d := nonneg_of_mul_nonneg_right
    (by rw [e]; exact mul_self_nonneg _) (by positivity : 0 < (s:ℤ)^2)
  obtain ⟨r,hr⟩ := cancel sp (n := d.natAbs) ⟨_,m⟩
  apply h.2
  exact ⟨(r:ℤ),by change d = _; rw [← Nat.cast_mul,← hr,Int.natCast_natAbs,abs_of_nonneg dp]⟩

theorem norm {a b c : ℕ} (allowed : Allowed a b c) (bp : 0 < b)
    (close : b ≤ 4*c) (ap : 0 < a) :
    ∃ x y : ℕ, b*(b+4*c) = x^2+y^2 := by
  have large : b^4 < 4*(a^2+b^2)*(b*c) := by
    have cp : 0 < c := by omega
    nlinarith [Nat.mul_le_mul_left (b^3) close,show 0 < a^2*b*c by positivity]
  have plus : IsSquare (b^4+4*(a^2+b^2)*(b*c)) := by
    rcases allowed with yes | ⟨z,hz⟩
    · exact yes
    have t : (b:ℤ)^4 < 4*((a:ℤ)^2+b^2)*(b*c) := by exact_mod_cast large
    linarith [mul_self_nonneg z]
  obtain ⟨r,hr⟩ := plus
  have id : (a^2+b^2)*(b*(b+4*c)) = r^2+(a*b)^2 := by rw [sq r,← hr]; ring
  have sq := Nat.sq_add_sq_mul (show a^2+b^2 = a^2+b^2 from rfl) id
  rw [← mul_assoc,← pow_two] at sq
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq mod4
  have pr := Nat.prime_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨pr⟩
  have even := Nat.eq_sq_add_sq_iff.mp sq q (Nat.mem_primeFactors.mpr
    ⟨pr,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _,by positivity⟩) mod4
  rw [pow_two,padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),Nat.even_iff] at even
  rw [Nat.even_iff]
  omega

theorem exclude {a b c p : ℕ} (ap : 0 < a) (bp : 0 < b) (close : b ≤ 4*c)
    (prime : Nat.Prime p) (mod4 : p%4 = 3) (bad : Odd (padicValNat p (b*(b+4*c)))) :
    ¬ Allowed a b c := by
  intro ok
  have dv : p ∣ b*(b+4*c) := by
    by_contra fail
    rw [padicValNat.eq_zero_of_not_dvd fail] at bad
    exact (by simp at bad)
  have even := (Nat.eq_sq_add_sq_iff.mp (norm ok bp close ap) p
    (Nat.mem_primeFactors.mpr ⟨prime,dv,by positivity⟩) mod4)
  rw [Nat.even_iff] at even
  rw [Nat.odd_iff] at bad
  omega

#print axioms pair
#print axioms triple
#print axioms normalize
#print axioms overlap
#print axioms norm
#print axioms exclude
end Transition263
