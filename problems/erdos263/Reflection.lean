import JumpMass

/-! Reflection of an odd prime residue preserves all selected positive
quadratic characters and reverses the character of -1. -/
namespace Reflection263
open Filter ZMod Overlap263

lemma reflect {p q : ℕ} (odd : q % 2 = 1) (eight : 8 ∣ p+q)
    (n : ℕ) (np : 0 < n) (dv : n ∣ p+q) : jacobiSym n p = jacobiSym n q := by
  have po : p % 2 = 1 := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases even : n % 2 = 0
    · have r := ih (n/2) (by omega) (by omega)
        ((Nat.div_dvd_of_dvd (show 2 ∣ n by omega)).trans dv)
      have t : jacobiSym 2 p = jacobiSym 2 q := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr po),jacobiSym.at_two (Nat.odd_iff.mpr odd),
          χ₈_nat_eq_if_mod_eight,χ₈_nat_eq_if_mod_eight]
        split_ifs <;> omega
      rw [show (n:ℤ) = 2*((n/2:ℕ):ℤ) by omega,jacobiSym.mul_left,jacobiSym.mul_left,t,r]
    have no : n % 2 = 1 := by omega
    have e : (p:ℤ) ≡ -(q:ℤ) [ZMOD n] := Int.modEq_iff_dvd.mpr (by
      rw [show -(q:ℤ)-p = -((p:ℤ)+q) by ring]
      exact dvd_neg.mpr (by exact_mod_cast dv))
    rw [← jacobiSym.quadratic_reciprocity_if no po,
      ← jacobiSym.quadratic_reciprocity_if no odd,jacobiSym.mod_left' e,
      ← neg_one_mul (q:ℤ),jacobiSym.mul_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr no),
      χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega

theorem pair (D E N : ℕ) (bad : ¬ IsSquare D) (ep : 0 < E) :
    ∃ p > N, p.Prime ∧ ¬ IsSquare (D : ZMod p) ∧ ¬ IsSquare (-(E : ZMod p)) := by
  have dp : 0 < D := by by_contra! h; exact bad ⟨0,by omega⟩
  let M := 8*D*E
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨q,hq,pr,ns⟩ := Corridor263.fresh D (M+N+E+2) bad
  let : Fact q.Prime := ⟨pr⟩
  by_cases ne : IsSquare (-(E : ZMod q))
  case neg => exact ⟨q,by omega,pr,ns,ne⟩
  have qc := (pr.coprime_iff_not_dvd.mpr
    (show ¬ q ∣ M from fun d => hq.not_ge ((Nat.le_of_dvd mp d).trans (by omega))))
  have cop : (M-q%M).Coprime M := (Nat.coprime_self_sub_left (Nat.mod_lt q mp).le).mpr
    (by unfold Nat.Coprime at *; rwa [← Nat.gcd_rec,Nat.gcd_comm])
  obtain ⟨p,hp,prime,md⟩ := frequently_atTop.mp
    (Nat.frequently_atTop_prime_and_modEq mp.ne' cop) (N+1)
  have dv : M ∣ p+q := Nat.modEq_zero_iff_dvd.mp (by
    have e := md.add (show q ≡ q%M [MOD M] by simp [Nat.ModEq])
    rw [Nat.sub_add_cancel (Nat.mod_lt q mp).le] at e
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have eight : 8 ∣ p+q := dvd_trans (by unfold M; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dv
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have po : p % 2 = 1 := by omega
  have nsD : jacobiSym D q = -1 := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns)
  have eq : jacobiSym (-1*(E:ℤ)) q = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    apply (legendreSym.eq_one_iff q ?_).mpr
    · simpa using ne
    simpa using (show (E:ZMod q) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun d => hq.not_ge ((Nat.le_of_dvd ep d).trans (by omega))))
  have sign : jacobiSym (-1) p = -jacobiSym (-1) q := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr po),jacobiSym.at_neg_one (Nat.odd_iff.mpr odd),
      χ₄_nat_eq_if_mod_four,χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  have minus : jacobiSym (-1*(E:ℤ)) p = -1 := by
    rw [jacobiSym.mul_left,sign,reflect odd eight E ep ((dvd_mul_left _ _).trans dv),
      neg_mul,← jacobiSym.mul_left,eq]
  refine ⟨p,hp,prime,?_,by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one minus⟩
  have t := (reflect odd eight D dp
    ((dvd_mul_of_dvd_left (dvd_mul_left D 8) E).trans dv)).trans nsD
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one t

theorem triple (a b c t : ℕ) (bp : 0 < b) (root : t^2 = b*c)
    (large : b^2 < 4*(a+b)*t) (bad : ¬ IsSquare (b^2+4*(a+b)*t)) :
    Many [a,b] c := by
  intro B
  obtain ⟨p,hp,prime,plus,minus⟩ := pair _ (4*(a+b)*t-b^2) (B+a+b) bad (by omega)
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
    rw [Nat.cast_sub large.le] at minus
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

lemma squareMod (y : ℕ) : y*y%3 = 0 ∨ y*y%3 = 1 := by
  rw [Nat.mul_mod]
  have h := Nat.mod_lt y (by decide : 0 < 3)
  interval_cases y%3 <;> decide

lemma descent (d : ℕ) (dp : 0 < d) (r x : ℕ) :
    48*(d*d)+8*(r*r) ≠ x*x := by
  induction d using Nat.strong_induction_on generalizing r x with
  | h d ih =>
    intro eq
    have := squareMod r
    have := squareMod x
    have rd : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [sq]; omega)
    have xd : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [sq]; omega)
    obtain ⟨u,hu⟩ := rd
    obtain ⟨v,hv⟩ := xd
    rw [hu,hv] at eq
    have e : 48*(d*d)+72*(u*u) = 9*(v*v) := by linear_combination eq
    have dd : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [sq]; omega)
    obtain ⟨w,hw⟩ := dd
    apply ih w (by omega) (by omega) u v
    rw [hw] at e
    have : 9*(48*(w*w)+8*(u*u)) = 9*(v*v) := by linear_combination e
    omega

/-- A fourfold drop in rise size is impossible with any preceding
rise of the same square class. -/
theorem fourOne (a d : ℕ) (dp : 0 < d) (same : IsSquare (a*d)) :
    Many [a,4*d] d := by
  apply triple _ _ _ (2*d) (by omega) (by ring)
  · nlinarith [Nat.zero_le (a*d)]
  obtain ⟨r,hr⟩ := same
  rintro ⟨x,hx⟩
  apply descent d dp r x
  rw [← hr,← hx]
  ring

theorem noDrop {w : ℕ → ℕ} {R J : ℕ} (live : ∀ n, Live J R w n)
    (i : ℕ) : w (i+1) ≠ 4*w i := by
  intro eq
  have t := (live (i+2)).2.1 (i+1) (by omega)
  rw [eq,← mul_assoc,mul_comm _ 4,mul_assoc] at t
  obtain ⟨x,hx⟩ := t
  have even : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by rw [sq,← hx]; omega)
  obtain ⟨y,hy⟩ := even
  rw [hy,show 2*y*(2*y)=4*(y*y) by ring] at hx
  have same : IsSquare (w (i+2)*w i) := ⟨y,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hx⟩
  apply (live (i+2)).2.2.1 i 2 le_rfl
  simp only [past,Nat.add_zero,eq]
  exact fourOne _ _ ((live i).1 i le_rfl).1 same

theorem noRationalRoot (z : ℚ) : ((16-z^2)*(32+z^2))^2 - 1089*1296 ≠ 0 := by
  rw [Ancestors263.factorization]
  have ns : ¬ IsSquare ((34:ℕ) : ℚ) := Rat.isSquare_natCast_iff.not.mpr (by decide +kernel)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by positivity))
  intro e
  apply ns
  exact ⟨z,by norm_num; nlinarith⟩

set_option maxHeartbeats 1500000 in
theorem extended : @WordTest263.check 73 ⟨by decide⟩
    [16384,16384,16384,16384] 1089 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma table : ∀ b c : Fin 16, 0 < c.val → c.val < b.val → IsSquare (b.val*c.val) →
    ∀ a : Fin 16, 0 < a.val → IsSquare (a.val*b.val) →
    let t := Nat.sqrt (b.val*c.val)
    t^2 = b.val*c.val ∧ b.val^2 < 4*(a.val+b.val)*t ∧
      ¬ IsSquare (b.val^2 + 4*(a.val+b.val)*t) := by decide +kernel

theorem fifteen (J R : ℕ) (bound : J ≤ 15) : ∃ n, ∀ w, ¬ Live J R w n := by
  apply finiteExclusion
  intro w live
  have size (i : ℕ) := (live i).1 i le_rfl
  have small (i : ℕ) : w i < 16 := by have := size i; omega
  have mono : Antitone w := by
    apply antitone_nat_of_succ_le
    intro i
    by_contra! h
    obtain ⟨root,large,bad⟩ := table ⟨_,small (i+1)⟩ ⟨_,small i⟩ (size i).1 h
      ((live (i+2)).2.1 i (by omega)) ⟨_,small (i+2)⟩ (size (i+2)).1
      ((live (i+2)).2.1 (i+1) (by omega))
    apply (live (i+2)).2.2.1 i 2 le_rfl
    simp only [past,Nat.add_zero]
    exact triple _ _ _ _ (size (i+1)).1 root large bad
  classical
  have ex : ∃ k, ∃ i, w i = k := ⟨_,0,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec ex
  apply (live (a+R)).2.2.2 a le_rfl
  intro j _
  exact le_antisymm (mono (Nat.le_add_right _ _)) (ha.le.trans
    (Nat.find_min' ex ⟨a+j,rfl⟩))

open Finset Joint263

theorem smallAlternative {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    {J L a : ℕ} (bound : J ≤ 15) (S : Finset ℕ) (good : ∀ p ∈ S, Merger263.Good p L)
    (gt : ∀ p ∈ S, J < p) (ap : 0 < a) :
    (∀ T : ℕ, ∃ j ≥ T+L+1, (∏ p ∈ S, p)^a ∣ u j ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1) ∨
    ¬ Summable (JumpMass263.mass u J) := by
  apply (JumpMass263.alternative h S good gt ap).resolve_left
  rintro ⟨w,live⟩
  obtain ⟨n,ban⟩ := fifteen J (L+1+(∏ p ∈ S, p)^a) bound
  exact ban w (live n)

#print axioms smallAlternative
#print axioms pair
#print axioms triple
#print axioms fourOne
#print axioms noDrop
#print axioms noRationalRoot
#print axioms extended
#print axioms fifteen
end Reflection263
