import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-! A reflected pair for a primitive binary quadratic form of discriminant -24344. -/
namespace A300362Shifted
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

theorem pair (s k : ℕ) (h : 0 < s + k) :
    1 < a (1219*s^2 + 2432*s*k + 1218*k^2) := by
  let x := 34*s^2 + 152*s*k + 120*k^2
  let y := 145*s^2 + 248*s*k + 102*k^2
  let z := 608*s^2 + 1168*s*k + 564*k^2
  let q := 523*s^2 + 1058*s*k + 534*k^2
  let Z := 472*s^2 + 992*s*k + 516*k^2
  let Q := 557*s^2 + 1102*s*k + 546*k^2
  have ne : z ≠ Z := by
    have e : z = Z + 48*(s+k)^2 + 88*s^2 + 80*s*k := by unfold z Z; ring
    have : 0 < (s+k)^2 := by positivity
    omega
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(x,y,z,2*q),?_,(x,y,Z,2*Q),?_,by simp [ne]⟩
  · have e : z + 2*(2*q) = 3*((30*(s+k))*(30*(s+k))) := by unfold z q; ring
    refine ⟨?_,⟨18*(s+k),?_⟩,⟨_,e⟩,⟨30*(s+k),?_⟩,⟨q,two_mul q⟩⟩
    · change x^2 + y^2 + z^2 + (2*q)^2 = _
      unfold x y z q
      ring
    · change x + 2*y = _
      unfold x y
      ring
    · change (z + 2*(2*q))/3 = _
      rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  · have e : Z + 2*(2*Q) = 3*((30*(s+k))*(30*(s+k))) := by unfold Z Q; ring
    refine ⟨?_,⟨18*(s+k),?_⟩,⟨_,e⟩,⟨30*(s+k),?_⟩,⟨Q,two_mul Q⟩⟩
    · change x^2 + y^2 + Z^2 + (2*Q)^2 = _
      unfold x y Z Q
      ring
    · change x + 2*y = _
      unfold x y
      ring
    · change (Z + 2*(2*Q))/3 = _
      rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

example : Nat.Prime 19477 ∧ 1 < a 19477 := by
  exact ⟨by norm_num, pair 1 3 (by decide)⟩

#print axioms pair
private theorem parameter (B : ℕ) :
    ∃ t : ℕ, t % 5 = 4 ∧ ∀ d : ℕ, d ≤ B → ¬ 5 ∣ d → d ∣ t := by
  induction B with
  | zero => exact ⟨4,rfl,by intro d hd h; omega⟩
  | succ B ih =>
    obtain ⟨t,ht,hd⟩ := ih
    by_cases h : 5 ∣ B+1
    · exact ⟨t,ht,fun d le nd => hd d (by omega) nd⟩
    refine ⟨t*(B+1)^4,?_,?_⟩
    · have h4 : ((B+1)%5)^4 % 5 = 1 := by
        have h' : (B+1)%5 ∈ ({1,2,3,4} : Finset ℕ) := by simp; omega
        generalize (B+1)%5 = r at h' ⊢
        fin_cases h' <;> decide
      rw [Nat.mul_mod,ht,Nat.pow_mod (B+1),h4]
    · intro d le nd
      by_cases eq : d = B+1
      · subst d
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _
      exact dvd_mul_of_dvd_left (hd d (by omega) nd) _

/-- No finite set of bases accounts for this family by square scaling. -/
theorem escape (B : ℕ) :
    ∃ n : ℕ, n % 5 = 2 ∧ 1 < a n ∧ ∀ d m : ℕ, n = d*m^2 → B < d := by
  obtain ⟨t,ht,hd⟩ := parameter B
  obtain ⟨k,rfl⟩ : ∃ k, t = k+1 := ⟨t-1,by omega⟩
  let n := 1219*1^2 + 2432*1*k + 1218*k^2
  have hn : n % 5 = 2 := by
    have hk : k%5=3 := by omega
    unfold n
    simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hk, Nat.mod_mod]
  refine ⟨n,hn,pair 1 k (by omega),?_⟩
  intro d m eq
  by_contra! le
  have dn : d ∣ n := ⟨_,eq⟩
  have dt := hd d le (fun h => by have := h.trans dn; omega)
  have d5 : d ∣ 5 := by
    have e : n = 5 + (k+1)*(1218*k+1214) := by unfold n; ring
    rw [e] at dn
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left dt _)).mp dn
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp d5 with rfl | rfl
  · rw [eq,one_mul,Nat.pow_mod] at hn
    have hm : m%5 ∈ ({0,1,2,3,4} : Finset ℕ) := by simp; omega
    generalize m%5 = r at hn hm
    fin_cases hm <;> norm_num at hn
  · omega

#print axioms escape
end A300362Shifted
