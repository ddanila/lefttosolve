import Signed
import Criteria

/-!
# The exceptional nonagonal sum

The signed proof gives uniqueness. Here primes with valuation one certify
the converse, and eleven more such primes rule out *every* level before
the one used by @ckpxgfnksd-max in the reduction (PR 425166).
The norm divisibility lemma is from @retiredrats (Criteria.lean).
-/
namespace Exceptional
open OMA.S_oeis_a213525

def obstructed (u q : ℤ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → 42*j ≤ u →
    ∃ d t p : ℕ, 2*q+14*u*j-49*j^2-15*j = 2*(d:ℤ)^2*t ∧
      Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2

private def ps : List ℕ :=
  [2,5,89,2,29,5,5,11,2,11,5,2,827,59,347,5,2,47,11,2,5,2777,17,17,
   2,41,5,2,23,11,5,5,2,29,181757,2,5,467,59,17,2,5,11,2,29,5,1373,
   22973,2,254537,53,2,47,11,641,5,2,17,296441,2,5,5,29,6299,2,5,5,2]

private def value (i : ℕ) := 9550 + 7*2371*i - (49*i*i + 15*i)/2

set_option maxHeartbeats 2000000 in
private theorem primes : ∀ p ∈ ps, Nat.Prime p := by
  simp only [ps, List.forall_mem_cons]
  norm_num

set_option maxRecDepth 3000 in
private theorem arithmetic : ∀ i : Fin 68,
    let j := i.val
    let p := ps.getD j 0
    (2:ℤ)*9550+14*2371*j-49*(j:ℤ)^2-15*j = 2*(value j:ℤ) ∧
    p%3 = 2 ∧ p ∣ value j ∧ ¬ p^2 ∣ value j := by decide +kernel

theorem certificate (j : ℤ) (lo : 0 ≤ j) (hi : j < 68) :
    ∃ z p : ℕ, 2*9550+14*2371*j-49*j^2-15*j = 2*(z:ℤ) ∧
      p.Prime ∧ p%3 = 2 ∧ p ∣ z ∧ ¬ p^2 ∣ z := by
  lift j to ℕ using lo
  have b : j < ps.length := by rw [show ps.length = 68 by decide]; omega
  have m : ps.getD j 0 ∈ ps := by
    simp [List.getD, b]
  obtain ⟨eq,hmod,hd,hs⟩ := arithmetic ⟨j,by omega⟩
  exact ⟨_,_,eq,primes _ m,hmod,hd,hs⟩

private theorem forced {z p d t : ℕ} (e : d^2*t = z) (hp : p.Prime)
    (div : p ∣ z) (once : ¬ p^2 ∣ z) : p ∣ t := by
  rw [← e] at div once
  rcases hp.dvd_mul.mp div with h|h
  · exact (once (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _)).elim
  · exact h

theorem converse : obstructed 2371 9550 := by
  intro j hj lim
  obtain ⟨z,p,h,hp,hm,hd,hs⟩ := certificate j hj (by omega)
  obtain ⟨t,d,e,ht⟩ := Nat.sq_mul_squarefree z
  refine ⟨d,t,p,?_,ht,hp,forced e hp hd hs,hm⟩
  rw [h, ← e, Nat.cast_mul, Nat.cast_pow, mul_assoc]

theorem classification (u q : ℤ) (lo : 1800 ≤ u) (hi : u ≤ 2600)
    (hq : 0 ≤ q) (top : q < 7*u+17) (six : 6 ∣ 7*u^2+14*q-15*u) :
    obstructed u q ↔ u = 2371 ∧ q = 9550 := by
  constructor
  · exact NormWindow.unique u q lo hi hq top six
  · rintro ⟨rfl,rfl⟩
    exact converse

theorem isolated :
    ∃! k : ℤ × ℤ, 1800 ≤ k.1 ∧ k.1 ≤ 2600 ∧ 0 ≤ k.2 ∧ k.2 < 7*k.1+17 ∧
      6 * 4194304 ≤ 7*k.1^2+14*k.2-15*k.1 ∧ 6 ∣ 7*k.1^2+14*k.2-15*k.1 ∧
      obstructed k.1 k.2 := by
  refine ⟨(2371,9550),⟨by decide,by decide,by decide,by decide,by decide,by decide,converse⟩,?_⟩
  rintro ⟨u,q⟩ ⟨lo,hi,hq,top,_,six,h⟩
  exact Prod.ext ((classification u q lo hi hq top six).mp h).1
    ((classification u q lo hi hq top six).mp h).2

theorem noEarlyNorm (j : ℤ) (hj : 0 ≤ j) (h : j < 68) (v w : ℤ) :
    2*9550+14*2371*j-49*j^2-15*j ≠ 2*(v^2+v*w+w^2) := by
  intro he
  obtain ⟨z,p,e,hp,hm,hd,hs⟩ := certificate j hj h
  have hz : (z:ℤ) = v^2+v*w+w^2 := by linarith
  obtain ⟨d,t,_,eq,good⟩ := (Delay213.criterion z).mp ⟨v,w,hz⟩
  exact good p hp (forced eq.symm hp hd hs) hm

-- The parity calculation also covers k = 0. See the R1 reduction by @thatoneguy006.
theorem poly (k : ℕ) : 2*(nonagonal k:ℤ) + 5*k = 7*(k:ℤ)^2 := by
  cases k with
  | zero => decide
  | succ k =>
    have parity : 2 ∣ (k+1)*(7*k+2) := by
      obtain ⟨j,h|h⟩ := Nat.even_or_odd' k
      · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (by omega) _
    have eq : 2 * nonagonal (k+1) = (k+1)*(7*k+2) := by
      unfold nonagonal
      rw [show 7*(k+1)-5 = 7*k+2 by omega, Nat.mul_div_cancel' parity]
    zify at eq
    push_cast
    linarith

theorem indices (a b c n : ℕ) (e : n = nonagonal a + nonagonal b + nonagonal c) :
    let s : ℤ := a+b+c
    let v : ℤ := (a:ℤ)-b
    let w : ℤ := (b:ℤ)-c
    6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2) := by
  dsimp only
  rw [e]
  push_cast
  linear_combination 3*poly a + 3*poly b + 3*poly c

/-- Among all representations, the one in PR 425166 maximizes the index sum. -/
theorem maximal :
    IsGreatest {s : ℕ | ∃ a b c : ℕ,
      6574937 = nonagonal a + nonagonal b + nonagonal c ∧ s = a+b+c} 1895 := by
  refine ⟨⟨451,159,1285,by decide,by decide⟩,?_⟩
  rintro s ⟨a,b,c,he,rfl⟩
  let v : ℤ := (a:ℤ)-b
  let w : ℤ := (b:ℤ)-c
  let m : ℤ := a+b+c
  have eq : 6*6574937+15*m = 7*m^2+14*(v^2+v*w+w^2) := by
    simpa only [Nat.cast_ofNat] using indices _ _ _ _ he
  have bound : m < 2378 := by
    by_contra! h
    nlinarith [sq_nonneg (v+w), sq_nonneg v, sq_nonneg w, sq_nonneg (m-2378)]
  by_contra! gt
  obtain ⟨j,ej⟩ : ∃ j : ℤ, m = 2371-7*j := ⟨(2371-m)/7,by omega⟩
  have pos : 0 ≤ j := by omega
  have lim : j < 68 := by unfold m at ej; omega
  rw [ej] at eq
  apply noEarlyNorm j pos lim v w
  linarith only [eq]

end Exceptional
#print axioms Exceptional.classification
#print axioms Exceptional.isolated
#print axioms Exceptional.maximal
