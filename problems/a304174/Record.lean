import Tiny

namespace LongPath

open OMA.S_oeis_a304174 CRecord
open OMA.R_oeis_a304174_R1_H2_R1_H2_R2 (half_le)

/-- The first odd step only costs 1/(3n). If this step lands too low
for the long estimate, the estimate on the suffix is stronger. -/
theorem odds {n h t} (r : Reaches n h t) (hn : 0 < n) (e : n%2 ≠ 0)
    (hi : record * 3^t * n ≤ (2:ℚ)^h) :
    n = 993 ∨ 2796203 ≤ n ∧ 2093 ≤ t := by
  by_cases u : n = 993
  · exact Or.inl u
  right
  have sm : 2774 ≤ n := by
    by_contra! p
    exact (tiny r hn p u (by omega)).not_ge hi
  obtain ⟨j,rfl,a⟩ := odd_tail r (by omega) e
  obtain ⟨i,rfl,b⟩ := even_tail a (by omega)
  let m := (3*n+1)/2
  have w : 2*(m:ℚ) = 3*n+1 := by exact_mod_cast (show 2*m = 3*n+1 by unfold m; omega)
  have f : m%3 ≠ 0 := by unfold m; omega
  have aux {c : ℚ} (p : 0 < c) (l : c * 2^i ≤ bound * 3^j * m)
      (g : bound * (3*(n:ℚ)+1) < c*record*(3*n)) : False := by
    have d := mul_le_mul_of_nonneg_left hi p.le
    rw [pow_succ,pow_succ] at d
    have y := mul_lt_mul_of_pos_right g (show 0 < (3:ℚ)^j by positivity)
    rw [← w] at y
    linarith only [d,l,y]
  have wide : 2796203 ≤ n := by
    by_contra! h
    have v := small b (show m < K by unfold m K; omega) f
    apply aux (c:=1) (by exact one_pos) (by simpa using v)
    have l : (2774:ℚ) ≤ n := by exact_mod_cast sm
    unfold record bound
    linarith only [l]
  refine ⟨wide,?_⟩
  by_contra! p
  apply aux (c:=keep) (by norm_num [keep,B]) (short b f (by omega))
  have l : (2796203:ℚ) ≤ n := by exact_mod_cast wide
  unfold record bound keep B
  linarith only [l]

theorem large {n h t} (r : Reaches n h t) (hn : 0 < n)
    (hi : record * 3^t * n ≤ (2:ℚ)^h) :
    (∃ j : ℕ, n = 2^j*993) ∨ 2796203 ≤ n ∧ 2093 ≤ t := by
  by_cases e : n%2=0
  · obtain ⟨i,rfl,a⟩ := even_tail r e
    have w : (n:ℚ) = 2*((n/2:ℕ):ℚ) := by exact_mod_cast (show n = 2*(n/2) by omega)
    rw [pow_succ,w] at hi
    have q : record * 3^t * ((n/2:ℕ):ℚ) ≤ 2^i := by linarith only [hi]
    rcases large a (by omega) q with ⟨j,d⟩ | b
    · left
      exact ⟨j+1,by rw [pow_succ', mul_assoc,← d]; omega⟩
    · right; omega
  · rcases odds r hn e hi with d|b
    · exact Or.inl ⟨0,by simp [d]⟩
    · exact Or.inr b
termination_by n

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
/-- A strict mathematical comparison of integers with more than 5,400 bits. -/
theorem long {n h t : ℕ} (a : 2796203 ≤ n) (b : 2093 ≤ t)
    (hi : record * 3^t * n ≤ (2:ℚ)^h) : 5433 ≤ h+t := by
  have v : (5:ℚ)/4 < record := by norm_num [record]
  have z : 0 < (n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have p := mul_le_mul_of_nonneg_right hi (show 0 ≤ (2:ℚ)^t by positivity)
  have j := mul_lt_mul_of_pos_right v (show 0 < (3:ℚ)^t*n*2^t by positivity)
  have hq : (5:ℚ)*6^t*n < 4*2^(h+t) := by
    rw [show (6:ℚ) = 3*2 by norm_num,mul_pow,pow_add]
    rw [mul_assoc record, mul_assoc record] at p
    have g := j.trans_le p
    linarith only [g]
  have k : (5:ℕ)*6^t*n < 4*2^(h+t) := by exact_mod_cast hq
  have min : (4:ℕ)*2^5432 < 5*6^2093*2796203 := by decide +kernel
  by_contra! e
  have l := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (n:=6) (by decide) b)) a
  have hi' : 4*2^(h+t) ≤ (4:ℕ)*2^5432 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ e))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le min (Nat.le_trans l (Nat.le_trans k.le hi')))

theorem family (j : ℕ) : Reaches (2^j*993) (61+j) 32 := by
  induction j with
  | zero => simpa using champ
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    have p : 0 < 2^j*993 := by positivity
    apply prev_even (by omega) (by omega)
    simpa using ih

def res (n k : ℕ) : ℚ := 2^halvings n k / (3^(k-halvings n k)*n)

theorem at_record (j : ℕ) :
    res (2^j*993) (93+j) = record := by
  have u := (family j).2.2
  rw [show 61+j+32 = 93+j by omega] at u
  rw [res,u,show 93+j-(61+j) = 32 by omega, pow_add, record]
  push_cast
  field_simp

theorem reached {n k} (hit : T^[k] n = 1) (first : ∀ j < k, T^[j] n ≠ 1) :
    Reaches n (halvings n k) (k-halvings n k) := by
  rw [Reaches,Nat.add_sub_of_le (half_le n k)]
  exact ⟨hit,first,rfl⟩

/-- Either a scaled copy of the exact 993 trajectory, or a long orbit. -/
theorem alternative {n k : ℕ} (pos : 1 ≤ n) (hit : T^[k] n = 1)
    (first : ∀ j < k, T^[j] n ≠ 1) (hi : record ≤ res n k) :
    (∃ j : ℕ, n=2^j*993 ∧ k=93+j ∧ res n k=record) ∨
    2796203 ≤ n ∧ 2093 ≤ k-halvings n k ∧ 5433 ≤ k := by
  have u := reached hit first
  have p : (0:ℚ)<n := by exact_mod_cast pos
  rw [res,le_div_iff₀ (by positivity),← mul_assoc] at hi
  have s := Nat.add_sub_of_le (half_le n k)
  rcases large u pos hi with ⟨j,rfl⟩|⟨a,b⟩
  · have ⟨c,d⟩ := unique u (family j)
    have z : k=93+j := by omega
    exact Or.inl ⟨j,rfl,z,z.symm ▸ at_record j⟩
  · exact Or.inr ⟨a,b,by simpa only [s] using long a b hi⟩

/-- The site's claim and the precise equality condition for all inputs
whose first hit is sufficiently early, or involves few odd departures. -/
theorem threshold {n k : ℕ} (pos : 1 ≤ n) (hit : T^[k] n = 1)
    (first : ∀ j < k, T^[j] n ≠ 1)
    (scope : n < 2796203 ∨ k-halvings n k ≤ 2092 ∨ k ≤ 5432) :
    res n k ≤ record ∧ (res n k = record ↔ ∃ j : ℕ, n = 2^j*993) := by
  have c (r : record ≤ res n k) : res n k = record ∧ ∃ j : ℕ, n = 2^j*993 := by
    rcases alternative pos hit first r with ⟨j,h,_,w⟩|h
    · exact ⟨w,j,h⟩
    · omega
  refine ⟨le_of_not_gt (fun h => h.ne (c h.le).1.symm), fun h => (c h.ge).2,?_⟩
  rintro ⟨j,rfl⟩
  have ⟨a,b⟩ := unique (reached hit first) (family j)
  rw [show k = 93+j by omega]
  exact at_record j

end LongPath
