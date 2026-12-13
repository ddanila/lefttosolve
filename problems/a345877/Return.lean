import OMAStatements.S_oeis_a345877
import Mathlib

/-!
Initial returns and their first change of spacing for A345877 / MO 396438.
The paired-reflection observation is due to @hafidh561, A345877 desk #865709.
-/

namespace AlkanReturn
open OMA.S_oeis_a345877

private lemma divide {d n x : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (h : a (d-1) n = d*x) : a (d-1) (n+1) = x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [a, Nat.sub_add_cancel (by omega : 1 ≤ d), h, if_pos (dvd_mul_right _ _)]
  exact Nat.mul_div_cancel_left _ (by omega)

private lemma reflect {d n x c : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hx : 0 < x) (hxd : x < d) (h : a (d-1) n = d*c+x) :
    a (d-1) (n+1) = n+1-(d*c+x) := by
  have nd : ¬ d ∣ d*c+x := by
    intro ht
    have : d ∣ x := by simpa using Nat.dvd_sub ht (dvd_mul_right d c)
    exact (Nat.not_le_of_lt hxd) (Nat.le_of_dvd hx this)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [a, Nat.sub_add_cancel (by omega : 1 ≤ d), h, if_neg nd]

private lemma march {d n x z c : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hx : 0 < x) (hz : 0 < z) (h : a (d-1) n = x)
    (clock : n+1 = x + d*c + z) (k : ℕ) (kx : x+k ≤ d) (kz : z+k ≤ d) :
    a (d-1) (n+2*k) = x+k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have u := ih (by omega) (by omega)
    have u' : a (d-1) (n+2*k) = d*0+(x+k) := by simpa
    have v := reflect hd (by omega) (by omega) (by omega) u'
    rw [Nat.mul_zero] at v
    have v' : a (d-1) (n+2*k+1) = d*c+(z+k) := by rw [v]; omega
    rw [show n+2*(k+1)=n+2*k+1+1 by omega, reflect hd (by omega) (by omega) (by omega) v']
    omega

/-- The higher of the two progressions reaches d*(c+1) first. -/
private lemma high {d n x z c : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hx : 0 < x) (hz : 0 < z) (h : a (d-1) n = x)
    (clock : n+1 = x + d*c + z) (k : ℕ) (kx : x+k < d) (kz : z+k = d) :
    a (d-1) (n+2*k+2) = c+1 := by
  have u := march hd hn hx hz h clock k kx.le kz.le
  have u' : a (d-1) (n+2*k) = d*0+(x+k) := by simpa
  have v := reflect hd (by omega) (by omega) kx u'
  rw [Nat.mul_zero] at v
  apply divide hd (by omega)
  rw [v, Nat.mul_succ]
  omega

private lemma low {d n x z c : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (hx : 0 < x) (hz : 0 < z) (h : a (d-1) n = x)
    (clock : n+1 = x + d*c + z) (k : ℕ) (kx : x+k = d) (kz : z+k ≤ d) :
    a (d-1) (n+2*k+1) = 1 := by
  have u := march hd hn hx hz h clock k kx.le kz
  apply divide hd (by omega)
  rw [u,kx,mul_one]

/-- The time of the jth regularly spaced return, counting time one as j=0. -/
def T (d j : ℕ) := j*(2*d-1)+1

private lemma clock_eq {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    T d j + j = d*(2*j-1)+d+1 := by
  unfold T
  have h : j*(2*d-1)+j = d*(2*j) := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by nlinarith)]
    ring
  rw [Nat.mul_sub d (2*j), mul_one]
  have : d ≤ d*(2*j) := by nlinarith
  omega

private lemma first_reset {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) (hjd : j < d)
    (h : a (d-1) (T d j) = 1) :
    a (d-1) (T d j + 2*j) = 2*j := by
  have he := clock_eq hd hj
  have hr := high (c := 2*j-1) (z := d-j+1) hd (by unfold T; omega)
    (by omega) (by omega) h (by omega) (j-1) (by omega) (by omega)
  rw [show T d j + 2*j = T d j + 2*(j-1)+2 by omega,hr]
  omega

private lemma second_reset {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) (hs : 3*j ≤ d+1)
    (h : a (d-1) (T d j) = 1) :
    a (d-1) (T d j + (4*j-2)) = 2*j := by
  have h1 := first_reset hd hj (by omega) h
  by_cases hj1 : j = 1
  · subst j; exact h1
  have he := clock_eq hd hj
  have hr := high (c := 2*j-1) (z := d-j+2) hd (by omega)
    (by omega) (by omega) h1 (by omega) (j-2) (by omega) (by omega)
  rw [show T d j + (4*j-2) = T d j + 2*j + 2*(j-2)+2 by omega,hr]
  omega

private lemma final_clock {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    T d j + (4*j-2)+1 = 2*j + d*(2*j) + j := by
  have h := clock_eq hd hj
  rw [show d*(2*j) = d*(2*j-1)+d by
    conv_lhs => rw [show 2*j = (2*j-1)+1 by omega, Nat.mul_succ]]
  omega

theorem regular (d j : ℕ) (hd : 2 ≤ d) (hs : 3*j ≤ d+4) :
    a (d-1) (T d j) = 1 := by
  induction j with
  | zero => simp [T,a]
  | succ j ih =>
    have h := ih (by omega)
    have hT : T d (j+1) = T d j + (2*d-1) := by unfold T; rw [Nat.succ_mul]; omega
    rw [hT]
    by_cases hj : j = 0
    · subst j
      have h0 := low (c := 0) (z := 1) hd (by decide) (by decide) (by decide)
        (show a (d-1) 1 = 1 by rfl) (by simp) (d-1) (by omega) (by omega)
      rw [show T d 0 + (2*d-1) = 1+2*(d-1)+1 by unfold T; simp; omega]
      exact h0
    have h2 := second_reset hd (by omega) (by omega) h
    have hl := low hd (by omega) (by omega) (by omega) h2 (final_clock hd (by omega))
      (d-2*j) (by omega) (by omega)
    rw [show T d j + (2*d-1) = T d j + (4*j-2)+2*(d-2*j)+1 by omega]
    exact hl

/-- Each target m up to j occurs in the leading part of block j. -/
theorem block_prefix (d j m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (hmj : m ≤ j)
    (hs : 3*j ≤ d+4) (hjd : j ≤ d) :
    a (d-1) (T d j + 2*(m-1)) = m := by
  have he := clock_eq hd (by omega : 1 ≤ j)
  have hh := march (c := 2*j-1) (z := d-j+1) hd (by unfold T; omega)
    (by omega) (by omega) (regular d j hd hs) (by omega) (m-1) (by omega) (by omega)
  rw [hh]; omega

/-- If 3j≥d+2 and 2j≤d, the middle progression reaches d first. -/
theorem early (d j : ℕ) (hd : 2 ≤ d) (hs : d+2 ≤ 3*j) (ht : 3*j ≤ d+4)
    (hj : 2*j ≤ d) : a (d-1) (T d j + 2*(d-j)+1) = 1 := by
  have he := clock_eq hd (by omega : 1 ≤ j)
  have h1 := first_reset hd (by omega) (by omega) (regular d j hd ht)
  have hl := low (c := 2*j-1) (z := d-j+2) hd (by omega)
    (by omega) (by omega) h1 (by omega) (d-2*j) (by omega) (by omega)
  rw [show T d j + 2*(d-j)+1 = T d j + 2*j + 2*(d-2*j)+1 by omega]
  exact hl

/-- The expected return at T(d,j+1) is displaced by exactly one step. -/
theorem first_break (d : ℕ) (hd : 9 ≤ d) :
    let j := (d+4)/3
    a (d-1) (T d (j+1)-1) = 1 ∧ a (d-1) (T d (j+1)) = T d (j+1)-1 := by
  intro j
  have hh : d+2 ≤ 3*j ∧ 3*j ≤ d+4 := by unfold j; omega
  have h2 : 2 ≤ d := by omega
  have hj : 1 ≤ j := by omega
  have he := clock_eq h2 hj
  let r := 3*j-(d+2)
  let E := T d j + 2*(d-j)+1
  have hr : r+d+2 = 3*j := by unfold r; omega
  have hE : E+r = d*(2*j)+d := by
    unfold E
    have := final_clock h2 hj
    omega
  have ep : 0 < E := by unfold E; omega
  have eh : a (d-1) E = 1 := early d j h2 hh.1 hh.2 (by omega)
  have hhigh := high (c := 2*j) (z := d-r) h2 ep (by omega)
    (by omega) eh (by omega) r (by omega) (by omega)
  have hlow := low (c := 2*j) (z := d+r+2-2*j) h2 (by omega) (by omega)
    (by omega) hhigh (by omega) (d-(2*j+1)) (by omega) (by omega)
  have ht : T d (j+1) = T d j + (2*d-1) := by unfold T; rw [Nat.succ_mul]; omega
  have hshift : T d (j+1)-1 = E+2*r+2+2*(d-(2*j+1))+1 := by unfold E; omega
  rw [← hshift] at hlow
  refine ⟨hlow, ?_⟩
  have hlast : a (d-1) (T d (j+1)-1) = d*0+1 := by simpa
  have h := reflect h2 (by omega) (by omega) (by omega) hlast
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T d (j+1))] at h
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ T d (j+1))] using h

/-- For any fixed m and requested number of hits, a linear lower bound on
the divisor suffices. The common difference of these hit indices is 2*d-1. -/
theorem many (d m k : ℕ) (hm : 1 ≤ m) (h : 3*(m+k) ≤ d) :
    ∃ b : ℕ, 0 < b ∧ ∀ j ≤ k, a (d-1) (b + j*(2*d-1)) = m := by
  refine ⟨T d m + 2*(m-1), by unfold T; omega, ?_⟩
  intro j hj
  have hi := block_prefix d (m+j) m (by omega) hm (by omega) (by omega) (by omega)
  rw [show T d m + 2*(m-1)+j*(2*d-1) = T d (m+j)+2*(m-1) by
        unfold T; rw [Nat.add_mul]; omega]
  exact hi


-- Rows correspond to divisors 2 through 41, columns to values 1 through 10.
-- All indices are checked against the original recurrence in small.
private def witness (i j : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let table : List (List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
    [(1,2,4,7,10), (3,6,9,15,20), (28,36,89,102,114), (5,14,19,48,58), (12,149,159,168,262), (27,35,88,101,113), (8,45,55,119,230), (13,18,47,57,66), (32,76,82,259,289), (11,148,158,167,261)],
    [(1,2,6,11,27), (3,4,8,13,24), (5,10,26,30,35), (15,17,39,42,51), (19,21,60,115,132), (7,23,62,134,164), (9,83,193,275,548), (85,195,212,220,226), (29,90,105,120,197), (281,296,305,378,821)],
    [(1,2,8,15,20), (3,4,10,17,35), (5,6,12,37,47), (7,14,19,39,49), (22,28,99,324,328), (24,30,101,104,119), (26,32,106,121,143), (9,34,123,131,145), (11,552,560,570,616), (13,42,160,572,624)],
    [(1,2,10,19,28), (3,4,12,21,30), (5,6,14,32,57), (7,8,16,23,25), (9,18,27,79,97), (34,38,154,159,178), (36,40,44,156,161), (42,46,50,182,187), (48,52,208,213,222), (11,54,63,224,232)],
    [(1,2,12,23,34), (3,4,14,25,36), (5,6,16,38,68), (7,8,18,27,29), (9,10,20,31,94), (11,22,33,40,119), (45,53,251,258,261), (47,55,57,253,263), (49,59,265,300,331), (51,61,72,267,302)],
    [(1,2,14,27,40), (3,4,16,29,42), (5,6,18,44,56), (7,8,20,31,33), (9,10,22,35,60), (11,12,24,37,46), (13,26,39,48,51), (62,66,396,405,432), (64,68,76,398,407), (70,78,82,400,436)],
    [(1,2,16,31,46), (3,4,18,33,48), (5,6,20,50,65), (7,8,22,35,37), (9,10,24,39,139), (11,12,26,41,52), (13,14,28,43,54), (15,30,45,60,69), (76,86,573,584,587), (78,88,92,575,589)],
    [(1,2,18,35,52), (3,4,20,37,54), (5,6,22,56,73), (7,8,24,39,41), (9,10,26,43,93), (11,12,28,45,58), (13,14,30,47,60), (15,16,32,49,66), (17,34,51,68,79), (97,103,799,810,815)],
    [(1,2,20,39,58), (3,4,22,41,60), (5,6,24,62,81), (7,8,26,43,45), (9,10,28,47,103), (11,12,30,49,64), (13,14,32,51,66), (15,16,34,53,72), (17,18,36,55,74), (19,38,57,76,89)],
    [(1,2,22,43,64), (3,4,24,45,66), (5,6,26,68,89), (7,8,28,47,49), (9,10,30,51,114), (11,12,32,53,70), (13,14,34,55,72), (15,16,36,57,78), (17,18,38,59,80), (19,20,40,61,82)],
    [(1,2,24,47,70), (3,4,26,49,72), (5,6,28,74,97), (7,8,30,51,53), (9,10,32,55,124), (11,12,34,57,76), (13,14,36,59,78), (15,16,38,61,84), (17,18,40,63,86), (19,20,42,65,88)],
    [(1,2,26,51,76), (3,4,28,53,78), (5,6,30,80,105), (7,8,32,55,57), (9,10,34,59,134), (11,12,36,61,82), (13,14,38,63,84), (15,16,40,65,90), (17,18,42,67,92), (19,20,44,69,94)],
    [(1,2,28,55,82), (3,4,30,57,84), (5,6,32,86,113), (7,8,34,59,61), (9,10,36,63,144), (11,12,38,65,88), (13,14,40,67,90), (15,16,42,69,96), (17,18,44,71,98), (19,20,46,73,100)],
    [(1,2,30,59,88), (3,4,32,61,90), (5,6,34,92,121), (7,8,36,63,65), (9,10,38,67,154), (11,12,40,69,94), (13,14,42,71,96), (15,16,44,73,102), (17,18,46,75,104), (19,20,48,77,106)],
    [(1,2,32,63,94), (3,4,34,65,96), (5,6,36,98,129), (7,8,38,67,69), (9,10,40,71,164), (11,12,42,73,100), (13,14,44,75,102), (15,16,46,77,108), (17,18,48,79,110), (19,20,50,81,112)],
    [(1,2,34,67,100), (3,4,36,69,102), (5,6,38,104,137), (7,8,40,71,73), (9,10,42,75,174), (11,12,44,77,106), (13,14,46,79,108), (15,16,48,81,114), (17,18,50,83,116), (19,20,52,85,118)],
    [(1,2,36,71,106), (3,4,38,73,108), (5,6,40,110,145), (7,8,42,75,77), (9,10,44,79,184), (11,12,46,81,112), (13,14,48,83,114), (15,16,50,85,120), (17,18,52,87,122), (19,20,54,89,124)],
    [(1,2,38,75,112), (3,4,40,77,114), (5,6,42,116,153), (7,8,44,79,81), (9,10,46,83,194), (11,12,48,85,118), (13,14,50,87,120), (15,16,52,89,126), (17,18,54,91,128), (19,20,56,93,130)],
    [(1,2,40,79,118), (3,4,42,81,120), (5,6,44,122,161), (7,8,46,83,85), (9,10,48,87,204), (11,12,50,89,124), (13,14,52,91,126), (15,16,54,93,132), (17,18,56,95,134), (19,20,58,97,136)],
    [(1,2,42,83,124), (3,4,44,85,126), (5,6,46,128,169), (7,8,48,87,89), (9,10,50,91,214), (11,12,52,93,130), (13,14,54,95,132), (15,16,56,97,138), (17,18,58,99,140), (19,20,60,101,142)],
    [(1,2,44,87,130), (3,4,46,89,132), (5,6,48,134,177), (7,8,50,91,93), (9,10,52,95,224), (11,12,54,97,136), (13,14,56,99,138), (15,16,58,101,144), (17,18,60,103,146), (19,20,62,105,148)],
    [(1,2,46,91,136), (3,4,48,93,138), (5,6,50,140,185), (7,8,52,95,97), (9,10,54,99,234), (11,12,56,101,142), (13,14,58,103,144), (15,16,60,105,150), (17,18,62,107,152), (19,20,64,109,154)],
    [(1,2,48,95,142), (3,4,50,97,144), (5,6,52,146,193), (7,8,54,99,101), (9,10,56,103,244), (11,12,58,105,148), (13,14,60,107,150), (15,16,62,109,156), (17,18,64,111,158), (19,20,66,113,160)],
    [(1,2,50,99,148), (3,4,52,101,150), (5,6,54,152,201), (7,8,56,103,105), (9,10,58,107,254), (11,12,60,109,154), (13,14,62,111,156), (15,16,64,113,162), (17,18,66,115,164), (19,20,68,117,166)],
    [(1,2,52,103,154), (3,4,54,105,156), (5,6,56,158,209), (7,8,58,107,109), (9,10,60,111,264), (11,12,62,113,160), (13,14,64,115,162), (15,16,66,117,168), (17,18,68,119,170), (19,20,70,121,172)],
    [(1,2,54,107,160), (3,4,56,109,162), (5,6,58,164,217), (7,8,60,111,113), (9,10,62,115,274), (11,12,64,117,166), (13,14,66,119,168), (15,16,68,121,174), (17,18,70,123,176), (19,20,72,125,178)],
    [(1,2,56,111,166), (3,4,58,113,168), (5,6,60,170,225), (7,8,62,115,117), (9,10,64,119,284), (11,12,66,121,172), (13,14,68,123,174), (15,16,70,125,180), (17,18,72,127,182), (19,20,74,129,184)],
    [(1,2,58,115,172), (3,4,60,117,174), (5,6,62,176,233), (7,8,64,119,121), (9,10,66,123,294), (11,12,68,125,178), (13,14,70,127,180), (15,16,72,129,186), (17,18,74,131,188), (19,20,76,133,190)],
    [(1,2,60,119,178), (3,4,62,121,180), (5,6,64,182,241), (7,8,66,123,125), (9,10,68,127,304), (11,12,70,129,184), (13,14,72,131,186), (15,16,74,133,192), (17,18,76,135,194), (19,20,78,137,196)],
    [(1,2,62,123,184), (3,4,64,125,186), (5,6,66,188,249), (7,8,68,127,129), (9,10,70,131,314), (11,12,72,133,190), (13,14,74,135,192), (15,16,76,137,198), (17,18,78,139,200), (19,20,80,141,202)],
    [(1,2,64,127,190), (3,4,66,129,192), (5,6,68,194,257), (7,8,70,131,133), (9,10,72,135,324), (11,12,74,137,196), (13,14,76,139,198), (15,16,78,141,204), (17,18,80,143,206), (19,20,82,145,208)],
    [(1,2,66,131,196), (3,4,68,133,198), (5,6,70,200,265), (7,8,72,135,137), (9,10,74,139,334), (11,12,76,141,202), (13,14,78,143,204), (15,16,80,145,210), (17,18,82,147,212), (19,20,84,149,214)],
    [(1,2,68,135,202), (3,4,70,137,204), (5,6,72,206,273), (7,8,74,139,141), (9,10,76,143,344), (11,12,78,145,208), (13,14,80,147,210), (15,16,82,149,216), (17,18,84,151,218), (19,20,86,153,220)],
    [(1,2,70,139,208), (3,4,72,141,210), (5,6,74,212,281), (7,8,76,143,145), (9,10,78,147,354), (11,12,80,149,214), (13,14,82,151,216), (15,16,84,153,222), (17,18,86,155,224), (19,20,88,157,226)],
    [(1,2,72,143,214), (3,4,74,145,216), (5,6,76,218,289), (7,8,78,147,149), (9,10,80,151,364), (11,12,82,153,220), (13,14,84,155,222), (15,16,86,157,228), (17,18,88,159,230), (19,20,90,161,232)],
    [(1,2,74,147,220), (3,4,76,149,222), (5,6,78,224,297), (7,8,80,151,153), (9,10,82,155,374), (11,12,84,157,226), (13,14,86,159,228), (15,16,88,161,234), (17,18,90,163,236), (19,20,92,165,238)],
    [(1,2,76,151,226), (3,4,78,153,228), (5,6,80,230,305), (7,8,82,155,157), (9,10,84,159,384), (11,12,86,161,232), (13,14,88,163,234), (15,16,90,165,240), (17,18,92,167,242), (19,20,94,169,244)],
    [(1,2,78,155,232), (3,4,80,157,234), (5,6,82,236,313), (7,8,84,159,161), (9,10,86,163,394), (11,12,88,165,238), (13,14,90,167,240), (15,16,92,169,246), (17,18,94,171,248), (19,20,96,173,250)],
    [(1,2,80,159,238), (3,4,82,161,240), (5,6,84,242,321), (7,8,86,163,165), (9,10,88,167,404), (11,12,90,169,244), (13,14,92,171,246), (15,16,94,173,252), (17,18,96,175,254), (19,20,98,177,256)],
    [(1,2,82,163,244), (3,4,84,165,246), (5,6,86,248,329), (7,8,88,167,169), (9,10,90,171,414), (11,12,92,173,250), (13,14,94,175,252), (15,16,96,177,258), (17,18,98,179,260), (19,20,100,181,262)]]
  (table.getD i []).getD j (0,0,0,0,0)

private def valid (d m : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (p,q,r,s,t) := w
  0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t ≤ 274*d ∧
  a (d-1) p = m ∧ a (d-1) q = m ∧ a (d-1) r = m ∧ a (d-1) s = m ∧ a (d-1) t = m

private instance decValid (d m : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (valid d m w) := by
  unfold valid
  dsimp only
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem small : ∀ i : Fin 40, ∀ j : Fin 10,
    valid (i.val+2) (j.val+1) (witness i.val j.val) := by decide +kernel

theorem five_hits (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (hm' : m ≤ 10) :
    ∃ p q r s t : ℕ, 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t ≤ 274*d ∧
      a (d-1) p = m ∧ a (d-1) q = m ∧ a (d-1) r = m ∧ a (d-1) s = m ∧ a (d-1) t = m := by
  by_cases h : d < 42
  · have hs := small ⟨d-2, by omega⟩ ⟨m-1, by omega⟩
    simp only [Nat.sub_add_cancel hd, Nat.sub_add_cancel hm] at hs
    generalize witness (d-2) (m-1) = w at hs
    obtain ⟨p,q,r,s,t⟩ := w
    exact ⟨p,q,r,s,t,hs⟩
  let b := T d m + 2*(m-1)
  have he (j : ℕ) (hj : j ≤ 4) : a (d-1) (b + j*(2*d-1)) = m := by
    unfold b
    rw [show T d m+2*(m-1)+j*(2*d-1) = T d (m+j)+2*(m-1) by
          unfold T; rw [Nat.add_mul]; omega]
    exact block_prefix d _ _ hd hm (by omega) (by omega) (by omega)
  have hb : b ≤ 20*d+21 := by
    unfold b T
    have := Nat.mul_le_mul_right (2*d-1) hm'
    omega
  have hp : 0 < b := by unfold b T; omega
  exact ⟨b + 0*(2*d-1),b + 1*(2*d-1),b + 2*(2*d-1),b + 3*(2*d-1),b + 4*(2*d-1),by omega,by omega,by omega,by omega,by omega,by omega,
    he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)⟩


set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem before : ∀ i : Fin 821, a 2 i.val = 10 →
    i.val = 281 ∨ i.val = 296 ∨ i.val = 305 ∨ i.val = 378 := by decide +kernel

/-- 274 is the smallest integral uniform multiplier in five_hits. -/
theorem sharp (C : ℕ) (h : ∀ d m : ℕ, 2 ≤ d → 1 ≤ m → m ≤ 10 →
    ∃ p q r s t : ℕ, 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t ≤ C*d ∧
      a (d-1) p = m ∧ a (d-1) q = m ∧ a (d-1) r = m ∧ a (d-1) s = m ∧ a (d-1) t = m) :
    274 ≤ C := by
  by_contra! hC
  obtain ⟨p,q,r,s,t,_,hp,hq,hr,hs,ht,xp,xq,xr,xs,xt⟩ := h 3 10 (by decide) (by decide) (by decide)
  have hits (n : ℕ) (hn : n < 821) (ha : a 2 n = 10) :
      n = 281 ∨ n = 296 ∨ n = 305 ∨ n = 378 := before ⟨n,hn⟩ ha
  have p1 := hits p (by omega) xp
  have q1 := hits q (by omega) xq
  have r1 := hits r (by omega) xr
  have s1 := hits s (by omega) xs
  have t1 := hits t (by omega) xt
  omega

/-- Only finitely many divisors need testing at any fixed target and cutoff. -/
theorem diagonal :
    (∀ i : ℕ, 1 ≤ i → ∀ m : ℕ, 1 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a i n = m}) ↔
    ∀ h d m : ℕ, 2 ≤ d → (2*d ≤ h ∨ d+4 < 3*m) → 1 ≤ m → m ≤ h →
      ∃ n : ℕ, h < n ∧ a (d-1) n = m := by
  constructor
  · intro hinf h d m hd _ hm _
    have hi := hinf (d-1) (by omega) m hm
    by_contra! no
    apply hi
    apply (Set.finite_Iic h).subset
    intro n hn
    exact le_of_not_gt fun hlt => no n hlt hn.2
  · intro test i hi m hm
    apply Set.infinite_of_forall_exists_gt
    intro L
    let h := L+m
    by_cases small_d : 2*(i+1) ≤ h ∨ i+1+4 < 3*m
    · obtain ⟨n,hn,ha⟩ := test h (i+1) m (by omega) small_d hm (by unfold h; omega)
      exact ⟨n,⟨by unfold h at hn; omega,ha⟩,by unfold h at hn; omega⟩
    have hit := block_prefix (i+1) m m (by omega) hm le_rfl (by omega) (by omega)
    have hmul := Nat.mul_le_mul_right (2*(i+1)-1) hm
    rw [one_mul] at hmul
    refine ⟨T (i+1) m + 2*(m-1), ⟨?_,hit⟩, ?_⟩ <;> unfold T <;> omega

/-- Uniform k hits for all targets through M when the divisor is large enough. -/
theorem rectangle (d M k m : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hmM : m ≤ M) (h : 3*(M+k-1) ≤ d+4) :
    ∃ b : ℕ, 0 < b ∧ ∀ r < k,
      b + r*(2*d-1) + k ≤ 2*(M+k-1)*d + M ∧ a (d-1) (b + r*(2*d-1)) = m := by
  refine ⟨T d m + 2*(m-1), by unfold T; omega, ?_⟩
  intro r hr
  rw [show T d m + 2*(m-1)+r*(2*d-1) = T d (m+r)+2*(m-1) by
        unfold T; rw [Nat.add_mul]; omega]
  refine ⟨?_, block_prefix d (m+r) m hd hm (by omega) (by omega) (by omega)⟩
  have hb := Nat.mul_le_mul_right (2*d-1) (show m+r ≤ M+k-1 by omega)
  have he := clock_eq hd (show 1 ≤ M+k-1 by omega)
  have he' : d*(2*(M+k-1)-1)+d = 2*(M+k-1)*d := by
    rw [← Nat.mul_succ, show (2*(M+k-1)-1).succ = 2*(M+k-1) by omega, mul_comm]
  rw [he'] at he
  unfold T at he ⊢
  omega

end AlkanReturn
