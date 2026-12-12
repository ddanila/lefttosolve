import Mathlib

/-! Exact certificates for MO 242171. Bit i of column j is one for a
near pair. A and B realize the matrix, C and E its bipartite complement.
The negative certificate rules out the line scores of reduction R1. -/

namespace Pappus

abbrev I := Fin 9
abbrev J := Fin 46

def D (u a : I → ℝ) (i j k : I) :=
  (u j-u i)*(a k-a i) - (u k-u i)*(a j-a i)

lemma direction {a b c d s t u v w z : ℝ}
    (h : u ≤ z)
    (a1 : 0 < a+s+u*w) (d1 : d+s+z*w < 0)
    (a2 : a+t+u*v < 0) (d2 : 0 < d+t+z*v)
    {x y : ℝ}
    (b1 : 0 < b+s+x*w) (c1 : c+s+y*w < 0)
    (b2 : b+t+x*v < 0) (c2 : 0 < c+t+y*v) : x < y := by
  have hw : w < v := by
    by_contra! h'
    linarith only [a1,d1,a2,d2,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  by_contra! h'
  linarith only [b1,c1,b2,c2,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hw.le)]

lemma valley {u a : I → ℝ} {i j k : I} (s v : ℝ)
    (h : u i < u j) (g : u j < u k)
    (x : 0 < a i+s+u i*v) (y : a j+s+u j*v < 0)
    (z : 0 < a k+s+u k*v) : 0 < D u a i j k := by
  unfold D
  linarith only [mul_pos (sub_pos.mpr g) x, mul_pos (sub_pos.mpr h) z,
    mul_neg_of_pos_of_neg (sub_pos.mpr (h.trans g)) y]

lemma peak {u a : I → ℝ} {i j k : I} (s v : ℝ)
    (h : u i < u j) (g : u j < u k)
    (x : a i+s+u i*v < 0) (y : 0 < a j+s+u j*v)
    (z : a k+s+u k*v < 0) : 0 < -D u a i j k := by
  unfold D
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr g) x,
    mul_neg_of_pos_of_neg (sub_pos.mpr h) z, mul_pos (sub_pos.mpr (h.trans g)) y]

lemma factor {x y z w r t : ℝ} (h : x*y = z*w + r*t)
    (p : 0 < z) (q : 0 < w) (a : 0 < r) (b : 0 < t) :
    0 < z*w ∧ z*w < x*y := ⟨mul_pos p q, by rw [h]; exact lt_add_of_pos_right _ (mul_pos a b)⟩

lemma combine {x y z w : ℝ} (h : 0 < x ∧ x < y) (k : 0 < z ∧ z < w) :
    0 < x*z ∧ x*z < y*w :=
  ⟨mul_pos h.1 k.1, mul_lt_mul h.2 k.2.le k.1 (h.1.trans h.2).le⟩

def codes : J → ℕ := ![511, 255, 127, 63, 31, 15, 7, 3, 1, 0, 11, 9, 13, 191, 159, 223, 143, 8, 141, 157, 479, 12, 140, 136, 221, 477, 413, 397, 396, 412, 392, 476, 478, 510, 508, 128, 384, 256, 408, 472, 456, 504, 448, 488, 480, 496]

def near (i : I) (j : J) := (codes j).testBit i.val

def Scores (u a : I → ℝ) (v b : J → ℝ) : Prop :=
  ∀ i j, (near i j = true → 0 < a i+b j+u i*v j) ∧
         (near i j = false → a i+b j+u i*v j < 0)

set_option maxHeartbeats 8000000 in
theorem oriented (u a : I → ℝ) (v b : J → ℝ) (hu : u 0 ≤ u 8)
    (H : Scores u a v b) : False := by
  have pos := fun i j => (H i j).1
  have neg := fun i j => (H i j).2
  -- Opposite prefix and suffix columns force the slope order.
  have c01 : u 0 < u 1 := direction hu
    (pos 0 8 (by decide)) (neg 8 8 (by decide)) (neg 0 33 (by decide)) (pos 8 33 (by decide))
    (pos 0 8 (by decide)) (neg 1 8 (by decide)) (neg 0 33 (by decide)) (pos 1 33 (by decide))
  have c12 : u 1 < u 2 := direction hu
    (pos 0 7 (by decide)) (neg 8 7 (by decide)) (neg 0 34 (by decide)) (pos 8 34 (by decide))
    (pos 1 7 (by decide)) (neg 2 7 (by decide)) (neg 1 34 (by decide)) (pos 2 34 (by decide))
  have c23 : u 2 < u 3 := direction hu
    (pos 0 6 (by decide)) (neg 8 6 (by decide)) (neg 0 41 (by decide)) (pos 8 41 (by decide))
    (pos 2 6 (by decide)) (neg 3 6 (by decide)) (neg 2 41 (by decide)) (pos 3 41 (by decide))
  have c34 : u 3 < u 4 := direction hu
    (pos 0 5 (by decide)) (neg 8 5 (by decide)) (neg 0 45 (by decide)) (pos 8 45 (by decide))
    (pos 3 5 (by decide)) (neg 4 5 (by decide)) (neg 3 45 (by decide)) (pos 4 45 (by decide))
  have c45 : u 4 < u 5 := direction hu
    (pos 0 4 (by decide)) (neg 8 4 (by decide)) (neg 0 44 (by decide)) (pos 8 44 (by decide))
    (pos 4 4 (by decide)) (neg 5 4 (by decide)) (neg 4 44 (by decide)) (pos 5 44 (by decide))
  have c56 : u 5 < u 6 := direction hu
    (pos 0 3 (by decide)) (neg 8 3 (by decide)) (neg 0 42 (by decide)) (pos 8 42 (by decide))
    (pos 5 3 (by decide)) (neg 6 3 (by decide)) (neg 5 42 (by decide)) (pos 6 42 (by decide))
  have c67 : u 6 < u 7 := direction hu
    (pos 0 2 (by decide)) (neg 8 2 (by decide)) (neg 0 36 (by decide)) (pos 8 36 (by decide))
    (pos 6 2 (by decide)) (neg 7 2 (by decide)) (neg 6 36 (by decide)) (pos 7 36 (by decide))
  have c78 : u 7 < u 8 := direction hu
    (pos 0 1 (by decide)) (neg 8 1 (by decide)) (neg 0 37 (by decide)) (pos 8 37 (by decide))
    (pos 7 1 (by decide)) (neg 8 1 (by decide)) (neg 7 37 (by decide)) (pos 8 37 (by decide))
  have c02 := c01.trans c12
  have c03 := c02.trans c23
  have c04 := c03.trans c34
  have c05 := c04.trans c45
  have c06 := c05.trans c56
  have c07 := c06.trans c67
  have c08 := c07.trans c78
  have c13 := c12.trans c23
  have c14 := c13.trans c34
  have c15 := c14.trans c45
  have c16 := c15.trans c56
  have c17 := c16.trans c67
  have c18 := c17.trans c78
  have c24 := c23.trans c34
  have c25 := c24.trans c45
  have c26 := c25.trans c56
  have c27 := c26.trans c67
  have c28 := c27.trans c78
  have c35 := c34.trans c45
  have c36 := c35.trans c56
  have c37 := c36.trans c67
  have c38 := c37.trans c78
  have c46 := c45.trans c56
  have c47 := c46.trans c67
  have c48 := c47.trans c78
  have c57 := c56.trans c67
  have c58 := c57.trans c78
  have c68 := c67.trans c78
  -- The middle bit of a separated triple forces its determinant sign.
  have h012 : 0 < (D u a 0 1 2) := valley (b 12) (v 12) c01 c12
    (pos 0 12 (by decide)) (neg 1 12 (by decide)) (pos 2 12 (by decide))
  have h015 : 0 < (-D u a 0 1 5) := peak (b 32) (v 32) c01 c15
    (neg 0 32 (by decide)) (pos 1 32 (by decide)) (neg 5 32 (by decide))
  have h016 : 0 < (D u a 0 1 6) := valley (b 24) (v 24) c01 c16
    (pos 0 24 (by decide)) (neg 1 24 (by decide)) (pos 6 24 (by decide))
  have h023 : 0 < (D u a 0 2 3) := valley (b 10) (v 10) c02 c23
    (pos 0 10 (by decide)) (neg 2 10 (by decide)) (pos 3 10 (by decide))
  have h024 : 0 < (-D u a 0 2 4) := peak (b 21) (v 21) c02 c24
    (neg 0 21 (by decide)) (pos 2 21 (by decide)) (neg 4 21 (by decide))
  have h025 : 0 < (-D u a 0 2 5) := peak (b 21) (v 21) c02 c25
    (neg 0 21 (by decide)) (pos 2 21 (by decide)) (neg 5 21 (by decide))
  have h026 : 0 < (-D u a 0 2 6) := peak (b 21) (v 21) c02 c26
    (neg 0 21 (by decide)) (pos 2 21 (by decide)) (neg 6 21 (by decide))
  have h027 : 0 < (-D u a 0 2 7) := peak (b 21) (v 21) c02 c27
    (neg 0 21 (by decide)) (pos 2 21 (by decide)) (neg 7 21 (by decide))
  have h028 : 0 < (-D u a 0 2 8) := peak (b 21) (v 21) c02 c28
    (neg 0 21 (by decide)) (pos 2 21 (by decide)) (neg 8 21 (by decide))
  have h037 : 0 < (-D u a 0 3 7) := peak (b 17) (v 17) c03 c37
    (neg 0 17 (by decide)) (pos 3 17 (by decide)) (neg 7 17 (by decide))
  have h046 : 0 < (-D u a 0 4 6) := peak (b 29) (v 29) c04 c46
    (neg 0 29 (by decide)) (pos 4 29 (by decide)) (neg 6 29 (by decide))
  have h047 : 0 < (D u a 0 4 7) := valley (b 16) (v 16) c04 c47
    (pos 0 16 (by decide)) (neg 4 16 (by decide)) (pos 7 16 (by decide))
  have h048 : 0 < (D u a 0 4 8) := valley (b 27) (v 27) c04 c48
    (pos 0 27 (by decide)) (neg 4 27 (by decide)) (pos 8 27 (by decide))
  have h056 : 0 < (D u a 0 5 6) := valley (b 15) (v 15) c05 c56
    (pos 0 15 (by decide)) (neg 5 15 (by decide)) (pos 6 15 (by decide))
  have h057 : 0 < (D u a 0 5 7) := valley (b 14) (v 14) c05 c57
    (pos 0 14 (by decide)) (neg 5 14 (by decide)) (pos 7 14 (by decide))
  have h067 : 0 < (D u a 0 6 7) := valley (b 13) (v 13) c06 c67
    (pos 0 13 (by decide)) (neg 6 13 (by decide)) (pos 7 13 (by decide))
  have h068 : 0 < (D u a 0 6 8) := valley (b 26) (v 26) c06 c68
    (pos 0 26 (by decide)) (neg 6 26 (by decide)) (pos 8 26 (by decide))
  have h078 : 0 < (-D u a 0 7 8) := peak (b 22) (v 22) c07 c78
    (neg 0 22 (by decide)) (pos 7 22 (by decide)) (neg 8 22 (by decide))
  have h123 : 0 < (D u a 1 2 3) := valley (b 10) (v 10) c12 c23
    (pos 1 10 (by decide)) (neg 2 10 (by decide)) (pos 3 10 (by decide))
  have h125 : 0 < (-D u a 1 2 5) := peak (b 12) (v 12) c12 c25
    (neg 1 12 (by decide)) (pos 2 12 (by decide)) (neg 5 12 (by decide))
  have h126 : 0 < (-D u a 1 2 6) := peak (b 12) (v 12) c12 c26
    (neg 1 12 (by decide)) (pos 2 12 (by decide)) (neg 6 12 (by decide))
  have h137 : 0 < (-D u a 1 3 7) := peak (b 11) (v 11) c13 c37
    (neg 1 11 (by decide)) (pos 3 11 (by decide)) (neg 7 11 (by decide))
  have h145 : 0 < (-D u a 1 4 5) := peak (b 19) (v 19) c14 c45
    (neg 1 19 (by decide)) (pos 4 19 (by decide)) (neg 5 19 (by decide))
  have h156 : 0 < (D u a 1 5 6) := valley (b 15) (v 15) c15 c56
    (pos 1 15 (by decide)) (neg 5 15 (by decide)) (pos 6 15 (by decide))
  have h157 : 0 < (D u a 1 5 7) := valley (b 14) (v 14) c15 c57
    (pos 1 14 (by decide)) (neg 5 14 (by decide)) (pos 7 14 (by decide))
  have h167 : 0 < (D u a 1 6 7) := valley (b 13) (v 13) c16 c67
    (pos 1 13 (by decide)) (neg 6 13 (by decide)) (pos 7 13 (by decide))
  have h168 : 0 < (-D u a 1 6 8) := peak (b 24) (v 24) c16 c68
    (neg 1 24 (by decide)) (pos 6 24 (by decide)) (neg 8 24 (by decide))
  have h235 : 0 < (-D u a 2 3 5) := peak (b 10) (v 10) c23 c35
    (neg 2 10 (by decide)) (pos 3 10 (by decide)) (neg 5 10 (by decide))
  have h237 : 0 < (-D u a 2 3 7) := peak (b 10) (v 10) c23 c37
    (neg 2 10 (by decide)) (pos 3 10 (by decide)) (neg 7 10 (by decide))
  have h245 : 0 < (-D u a 2 4 5) := peak (b 38) (v 38) c24 c45
    (neg 2 38 (by decide)) (pos 4 38 (by decide)) (neg 5 38 (by decide))
  have h246 : 0 < (-D u a 2 4 6) := peak (b 38) (v 38) c24 c46
    (neg 2 38 (by decide)) (pos 4 38 (by decide)) (neg 6 38 (by decide))
  have h247 : 0 < (D u a 2 4 7) := valley (b 16) (v 16) c24 c47
    (pos 2 16 (by decide)) (neg 4 16 (by decide)) (pos 7 16 (by decide))
  have h248 : 0 < (D u a 2 4 8) := valley (b 27) (v 27) c24 c48
    (pos 2 27 (by decide)) (neg 4 27 (by decide)) (pos 8 27 (by decide))
  have h256 : 0 < (D u a 2 5 6) := valley (b 15) (v 15) c25 c56
    (pos 2 15 (by decide)) (neg 5 15 (by decide)) (pos 6 15 (by decide))
  have h257 : 0 < (D u a 2 5 7) := valley (b 14) (v 14) c25 c57
    (pos 2 14 (by decide)) (neg 5 14 (by decide)) (pos 7 14 (by decide))
  have h345 : 0 < (D u a 3 4 5) := valley (b 43) (v 43) c34 c45
    (pos 3 43 (by decide)) (neg 4 43 (by decide)) (pos 5 43 (by decide))
  have h346 : 0 < (D u a 3 4 6) := valley (b 40) (v 40) c34 c46
    (pos 3 40 (by decide)) (neg 4 40 (by decide)) (pos 6 40 (by decide))
  have h347 : 0 < (D u a 3 4 7) := valley (b 16) (v 16) c34 c47
    (pos 3 16 (by decide)) (neg 4 16 (by decide)) (pos 7 16 (by decide))
  have h348 : 0 < (D u a 3 4 8) := valley (b 27) (v 27) c34 c48
    (pos 3 27 (by decide)) (neg 4 27 (by decide)) (pos 8 27 (by decide))
  have h356 : 0 < (D u a 3 5 6) := valley (b 15) (v 15) c35 c56
    (pos 3 15 (by decide)) (neg 5 15 (by decide)) (pos 6 15 (by decide))
  have h357 : 0 < (D u a 3 5 7) := valley (b 14) (v 14) c35 c57
    (pos 3 14 (by decide)) (neg 5 14 (by decide)) (pos 7 14 (by decide))
  have h367 : 0 < (D u a 3 6 7) := valley (b 13) (v 13) c36 c67
    (pos 3 13 (by decide)) (neg 6 13 (by decide)) (pos 7 13 (by decide))
  have h368 : 0 < (D u a 3 6 8) := valley (b 26) (v 26) c36 c68
    (pos 3 26 (by decide)) (neg 6 26 (by decide)) (pos 8 26 (by decide))
  have h378 : 0 < (-D u a 3 7 8) := peak (b 35) (v 35) c37 c78
    (neg 3 35 (by decide)) (pos 7 35 (by decide)) (neg 8 35 (by decide))
  have h456 : 0 < (D u a 4 5 6) := valley (b 15) (v 15) c45 c56
    (pos 4 15 (by decide)) (neg 5 15 (by decide)) (pos 6 15 (by decide))
  have h457 : 0 < (D u a 4 5 7) := valley (b 14) (v 14) c45 c57
    (pos 4 14 (by decide)) (neg 5 14 (by decide)) (pos 7 14 (by decide))
  have h467 : 0 < (D u a 4 6 7) := valley (b 13) (v 13) c46 c67
    (pos 4 13 (by decide)) (neg 6 13 (by decide)) (pos 7 13 (by decide))
  have h468 : 0 < (D u a 4 6 8) := valley (b 26) (v 26) c46 c68
    (pos 4 26 (by decide)) (neg 6 26 (by decide)) (pos 8 26 (by decide))
  have h478 : 0 < (-D u a 4 7 8) := peak (b 16) (v 16) c47 c78
    (neg 4 16 (by decide)) (pos 7 16 (by decide)) (neg 8 16 (by decide))
  have h567 : 0 < (D u a 5 6 7) := valley (b 13) (v 13) c56 c67
    (pos 5 13 (by decide)) (neg 6 13 (by decide)) (pos 7 13 (by decide))
  have h678 : 0 < (-D u a 6 7 8) := peak (b 13) (v 13) c67 c78
    (neg 6 13 (by decide)) (pos 7 13 (by decide)) (neg 8 13 (by decide))
  -- Each identity gives one strict product inequality.
  have f0 := factor (show (D u a 0 5 7)*(-D u a 0 2 6) =
      (-D u a 0 2 5)*(D u a 0 6 7) + (-D u a 0 2 7)*(D u a 0 5 6) by unfold D; ring)
    h025 h067 h027 h056
  have f1 := factor (show (D u a 0 6 7)*(-D u a 0 2 8) =
      (-D u a 0 7 8)*(-D u a 0 2 6) + (-D u a 0 2 7)*(D u a 0 6 8) by unfold D; ring)
    h078 h026 h027 h068
  have f2 := factor (show (D u a 0 6 8)*(-D u a 0 2 4) =
      (-D u a 0 2 8)*(-D u a 0 4 6) + (-D u a 0 2 6)*(D u a 0 4 8) by unfold D; ring)
    h028 h046 h026 h048
  have f3 := factor (show (D u a 0 1 2)*(D u a 1 5 6) =
      (D u a 0 1 6)*(-D u a 1 2 5) + (-D u a 0 1 5)*(-D u a 1 2 6) by unfold D; ring)
    h016 h125 h015 h126
  have f4 := factor (show (D u a 1 5 7)*(D u a 4 5 6) =
      (D u a 1 5 6)*(D u a 4 5 7) + (-D u a 1 4 5)*(D u a 5 6 7) by unfold D; ring)
    h156 h457 h145 h567
  have f5 := factor (show (D u a 3 5 6)*(D u a 4 5 7) =
      (D u a 3 5 7)*(D u a 4 5 6) + (D u a 3 4 5)*(D u a 5 6 7) by unfold D; ring)
    h357 h456 h345 h567
  have f6 := factor (show (-D u a 2 3 5)*(D u a 4 5 6) =
      (D u a 3 5 6)*(-D u a 2 4 5) + (D u a 2 5 6)*(D u a 3 4 5) by unfold D; ring)
    h356 h245 h256 h345
  have f7 := factor (show (D u a 3 6 7)*(D u a 3 4 8) =
      (D u a 3 4 7)*(D u a 3 6 8) + (D u a 3 4 6)*(-D u a 3 7 8) by unfold D; ring)
    h347 h368 h346 h378
  have f8 := factor (show (-D u a 0 3 7)*(D u a 2 5 7) =
      (D u a 0 5 7)*(-D u a 2 3 7) + (-D u a 0 2 7)*(D u a 3 5 7) by unfold D; ring)
    h057 h237 h027 h357
  have f9 := factor (show (-D u a 0 7 8)*(D u a 3 4 7) =
      (-D u a 0 3 7)*(-D u a 4 7 8) + (D u a 0 4 7)*(-D u a 3 7 8) by unfold D; ring)
    h037 h478 h047 h378
  have f10 := factor (show (D u a 1 6 7)*(D u a 3 5 7) =
      (D u a 1 5 7)*(D u a 3 6 7) + (-D u a 1 3 7)*(D u a 5 6 7) by unfold D; ring)
    h157 h367 h137 h567
  have f11 := factor (show (D u a 3 6 8)*(-D u a 4 7 8) =
      (D u a 3 4 8)*(-D u a 6 7 8) + (-D u a 3 7 8)*(D u a 4 6 8) by unfold D; ring)
    h348 h678 h378 h468
  have f12 := factor (show (D u a 0 2 3)*(-D u a 1 2 5) =
      (D u a 0 1 2)*(-D u a 2 3 5) + (-D u a 0 2 5)*(D u a 1 2 3) by unfold D; ring)
    h012 h235 h025 h123
  have f13 := factor (show (-D u a 0 2 5)*(-D u a 2 3 7) =
      (D u a 0 2 3)*(D u a 2 5 7) + (-D u a 0 2 7)*(-D u a 2 3 5) by unfold D; ring)
    h023 h257 h027 h235
  have f14 := factor (show (-D u a 0 4 6)*(D u a 2 4 8) =
      (-D u a 0 2 4)*(D u a 4 6 8) + (D u a 0 4 8)*(-D u a 2 4 6) by unfold D; ring)
    h024 h468 h048 h246
  have f15 := factor (show (-D u a 2 4 5)*(D u a 4 6 7) =
      (D u a 4 5 6)*(D u a 2 4 7) + (-D u a 2 4 6)*(D u a 4 5 7) by unfold D; ring)
    h456 h247 h246 h457
  have f16 := factor (show (D u a 2 4 7)*(D u a 4 6 8) =
      (D u a 4 6 7)*(D u a 2 4 8) + (-D u a 2 4 6)*(-D u a 4 7 8) by unfold D; ring)
    h467 h248 h246 h478
  have f17 := factor (show (D u a 0 1 6)*(-D u a 6 7 8) =
      (D u a 0 6 8)*(D u a 1 6 7) + (D u a 0 6 7)*(-D u a 1 6 8) by unfold D; ring)
    h068 h167 h067 h168
  -- Every signed factor occurs equally often on both sides.
  have g0 := combine (combine f0 f1) (combine f2 f3)
  have g1 := combine (combine f4 f5) (combine f6 f7)
  have g2 := combine (combine f8 f9) (combine f10 f11)
  have g3 := combine (combine f12 f13) (combine f14 f15)
  have result := (combine (combine g0 g1) (combine (combine g2 g3) (combine f16 f17))).2
  exact result.ne (by ac_rfl)

theorem noScores (u a : I → ℝ) (v b : J → ℝ) (h : Scores u a v b) : False := by
  rcases le_total (u 0) (u 8) with h'|h'
  · exact oriented u a v b h' h
  · apply oriented (-u) a (-v) b (neg_le_neg h')
    simpa [Scores] using h


/-- Integer grid with unit distance 10^14. -/
abbrev Pt := ℤ × ℤ
def ds (p q : Pt) := (p.1-q.1)^2 + (p.2-q.2)^2
def unitSq : ℤ := 10^28

def A : I → Pt := ![
  (-33726027236495, 5857731732732),
  (-19263122226087, 1872758937235),
  (-17964314305097, 1951175435743),
  (-16257749067023, 2080058041560),
  (-6152847388980, 498140888445),
  (1067981786762, 6867109563),
  (2456585641826, 327664704504),
  (4561463552779, 853983935550),
  (33763743528030, 6622655940632)]

def B : J → Pt := ![
  (-25141474720104, 86932155772890),
  (-25141474720104, 91886486829645),
  (-25141474720104, 96392401539732),
  (-25141474720104, 96477535922842),
  (-25141474720104, 97594918393950),
  (-25141474720104, 100181711812362),
  (-25141474720104, 101688979114508),
  (-25141474720104, 101696559510954),
  (-25141474720104, 103594205965924),
  (-25141474720104, 105988577649513),
  (-24641197871559, 101728024961582),
  (-4024726784621, 101151926161244),
  (-3524114821639, 100764748208064),
  (-20747242466798, 97598332424093),
  (-4024726784621, 100296450222895),
  (-2220785371378, 100085494171285),
  (-3524114821639, 100495074387262),
  (-1867398026977, 100843174733854),
  (-1867401983963, 100526695943557),
  (-1349590021430, 100318960727461),
  (-1349588073998, 100116421294904),
  (-1867401983963, 100647119503093),
  (-1047977388218, 100438867937072),
  (-783757361018, 100588237902008),
  (-1349590021430, 100255203455881),
  (-783757361018, 100212822558182),
  (-1047977388218, 100316996713743),
  (-1047976186231, 100367757443434),
  (-783757361018, 100409082217892),
  (-783757361018, 100314943920860),
  (129663515909, 100514389908867),
  (129663515909, 100151526506347),
  (-6199454479, 100001097803506),
  (4741034104483, 98556071366978),
  (4741034104483, 99144212276475),
  (-1230944186, 100749838758025),
  (4741034104483, 100577695241434),
  (4741034104483, 101586129396977),
  (129720966023, 100300590989449),
  (2024725833084, 100082753353334),
  (2024725833084, 100244974341690),
  (4741034104483, 99594931225923),
  (4741034104483, 100120477775490),
  (4241025888092, 99956511496696),
  (4741034104483, 99921187175405),
  (4741034104483, 99876722280649)]

def C : I → Pt := ![
  (-20399460036777, 2102874658655),
  (9416147657173, 443665851604),
  (13905017284564, 791098719997),
  (16165658263145, 1043367024987),
  (16527677245872, 1238594467097),
  (16889847202139, 1435832656151),
  (17816380379209, 1484918106796),
  (18547273401373, 1529725563703),
  (20441472795364, 1959894327610)]

def E : J → Pt := ![
  (-31618645157163, 101971531111454),
  (12562847483609, 101499772849249),
  (12562847483609, 101348661451030),
  (12562847483609, 101344499441107),
  (12562847483609, 101251069171015),
  (12562847483609, 101069204450581),
  (12562847483609, 100880267969171),
  (12562847483609, 100588118103243),
  (12562847483609, 98454140534888),
  (-31618645157163, 86839892680673),
  (3945743289710, 100293927126487),
  (1028264611878, 99924801801500),
  (2026797826886, 100119393396220),
  (12062844069606, 101319264989163),
  (3608064995411, 100438959924037),
  (4008134529119, 100563685811030),
  (2026797826886, 100175955393328),
  (517194723315, 99851142049993),
  (517194747152, 99919737006331),
  (1325913605403, 100096120869611),
  (1325913605403, 100166548343333),
  (517194747152, 99890877770239),
  (363717906263, 99896801558808),
  (-208341965855, 99772634259461),
  (1325913433356, 100115869132637),
  (329592689010, 99987045850358),
  (363717931502, 99936871934548),
  (363717931502, 99923580251111),
  (-208341965855, 99816384923090),
  (148916028248, 99900002927384),
  (-2650483961014, 99312614204321),
  (-1601751823213, 99646374664500),
  (2364564530, 99999583244668),
  (-31618645157163, 96554050587709),
  (-31618645157163, 90732359069612),
  (-2650483705964, 99257178686663),
  (-31618645157163, 88223729660631),
  (-31618645157163, 87688076672682),
  (-1601756649201, 99581482521887),
  (-7281024527567, 98416847560708),
  (-7281024527567, 98323638420917),
  (-31618645157163, 89358019407398),
  (-31618645157163, 88646868023910),
  (-31118628935600, 89158043394451),
  (-31618645157163, 88883880611723),
  (-31618645157163, 88886557285866)]

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem rows : ∀ i j : I, i ≠ j → 0 < ds (A i) (A j) ∧ ds (A i) (A j) < unitSq ∧
    0 < ds (C i) (C j) ∧ ds (C i) (C j) < unitSq := by decide

theorem cols : ∀ i j : J, i ≠ j → 0 < ds (B i) (B j) ∧ ds (B i) (B j) < unitSq ∧
    0 < ds (E i) (E j) ∧ ds (E i) (E j) < unitSq := by decide

theorem cross : ∀ i : I, ∀ j : J, 0 < ds (A i) (B j) ∧ 0 < ds (C i) (E j) ∧
    (if near i j then ds (A i) (B j) < unitSq ∧ unitSq < ds (C i) (E j)
    else unitSq < ds (A i) (B j) ∧ ds (C i) (E j) < unitSq) := by decide

#print axioms noScores
#print axioms rows
#print axioms cols
#print axioms cross
end Pappus
