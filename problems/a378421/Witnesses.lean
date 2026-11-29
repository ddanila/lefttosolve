import PhaseCertificate

namespace A378421Proof

open OMA.S_oeis_a378421

theorem phase_2 : a376446 2 = 8 := by
  exact checked_phase (n := 2) (b := 3) (k0 := 1) (t0 := 2) (k1 := 2) (t1 := 2) (k2 := 3) (t2 := 2) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_3 : a376446 3 = 64 := by
  exact checked_phase (n := 3) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_4 : a376446 4 = 2486 := by
  exact checked_phase (n := 4) (b := 3) (k0 := 2) (t0 := 8) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_5 : a376446 5 = 5 := by
  exact checked_phase (n := 5) (b := 4) (k0 := 10) (t0 := 5) (k1 := 12) (t1 := 5) (k2 := 14) (t2 := 5) (k3 := 16) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_6 : a376446 6 = 4268 := by
  exact checked_phase (n := 6) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 8) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_7 : a376446 7 = 8426 := by
  exact checked_phase (n := 7) (b := 4) (k0 := 6) (t0 := 2) (k1 := 8) (t1 := 6) (k2 := 10) (t2 := 8) (k3 := 12) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_8 : a376446 8 = 8426 := by
  exact checked_phase (n := 8) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 8) (k3 := 5) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_9 : a376446 9 = 2 := by
  exact checked_phase (n := 9) (b := 3) (k0 := 3) (t0 := 8) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 8) (k3 := 6) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_10 : a376446 10 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_11 : a376446 11 = 4 := by
  exact checked_phase (n := 11) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 6) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_12 : a376446 12 = 64 := by
  exact checked_phase (n := 12) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_13 : a376446 13 = 4862 := by
  exact checked_phase (n := 13) (b := 3) (k0 := 3) (t0 := 6) (k1 := 4) (t1 := 2) (k2 := 5) (t2 := 4) (k3 := 6) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_14 : a376446 14 = 8 := by
  exact checked_phase (n := 14) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 2) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_15 : a376446 15 = 5 := by
  exact checked_phase (n := 15) (b := 6) (k0 := 25) (t0 := 5) (k1 := 29) (t1 := 5) (k2 := 33) (t2 := 5) (k3 := 37) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_16 : a376446 16 = 46 := by
  exact checked_phase (n := 16) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 4) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_17 : a376446 17 = 4 := by
  exact checked_phase (n := 17) (b := 3) (k0 := 3) (t0 := 6) (k1 := 4) (t1 := 6) (k2 := 5) (t2 := 6) (k3 := 6) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_18 : a376446 18 = 82 := by
  exact checked_phase (n := 18) (b := 4) (k0 := 4) (t0 := 2) (k1 := 6) (t1 := 8) (k2 := 8) (t2 := 2) (k3 := 10) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_19 : a376446 19 = 6248 := by
  exact checked_phase (n := 19) (b := 3) (k0 := 3) (t0 := 4) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 6) (k3 := 6) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_20 : a376446 20 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_21 : a376446 21 = 4862 := by
  exact checked_phase (n := 21) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 2) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_22 : a376446 22 = 6248 := by
  exact checked_phase (n := 22) (b := 3) (k0 := 1) (t0 := 4) (k1 := 2) (t1 := 8) (k2 := 3) (t2 := 6) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_23 : a376446 23 = 4862 := by
  exact checked_phase (n := 23) (b := 3) (k0 := 2) (t0 := 6) (k1 := 3) (t1 := 2) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_24 : a376446 24 = 8 := by
  exact checked_phase (n := 24) (b := 4) (k0 := 6) (t0 := 2) (k1 := 8) (t1 := 2) (k2 := 10) (t2 := 2) (k3 := 12) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_25 : a376446 25 = 5 := by
  exact checked_phase (n := 25) (b := 5) (k0 := 18) (t0 := 5) (k1 := 21) (t1 := 5) (k2 := 24) (t2 := 5) (k3 := 27) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_26 : a376446 26 = 64 := by
  exact checked_phase (n := 26) (b := 4) (k0 := 10) (t0 := 4) (k1 := 12) (t1 := 6) (k2 := 14) (t2 := 4) (k3 := 16) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_27 : a376446 27 = 6842 := by
  exact checked_phase (n := 27) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 2) (k2 := 4) (t2 := 6) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_28 : a376446 28 = 8624 := by
  exact checked_phase (n := 28) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 4) (k2 := 4) (t2 := 8) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_29 : a376446 29 = 4268 := by
  exact checked_phase (n := 29) (b := 3) (k0 := 3) (t0 := 6) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 4) (k3 := 6) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_30 : a376446 30 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_31 : a376446 31 = 4268 := by
  exact checked_phase (n := 31) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 8) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_32 : a376446 32 = 2684 := by
  exact checked_phase (n := 32) (b := 4) (k0 := 6) (t0 := 8) (k1 := 8) (t1 := 4) (k2 := 10) (t2 := 2) (k3 := 12) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_33 : a376446 33 = 28 := by
  exact checked_phase (n := 33) (b := 3) (k0 := 3) (t0 := 8) (k1 := 4) (t1 := 2) (k2 := 5) (t2 := 8) (k3 := 6) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_34 : a376446 34 = 82 := by
  exact checked_phase (n := 34) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 8) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_35 : a376446 35 = 5 := by
  exact checked_phase (n := 35) (b := 4) (k0 := 9) (t0 := 5) (k1 := 11) (t1 := 5) (k2 := 13) (t2 := 5) (k3 := 15) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_36 : a376446 36 = 4 := by
  exact checked_phase (n := 36) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 6) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_37 : a376446 37 = 8426 := by
  exact checked_phase (n := 37) (b := 3) (k0 := 3) (t0 := 2) (k1 := 4) (t1 := 6) (k2 := 5) (t2 := 8) (k3 := 6) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_38 : a376446 38 = 28 := by
  exact checked_phase (n := 38) (b := 3) (k0 := 1) (t0 := 8) (k1 := 2) (t1 := 2) (k2 := 3) (t2 := 8) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_39 : a376446 39 = 82 := by
  exact checked_phase (n := 39) (b := 3) (k0 := 3) (t0 := 2) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 2) (k3 := 6) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_40 : a376446 40 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_41 : a376446 41 = 46 := by
  exact checked_phase (n := 41) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 4) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_42 : a376446 42 = 4268 := by
  exact checked_phase (n := 42) (b := 3) (k0 := 1) (t0 := 6) (k1 := 2) (t1 := 8) (k2 := 3) (t2 := 4) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_43 : a376446 43 = 46 := by
  exact checked_phase (n := 43) (b := 4) (k0 := 6) (t0 := 6) (k1 := 8) (t1 := 4) (k2 := 10) (t2 := 6) (k3 := 12) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_44 : a376446 44 = 2684 := by
  exact checked_phase (n := 44) (b := 3) (k0 := 2) (t0 := 8) (k1 := 3) (t1 := 4) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_45 : a376446 45 = 5 := by
  exact checked_phase (n := 45) (b := 4) (k0 := 10) (t0 := 5) (k1 := 12) (t1 := 5) (k2 := 14) (t2 := 5) (k3 := 16) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_46 : a376446 46 = 4862 := by
  exact checked_phase (n := 46) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 2) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_47 : a376446 47 = 4 := by
  exact checked_phase (n := 47) (b := 3) (k0 := 2) (t0 := 6) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 6) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_48 : a376446 48 = 2 := by
  exact checked_phase (n := 48) (b := 3) (k0 := 2) (t0 := 8) (k1 := 3) (t1 := 8) (k2 := 4) (t2 := 8) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_49 : a376446 49 = 2684 := by
  exact checked_phase (n := 49) (b := 4) (k0 := 8) (t0 := 8) (k1 := 10) (t1 := 4) (k2 := 12) (t2 := 2) (k3 := 14) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_50 : a376446 50 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_51 : a376446 51 = 5 := by
  exact checked_phase (n := 51) (b := 4) (k0 := 9) (t0 := 5) (k1 := 11) (t1 := 5) (k2 := 13) (t2 := 5) (k3 := 15) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_52 : a376446 52 = 6 := by
  exact checked_phase (n := 52) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 4) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_101 : a376446 101 = 9 := by
  exact checked_phase (n := 101) (b := 4) (k0 := 10) (t0 := 1) (k1 := 12) (t1 := 1) (k2 := 14) (t2 := 1) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_301 : a376446 301 = 7139 := by
  exact checked_phase (n := 301) (b := 4) (k0 := 10) (t0 := 3) (k1 := 12) (t1 := 9) (k2 := 14) (t2 := 7) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_701 : a376446 701 = 3179 := by
  exact checked_phase (n := 701) (b := 4) (k0 := 10) (t0 := 7) (k1 := 12) (t1 := 9) (k2 := 14) (t2 := 3) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_901 : a376446 901 = 19 := by
  exact checked_phase (n := 901) (b := 4) (k0 := 10) (t0 := 9) (k1 := 12) (t1 := 1) (k2 := 14) (t2 := 9) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_3001 : a376446 3001 = 1397 := by
  exact checked_phase (n := 3001) (b := 5) (k0 := 18) (t0 := 9) (k1 := 21) (t1 := 7) (k2 := 24) (t2 := 1) (k3 := 27) (t3 := 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_7001 : a376446 7001 = 1793 := by
  exact checked_phase (n := 7001) (b := 5) (k0 := 18) (t0 := 9) (k1 := 21) (t1 := 3) (k2 := 24) (t2 := 1) (k3 := 27) (t3 := 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_9001 : a376446 9001 = 91 := by
  exact checked_phase (n := 9001) (b := 5) (k0 := 18) (t0 := 1) (k1 := 21) (t1 := 9) (k2 := 24) (t2 := 1) (k3 := 27) (t3 := 9)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_30001 : a376446 30001 = 3971 := by
  exact checked_phase (n := 30001) (b := 6) (k0 := 28) (t0 := 7) (k1 := 32) (t1 := 1) (k2 := 36) (t2 := 3) (k3 := 40) (t3 := 9)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_70001 : a376446 70001 = 7931 := by
  exact checked_phase (n := 70001) (b := 6) (k0 := 28) (t0 := 3) (k1 := 32) (t1 := 1) (k2 := 36) (t2 := 7) (k3 := 40) (t3 := 9)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_300001 : a376446 300001 = 9713 := by
  exact checked_phase (n := 300001) (b := 7) (k0 := 40) (t0 := 1) (k1 := 45) (t1 := 3) (k2 := 50) (t2 := 9) (k3 := 55) (t3 := 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_700001 : a376446 700001 = 9317 := by
  exact checked_phase (n := 700001) (b := 7) (k0 := 40) (t0 := 1) (k1 := 45) (t1 := 7) (k2 := 50) (t2 := 9) (k3 := 55) (t3 := 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_outputs (n : ℕ) (hn : 2 ≤ n) (hsmall : n ≤ 52) (hx : 0 < a376446 n) :
    ∃ p ∈ primaryFirst.toFinset, p.2 = a376446 n ∧ p.1 ≤ n := by
  interval_cases n <;>
    (simp only [phase_2, phase_3, phase_4, phase_5, phase_6, phase_7, phase_8, phase_9, phase_10, phase_11, phase_12, phase_13, phase_14, phase_15, phase_16, phase_17, phase_18, phase_19, phase_20, phase_21, phase_22, phase_23, phase_24, phase_25, phase_26, phase_27, phase_28, phase_29, phase_30, phase_31, phase_32, phase_33, phase_34, phase_35, phase_36, phase_37, phase_38, phase_39, phase_40, phase_41, phase_42, phase_43, phase_44, phase_45, phase_46, phase_47, phase_48, phase_49, phase_50, phase_51, phase_52] at hx ⊢) <;>
    (try contradiction) <;> first | contradiction | omega | decide +kernel

end A378421Proof
