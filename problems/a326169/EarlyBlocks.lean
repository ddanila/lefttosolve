import Count

namespace A326169

open OMA.S_oeis_a326169

def advanceBy : ℕ → Colony → Colony
  | 0, s => s
  | k+1, s => advanceBy k (step s)

/-- Encode each centered coordinate in seven bits. -/
private def unpackCell (n : ℕ) : Cell :=
  ((n % 128 : ℕ) - (64 : ℤ), (n / 128 % 128 : ℕ) - (64 : ℤ))

private def unpackColony (ants black eggs : Array ℕ) : Colony :=
  ⟨ants.toList.map (fun n => ⟨unpackCell (n / 8), ⟨n / 2 % 4, Nat.mod_lt _ (by decide)⟩, n % 2 == 1⟩),
   black.toList.map unpackCell,
   eggs.toList.map (fun n => (unpackCell n, n / 16384))⟩

/-- Checkpoints in the first 156 iterations, checked below in blocks. -/
private def state0 : Colony := initial

private def state16 : Colony := unpackColony
  #[66049, 66068, 65028]
  #[8385, 8131, 8130, 8258, 8388, 8260, 8259, 8129, 8128]
  #[]

private def state32 : Colony := unpackColony
  #[66049, 68128, 65028]
  #[8385, 8131, 8130, 8260, 8517, 8389, 8643, 8644, 8516, 8129, 8128]
  #[]

private def state48 : Colony := unpackColony
  #[66049, 68116, 65028]
  #[8385, 8131, 8130, 8260, 8517, 8389, 8644, 8770, 8771, 8513, 8641, 8129, 8128]
  #[]

private def state64 : Colony := unpackColony
  #[68117, 68100, 67088, 66055, 69126]
  #[8260, 8517, 8389, 8644, 8770, 8771, 8256, 8386, 8387, 8384, 8512, 8768, 8769, 8130, 8129, 8258, 8642]
  #[]

private def state80 : Colony := unpackColony
  #[70161, 68112, 69124, 64019, 71174, 68147, 67078]
  #[8260, 8389, 8387, 8384, 8127, 8255, 8259, 8131, 8766, 8515, 8894, 8640, 8002, 8514, 9023, 8899, 9024, 8641, 8900, 8772,
    8256, 8129, 8769, 8643, 8645, 8642]
  #[]

private def state96 : Colony := unpackColony
  #[64037, 68096, 71188, 70179, 71170, 66083, 65042]
  #[8127, 8255, 8899, 8900, 8772, 8645, 8518, 8390, 8261, 8386, 8639, 8898, 8515, 8388, 8638, 8128, 8260, 8256, 8765, 8257,
    8133, 8893, 8005, 8896, 8130, 8514, 8004, 9022, 8002, 8003, 9023, 8001, 8385, 9025, 8131, 8384, 8129, 9026, 8259, 8771,
    8132]
  #[]

private def state112 : Colony := unpackColony
  #[66065, 68084, 73248, 70131, 73218, 63991, 63014, 65020]
  #[8645, 8518, 8390, 8261, 9154, 8898, 9026, 8897, 7875, 8515, 7874, 8641, 8388, 8644, 8896, 9280, 8642, 8643, 8260, 8895,
    7873, 9281, 8514, 8771, 7872, 9153, 8000, 8385, 8132, 8894, 8511, 9024, 8899, 9023, 8256, 8129, 9027, 8005, 7999, 9151,
    7877]
  #[]

private def state128 : Colony := unpackColony
  #[68081, 70128, 75280, 68083, 69110, 66055, 65078, 67068, 66072, 71154, 66040, 69095, 68098, 70124, 70137, 69097, 69113]
  #[8645, 8518, 8390, 8261, 9154, 7875, 8515, 7874, 8388, 8644, 9280, 8643, 8260, 8895, 7873, 9281, 8771, 7872, 9153, 8000,
    8899, 9023, 8129, 7999, 9151, 7877, 7998, 9152, 7876, 8259, 9157, 9029, 8125, 8253, 8006, 9021, 8897, 9284, 9022, 8507,
    8894, 8768, 8635, 8133, 8640, 8514, 8764, 8510, 8256, 8258, 8386, 9155, 8262, 8892, 8765, 8128, 8263, 8893, 8382, 8127,
    8257, 9282, 8135]
  #[]

private def state144 : Colony := unpackColony
  #[68065, 66036, 75280, 70115, 69122, 64035, 67138, 62972, 66060, 69106, 68072, 73219, 63990, 72168, 70141, 65037, 71181, 68071, 65031, 67052,
    73215, 70121, 69097]
  #[8645, 8518, 7875, 8515, 7874, 8388, 8644, 9280, 8643, 8260, 7873, 8771, 7872, 9153, 8899, 7877, 7876, 9157, 9029, 8006,
    9284, 8135, 9411, 8891, 8641, 8892, 9020, 8640, 9026, 9021, 8898, 8378, 8511, 8506, 7871, 8512, 8001, 8392, 8507, 7870,
    8000, 8002, 8264, 9537, 8387, 9538, 8252, 8510, 9150, 9410, 8251, 8764, 8254, 8766, 9278, 9023, 8379, 8635, 8636, 8765,
    8894, 8127, 8767, 9279, 8896, 8131, 8763, 8381, 8509, 8893, 8382, 7999, 8129, 9025, 8391]
  #[24893]

def state156 : Colony := unpackColony
  #[66001, 68096, 73220, 72179, 67090, 66115, 67126, 60924, 64008, 67074, 68072, 69091, 70146, 72184, 68109, 63005, 75273, 70099, 69123, 69080,
    77311, 72169, 67069, 71152, 62968, 71118, 68079, 71128, 69128, 71181, 70155, 69103, 70125, 71150, 68094]
  #[8645, 8518, 8515, 7874, 8388, 8644, 8643, 8260, 8771, 9153, 8899, 9157, 9029, 9284, 9411, 8378, 8506, 8001, 8387, 9538,
    8131, 8130, 8521, 8005, 8393, 9019, 8254, 8642, 8253, 8382, 9279, 9665, 8258, 8134, 8125, 8128, 8256, 8257, 7748, 7741,
    8509, 8255, 7747, 8647, 8251, 8891, 7996, 7869, 9151, 8897, 7875, 8648, 8634, 7995, 7870, 8000, 9409, 8520, 8633, 8762,
    8380, 8508, 8764, 8892, 7744, 8896, 9536, 8761, 8122, 8507, 8763, 8893, 9021, 8510, 8638, 7743, 8639, 8767, 8384, 8641,
    8391]
  #[24893, 24895, 24896]

theorem colony_add (start length : ℕ) :
    colony (start + length) = advanceBy length (colony start) := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih =>
    rw [show start + (length + 1) = start + 1 + length by omega, ih]
    rfl

theorem prefixCount_add (k l : ℕ) (s : Colony) :
    prefixCount (k + l) s = prefixCount k s + prefixCount l (advanceBy k s) := by
  induction k generalizing s with
  | zero => simp [advanceBy, prefixCount]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega]
    simp only [prefixCount, advanceBy, ih, Nat.add_assoc]

private theorem colony_zero : colony 0 = initial := rfl

private theorem reach0 : colony 0 = state0 := rfl

private theorem total0 : prefixCount 0 initial = 0 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition0 : advanceBy 16 state0 = state16 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count0 : prefixCount 16 state0 = 1 := by decide +kernel

private theorem reach16 : colony 16 = state16 := by
  rw [show 16 = 0 + 16 by decide, colony_add, reach0, transition0]

private theorem total16 : prefixCount 16 initial = 1 := by
  rw [show 16 = 0 + 16 by decide, prefixCount_add, total0, ← colony_zero, ← colony_add, Nat.zero_add,
    reach0, count0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition16 : advanceBy 16 state16 = state32 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count16 : prefixCount 16 state16 = 0 := by decide +kernel

private theorem reach32 : colony 32 = state32 := by
  rw [show 32 = 16 + 16 by decide, colony_add, reach16, transition16]

private theorem total32 : prefixCount 32 initial = 1 := by
  rw [show 32 = 16 + 16 by decide, prefixCount_add, total16, ← colony_zero, ← colony_add, Nat.zero_add,
    reach16, count16]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition32 : advanceBy 16 state32 = state48 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count32 : prefixCount 16 state32 = 0 := by decide +kernel

private theorem reach48 : colony 48 = state48 := by
  rw [show 48 = 32 + 16 by decide, colony_add, reach32, transition32]

private theorem total48 : prefixCount 48 initial = 1 := by
  rw [show 48 = 32 + 16 by decide, prefixCount_add, total32, ← colony_zero, ← colony_add, Nat.zero_add,
    reach32, count32]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition48 : advanceBy 16 state48 = state64 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count48 : prefixCount 16 state48 = 2 := by decide +kernel

private theorem reach64 : colony 64 = state64 := by
  rw [show 64 = 48 + 16 by decide, colony_add, reach48, transition48]

private theorem total64 : prefixCount 64 initial = 3 := by
  rw [show 64 = 48 + 16 by decide, prefixCount_add, total48, ← colony_zero, ← colony_add, Nat.zero_add,
    reach48, count48]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition64 : advanceBy 16 state64 = state80 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count64 : prefixCount 16 state64 = 2 := by decide +kernel

private theorem reach80 : colony 80 = state80 := by
  rw [show 80 = 64 + 16 by decide, colony_add, reach64, transition64]

private theorem total80 : prefixCount 80 initial = 5 := by
  rw [show 80 = 64 + 16 by decide, prefixCount_add, total64, ← colony_zero, ← colony_add, Nat.zero_add,
    reach64, count64]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition80 : advanceBy 16 state80 = state96 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count80 : prefixCount 16 state80 = 0 := by decide +kernel

private theorem reach96 : colony 96 = state96 := by
  rw [show 96 = 80 + 16 by decide, colony_add, reach80, transition80]

private theorem total96 : prefixCount 96 initial = 5 := by
  rw [show 96 = 80 + 16 by decide, prefixCount_add, total80, ← colony_zero, ← colony_add, Nat.zero_add,
    reach80, count80]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition96 : advanceBy 16 state96 = state112 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count96 : prefixCount 16 state96 = 1 := by decide +kernel

private theorem reach112 : colony 112 = state112 := by
  rw [show 112 = 96 + 16 by decide, colony_add, reach96, transition96]

private theorem total112 : prefixCount 112 initial = 6 := by
  rw [show 112 = 96 + 16 by decide, prefixCount_add, total96, ← colony_zero, ← colony_add, Nat.zero_add,
    reach96, count96]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition112 : advanceBy 16 state112 = state128 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count112 : prefixCount 16 state112 = 9 := by decide +kernel

private theorem reach128 : colony 128 = state128 := by
  rw [show 128 = 112 + 16 by decide, colony_add, reach112, transition112]

private theorem total128 : prefixCount 128 initial = 15 := by
  rw [show 128 = 112 + 16 by decide, prefixCount_add, total112, ← colony_zero, ← colony_add, Nat.zero_add,
    reach112, count112]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition128 : advanceBy 16 state128 = state144 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count128 : prefixCount 16 state128 = 5 := by decide +kernel

private theorem reach144 : colony 144 = state144 := by
  rw [show 144 = 128 + 16 by decide, colony_add, reach128, transition128]

private theorem total144 : prefixCount 144 initial = 20 := by
  rw [show 144 = 128 + 16 by decide, prefixCount_add, total128, ← colony_zero, ← colony_add, Nat.zero_add,
    reach128, count128]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition144 : advanceBy 12 state144 = state156 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count144 : prefixCount 12 state144 = 7 := by decide +kernel

private theorem reach156 : colony 156 = state156 := by
  rw [show 156 = 144 + 12 by decide, colony_add, reach144, transition144]

private theorem total156 : prefixCount 156 initial = 27 := by
  rw [show 156 = 144 + 12 by decide, prefixCount_add, total144, ← colony_zero, ← colony_add, Nat.zero_add,
    reach144, count144]

theorem earlyCount : prefixCount 156 initial = 27 := total156

theorem checkpoint156 : colony 156 = state156 := reach156

end A326169
