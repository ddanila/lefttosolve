import ResiduePath

/-! Division-free certificate for a modular word ending at a zero. -/
namespace CoverWord263
variable {p : ℕ}

def run (a : ℕ → ZMod p) (z : ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => (z,1)
  | j+1 =>
    let (u,v) := run a z j
    (u*(u+a (j+1)*v),a j*v^2)

def rejects (a : ℕ → ZMod p) (j : ℕ) [NeZero p] : Bool :=
  a j == 0 && (List.range p).all fun z =>
    let (u,v) := run a z j
    u+a (j+1)*v != 0

theorem impossible [NeZero p] {a z c : ℕ → ZMod p} {j : ℕ}
    (bad : rejects a j) (one : ∀ i ≤ j, c i*a i = z i+a (i+1))
    (two : ∀ i < j, c i*z i = z (i+1)) : False := by
  have inv (i : ℕ) (l : i ≤ j) :
      (run a (z 0) i).1 = z i*(run a (z 0) i).2 := by
    induction i with
    | zero => simp [run]
    | succ i ih =>
      simp only [run]
      rw [ih (by omega), ← two i l]
      linear_combination -z i*(run a (z 0) i).2^2 * one i (by omega)
  simp only [rejects,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at bad
  have h := bad.2 (z 0).val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val,inv j le_rfl,← add_mul,← one j le_rfl,bad.1,mul_zero,
    zero_mul] at h
  exact h rfl

def Q (p k : ℕ) (s : ℤ) (t i : ℕ) : ZMod p :=
  2^k*(4*((t:ZMod p)+i)^2-1)+s

def sign (neg : Bool) : ℤ := if neg then -1 else 1

def covered (k : ℕ) (neg : Bool) : Prop :=
  ∃ p t j : ℕ, ∃ hp : p.Prime, p+j ≤ 246 ∧
    letI : Fact p.Prime := ⟨hp⟩
    (2:ZMod p) ≠ 0 ∧ (2:ZMod p)^24 = 1 ∧ rejects (Q p k (sign neg) t) j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem table (k : ℕ) (lt : k < 24) (neg : Bool) : covered k neg := by
  cases neg <;> interval_cases k
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,1,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,6,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,1,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,6,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,0,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,3,2,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨241,81,5,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,7,3,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,3,2,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,10,2,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨241,102,3,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,3,2,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨241,10,4,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,7,3,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,3,2,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨13,10,2,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨241,66,3,by norm_num,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨3,2,1,by norm_num,by decide,by decide,by decide,by decide +kernel⟩

#print axioms impossible
#print axioms table
end CoverWord263
