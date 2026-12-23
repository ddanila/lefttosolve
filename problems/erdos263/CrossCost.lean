import SkipCost

/-! Exact endpoint charge and the complementary factor from repeated inputs. -/
namespace CrossCost263
open Finset Filter Joint263 SkipCost263 HistoryPrimes263

def block (a : ℕ → ℕ) (m k : ℕ) := ∏ j ∈ Ico m (m+k), a j

def numerator (b : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => b (m+k)*numerator b m k + block b m k

def cross (u v : ℕ → ℕ) (m n : ℕ) := v n*u m - v m*u n

def reduced (a b : ℕ) := a / Nat.gcd a b

def charge (u v : ℕ → ℕ) (m n : ℕ) := reduced (v m^2) (cross u v m n)

lemma reduce {a b t : ℕ} (p : 0 < a) : reduced a b ∣ t ↔ a ∣ t*b := by
  let c := Nat.gcd a b
  have cp : 0 < c := Nat.gcd_pos_of_pos_left _ p
  have co : Nat.Coprime (a/c) (b/c) := Nat.coprime_div_gcd_div_gcd cp
  have l : a/c*c = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have r : b/c*c = b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  constructor
  · intro h
    have d : a/c*c ∣ t*c := Nat.mul_dvd_mul h dvd_rfl
    change a/c*c ∣ t*c at d
    rw [l] at d
    exact d.trans (Nat.mul_dvd_mul dvd_rfl (Nat.gcd_dvd_right _ _))
  · intro h
    apply co.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right cp
    rw [l,mul_assoc,r]
    exact h

lemma more (a : ℕ → ℕ) (m k : ℕ) : block a m (k+1) = block a m k*a (m+k) := by
  unfold block
  rw [← add_assoc,prod_Ico_succ_top (show m ≤ m+k by omega)]

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem transport (m k : ℕ) :
    block b m k*v m = block g m k*v (m+k) ∧
    block b m k*u m = block g m k*u (m+k)+v m*numerator b m k := by
  induction k with
  | zero => simp [block,numerator]
  | succ k ih =>
    rw [more,more,numerator,← add_assoc]
    obtain ⟨_,a,c⟩ := h.move (m+k)
    constructor
    · rw [mul_right_comm,ih.1,mul_assoc,mul_comm (v _),c,mul_assoc]
    · rw [mul_right_comm,ih.2]
      linear_combination block g m k*a - ih.1

theorem identity (m k : ℕ) :
    block g m k * cross u v m (m+k) = v m^2*numerator b m k := by
  obtain ⟨a,c⟩ := transport h m k
  have eq : block g m k*(v (m+k)*u m) =
      block g m k*(v m*u (m+k))+v m^2*numerator b m k := by
    linear_combination v m*c - u m*a
  unfold cross
  rw [Nat.mul_sub,eq,Nat.add_sub_cancel_left]

theorem single (m : ℕ) : g m*cross u v m (m+1) = v m^2 := by
  simpa [numerator,more,block] using identity h m 1

theorem exactCharge (m k : ℕ) :
    charge u v m (m+k) = reduced (block g m k) (numerator b m k) := by
  have p := pow_pos (h.data m).2.1 2
  have q : 0 < block g m k := prod_pos fun i _ => (h.move i).1
  have iff (t : ℕ) : charge u v m (m+k) ∣ t ↔
      reduced (block g m k) (numerator b m k) ∣ t := by
    unfold charge
    rw [reduce p,reduce q,← Nat.mul_dvd_mul_iff_left q]
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left p]
    rw [mul_left_comm _ t,identity h,mul_left_comm (v m^2) t,mul_comm (block g m k)]
  exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)

theorem first (m : ℕ) : charge u v m (m+1) = g m := by
  rw [exactCharge h]
  simp [reduced,numerator,block]

theorem paid {m n : ℕ} (le : m ≤ n) :
    charge u v m n ∣ ∏ j ∈ Ico m n, g j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [exactCharge h]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem clean {m n : ℕ} (le : m ≤ n) (one : (∏ j ∈ Ico m n, g j) = 1) :
    v m^2 ∣ cross u v m n := by
  have t := paid h le
  rw [one,charge,reduce (pow_pos (h.data m).2.1 2),one_mul] at t
  exact t

theorem shared (S : Finset ℕ) (l r : ℕ → ℕ) (N W : ℕ)
    (ends : ∀ j ∈ S, l j ≤ r j ∧ r j ≤ N)
    (cap : ∀ i < N, depth S l r i ≤ W) :
    (∏ j ∈ S, charge u v (l j) (r j)) ∣ G g N ^ W :=
  (prod_dvd_prod_of_dvd _ _ (fun j hj => paid h (ends j hj).1)).trans
    (distribute S l r g N W (fun j hj => (ends j hj).2) cap)

theorem sparse (k : ℕ) : ∀ᶠ N in atTop, ∀ (S : Finset ℕ) (l r : ℕ → ℕ) (W : ℕ),
    0 < W → (∀ j ∈ S, l j ≤ r j ∧ r j ≤ N) → (∀ i < N, depth S l r i ≤ W) →
    (∏ j ∈ S, charge u v (l j) (r j))^k < 2^(N*W) := by
  filter_upwards [HistoryRuns263.small h 1 k] with N sm S l r W wp ends cap
  rw [one_mul] at sm
  have gp : 0 < G g N := prod_pos fun i _ => (h.move i).1
  have bd := Nat.le_of_dvd (pow_pos gp W) (shared h S l r N W ends cap)
  rw [pow_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left bd k)
  rw [← pow_mul,mul_comm W k,pow_mul]
  exact Nat.pow_lt_pow_left sm (by omega)

#print axioms transport
#print axioms identity
#print axioms single
#print axioms exactCharge
#print axioms first
#print axioms paid
#print axioms clean
#print axioms shared
#print axioms sparse
end CrossCost263
