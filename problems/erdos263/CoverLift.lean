import CoverEval

/-! Soundness of successive refinements of the two exponent classes. -/
namespace CoverLift263
open CoverEval263

abbrev Rows := List (ℕ × ℕ)

def coeff (q : ℕ) (s : Bool) (p i j : ℕ) :=
  ((if s then p-1 else 1)*2^i*q^j)%p

def missed (q : ℕ) (s : Bool) (a b : ℕ) :=
  ∀ p mask, valid p mask → 2^30240%p = 1 → q^30240%p = 1 →
    marked mask (coeff q s p a b) = false

def state (q : ℕ) (s : Bool) (d : ℕ) (xs : Rows) :=
  ∀ a b, missed q s a b → (a%d,b%d) ∈ xs

def refineRows (q : ℕ) (s : Bool) (d m : ℕ) (rules xs : Rows) : Rows :=
  let ids := List.range (m/d)
  (xs.flatMap fun ab => ids.flatMap fun i => ids.map fun j =>
    (ab.1+d*i,ab.2+d*j)).filter fun ij =>
      !(rules.any fun pk => marked pk.2 (coeff q s pk.1 ij.1 ij.2))

theorem start (q : ℕ) (s : Bool) : state q s 1 [(0,0)] := by
  intro a b _
  simp [Nat.mod_one]

lemma liftIndex {d m : ℕ} (h : d ∣ m) (pos : 0 < m) (a : ℕ) :
    ∃ i ∈ List.range (m/d), a%d+d*i = a%m := by
  obtain ⟨k,e⟩ := h
  have dp : 0 < d := Nat.pos_of_dvd_of_pos ⟨k,e⟩ pos
  refine ⟨a%m/d,List.mem_range.mpr ?_,?_⟩
  · rw [show m/d = k by rw [e,Nat.mul_div_cancel_left _ dp]]
    exact (Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm,← e]; exact Nat.mod_lt a pos)
  · simpa only [Nat.mod_mod_of_dvd _ (show d ∣ m from ⟨k,e⟩)] using Nat.mod_add_div (a%m) d

lemma reduce {p m x : ℕ} (per : x^m%p = 1) (a : ℕ) :
    x^a%p = x^(a%m)%p := by
  conv_lhs => rw [← Nat.mod_add_div a m,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (x^m),
    per,one_pow,Nat.mul_mod_mod,mul_one,Nat.mod_mod]

lemma multiple {p m x : ℕ} (hp : 1 < p) (dv : m ∣ 30240) (per : x^m%p = 1) :
    x^30240%p = 1 := by
  rw [reduce per,Nat.mod_eq_zero_of_dvd dv,pow_zero,Nat.mod_eq_of_lt hp]

theorem next {q d m : ℕ} {s : Bool} {xs : Rows} (rules : Rows)
    (good : ∀ pk ∈ rules, valid pk.1 pk.2)
    (per : ∀ pk ∈ rules, 2^m%pk.1 = 1 ∧ q^m%pk.1 = 1)
    (h : d ∣ m) (pos : 0 < m) (dv : m ∣ 30240)
    (st : state q s d xs) : state q s m (refineRows q s d m rules xs) := by
  intro a b no
  obtain ⟨i,u,v⟩ := liftIndex h pos a
  obtain ⟨j,w,z⟩ := liftIndex h pos b
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,st a b no,List.mem_flatMap.mpr
    ⟨i,u,List.mem_map.mpr ⟨j,w,Prod.ext v z⟩⟩⟩,?_⟩
  simp only [Bool.not_eq_true',List.any_eq_false]
  intro pk mem
  have va := good pk mem
  obtain ⟨l,r⟩ := per pk mem
  have fail := no _ _ va (multiple va.1 dv l) (multiple va.1 dv r)
  have e : coeff q s pk.1 a b = coeff q s pk.1 (a%m) (b%m) := by
    unfold coeff
    rw [Nat.mul_mod,Nat.mul_mod _ (q^(b%m)),reduce r b,Nat.mul_mod _ (2^a),
      Nat.mul_mod _ (2^(a%m)),reduce l a]
  rw [e] at fail
  simp [fail]

theorem done {q m : ℕ} {s : Bool} (st : state q s m []) (a b : ℕ) : ¬ missed q s a b :=
  fun h => List.not_mem_nil (st a b h)

#print axioms next
end CoverLift263
