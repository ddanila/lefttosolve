import CoverStages
import CoverLift
import DyadicCover

/-! A quadratic obstruction for coefficients supported on two primes. -/
namespace SmoothBlock263
open CoverEval263 CoverLift263
open CoverWord263 Filter Topology HistoryDecode263 ReducedSeries263

def P (l : ℕ) (B C : ℤ) (x : ℕ) : ℤ := (l:ℤ)*(x:ℤ)^2+B*x+C
def E (l : ℕ) (B C : ℤ) : ℤ := B^2-4*(l:ℤ)*C-((l:ℤ))^2

def block (l : ℕ) (B C : ℤ) (b : ℕ → ℕ) (n L : ℕ) :=
  ∀ i ≥ n, i+2 < n+L → (b i:ℤ)^2*P l B C i + P l B C (i+2) =
    ((b i:ℤ)+b (i+1))*P l B C (i+1)

variable {l : ℕ} {B C : ℤ} {b : ℕ → ℕ} {n L p : ℕ}

lemma step (h : block l B C b n L) (i : ℕ) (a : n ≤ i) (d : i+2 < n+L) :
    (b i:ZMod p)^2*(P l B C i : ZMod p) + P l B C (i+2) =
    ((b i:ZMod p)+b (i+1))*P l B C (i+1) := by
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) (h i a d)

lemma odd [Fact p.Prime] (unit : (l:ZMod p) ≠ 0) (two : (2:ZMod p) ≠ 0) (e : (E l B C:ZMod p) = 0)
    (h : block l B C b n (p+2)) : False := by
  let A : ZMod p := l
  have nz : A ≠ 0 := unit
  obtain ⟨i,lo,hi,r⟩ := DyadicCover263.align n ((-A-(B:ZMod p))/(2*A))
  have s := (eq_div_iff (mul_ne_zero two nz)).mp r
  have eq (j : ℕ) : 4*A*(P l B C (i+j):ZMod p) =
      ((2*(j:ZMod p)-1)*A)^2-A^2 := by
    unfold E at e
    unfold P
    push_cast at e ⊢
    change (B:ZMod p)^2-4*A*C-A^2 = 0 at e
    change 4*A*(A*((i:ZMod p)+j)^2+B*((i:ZMod p)+j)+C) = _
    linear_combination ((i:ZMod p)*(2*A)+(B:ZMod p)+(4*j-1)*A)*s - e
  have m : (4:ZMod p)*A ≠ 0 := mul_ne_zero (by convert mul_ne_zero two two using 1; ring) nz
  have h0 : (P l B C i:ZMod p) = 0 := by
    apply mul_left_cancel₀ m
    simpa using eq 0
  have h1 : (P l B C (i+1):ZMod p) = 0 := by
    apply mul_left_cancel₀ m
    rw [eq,Nat.cast_one]; ring
  have st := step (p := p) h i lo (by omega)
  rw [h0,h1,mul_zero,mul_zero,zero_add] at st
  have bad : (2:ZMod p)^3*A^2 = 0 := by
    have q := eq 2
    rw [st,Nat.cast_ofNat] at q
    linear_combination -q
  exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ nz) bad

lemma cancel {a u v : ZMod p} (h : IsUnit a) (e : a*u = a*v) : u = v := by
  have t := congrArg (fun z => a⁻¹*z) e
  simpa only [← mul_assoc,ZMod.inv_mul_of_unit _ h,one_mul] using t

lemma normalized {c t i : ℕ} (hp : 1 < p) (unit : IsUnit (l:ZMod p))
    (eq : (E l B C:ZMod p) = -(c:ZMod p)*l^2)
    (shift : (B:ZMod p) = ((t:ZMod p)-i)*(2*l)) (j : ℕ) :
    4*(P l B C (i+j):ZMod p) = l*(word p c t j:ZMod p) := by
  have sub : ((p-1:ℕ):ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]
  apply cancel unit
  unfold P word
  rw [ZMod.natCast_mod]
  unfold E at eq
  push_cast at eq ⊢
  rw [sub]
  rw [shift] at eq ⊢
  linear_combination -eq

theorem excluded {c t j : ℕ} (hp : 1 < p) (u : IsUnit (2:ZMod p))
    (v : IsUnit (l:ZMod p)) (eq : (E l B C:ZMod p) = -(c:ZMod p)*l^2)
    (bad : reject p c t j) (h : block l B C b n (p+j+1)) : False := by
  let : NeZero p := ⟨by omega⟩
  obtain ⟨i,lo,hi,r⟩ := DyadicCover263.align n ((t:ZMod p)-(B:ZMod p)*(2*(l:ZMod p))⁻¹)
  have shift : (B:ZMod p) = ((t:ZMod p)-i)*(2*l) := by
    rw [r,sub_sub_cancel,mul_assoc,ZMod.inv_mul_of_unit _ (u.mul v),mul_one]
  have a := normalized hp v eq shift
  let f (z : ℕ) : ZMod p := b (i+z)
  let y (z : ℕ) : ZMod p := word p c t z
  let z (m : ℕ) := f m*y m-y (m+1)
  apply impossible (c := f) (z := z) (sound hp bad)
  · intro m _
    unfold z y
    ring
  intro m hm
  have st := step (p := p) h (i+m) (by omega) (by omega)
  rw [add_assoc,add_assoc i m 1] at st
  have eq' := congrArg (fun x : ZMod p => 4*x) st
  rw [mul_add,mul_left_comm,mul_left_comm 4 (_+_),a m,a (m+2),a (m+1)] at eq'
  apply cancel v
  unfold z f y
  linear_combination eq'

lemma perUnit {x : ZMod p} (e : x^30240 = 1) : IsUnit x := by
  exact isUnit_iff_exists_inv.mpr ⟨x^30239,by rw [← pow_succ']; exact e⟩

lemma exp (n a : ℕ) {x : ZMod p} (per : x^30240 = 1) :
    x^(n+30238*a)*(x^a)^2 = x^n := by
  rw [← pow_mul,← pow_add,show n+30238*a+a*2=n+30240*a by omega,pow_add,pow_mul,per,one_pow,mul_one]

lemma smooth (n q : ℕ) (nz : n ≠ 0)
    (all : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = q) :
    ∃ i j : ℕ, n = 2^i*q^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · exact ⟨0,0,by simp [one]⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨k,e⟩ := d
    have pos : 0 < k := Nat.pos_of_ne_zero (fun eq => nz (by rw [e,eq,mul_zero]))
    have lt : k < n := by rw [e]; exact lt_mul_of_one_lt_left pos hp.one_lt
    obtain ⟨i,j,f⟩ := ih k lt pos.ne' (fun r hr dv => all r hr
      (by rw [e]; exact dvd_mul_of_dvd_right dv _))
    rcases all p hp ⟨k,e⟩ with rfl|rfl
    · exact ⟨i+1,j,by rw [e,f,pow_succ]; ring⟩
    · exact ⟨i,j+1,by rw [e,f,pow_succ]; ring⟩

def complete (q : ℕ) := ∀ s a b, ¬ missed q s a b

theorem bounded {q : ℕ} (proof : complete q) (a b : ℕ) (B C : ℤ)
    (n m : ℕ) (s : Bool)
    (e : E (2^a*q^b) B C = -sign s*2^n*q^m) :
    ∃ L, ∀ b' i, ¬ block (2^a*q^b) B C b' i L := by
  have t := proof s (n+30238*a) (m+30238*b)
  unfold missed at t
  push Not at t
  obtain ⟨p,mask,valid,per,per',mark⟩ := t
  have hp := valid.1
  let c := coeff q s p (n+30238*a) (m+30238*b)
  obtain ⟨t,j,bad⟩ := valid.2 c (Nat.mod_lt _ (by omega)) (by simpa using mark)
  have x : (2:ZMod p)^30240 = 1 := by
    have v := congrArg (Nat.cast : ℕ → ZMod p) per
    rw [ZMod.natCast_mod] at v
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at v; exact v
  have y : (q:ZMod p)^30240 = 1 := by
    have v := congrArg (Nat.cast : ℕ → ZMod p) per'
    rw [ZMod.natCast_mod] at v
    exact_mod_cast v
  have unit : IsUnit ((↑(2^a*q^b:ℕ)):ZMod p) := by
    push_cast
    exact ((perUnit x).pow a).mul ((perUnit y).pow b)
  refine ⟨p+j+1,fun b' i => excluded hp (perUnit x) unit ?_ bad⟩
  have sig : ((↑(if s then p-1 else 1:ℕ)):ZMod p) = (sign s:ZMod p) := by
    cases s <;> simp [sign,Nat.cast_sub (show 1 ≤ p by omega)]
  rw [e]
  unfold c coeff
  rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,sig]
  push_cast
  rw [← exp n a x,← exp m b y]
  ring

theorem finite {q : ℕ} (choice : q = 3 ∨ q = 5 ∨ q = 7)
    (a b : ℕ) (B C : ℤ) : ∃ L, ∀ b' i, ¬ block (2^a*q^b) B C b' i L := by
  have proof : complete q := by
    rcases choice with rfl|rfl|rfl
    · exact CoverStages263.no3
    · exact CoverStages263.no5
    · exact CoverStages263.no7
  let l := 2^a*q^b
  by_cases side : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∣ (E l B C).natAbs
  · obtain ⟨p,hp,ne,dq,d⟩ := side
    let : Fact p.Prime := ⟨hp⟩
    have two : (2:ZMod p) ≠ 0 := by
      have nd : ¬ p ∣ 2 := fun h => ne (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
    have pr : q.Prime := by rcases choice with rfl|rfl|rfl <;> decide
    have qn : (q:ZMod p) ≠ 0 := fun h => dq ((Nat.prime_dvd_prime_iff_eq hp pr).mp
      ((ZMod.natCast_eq_zero_iff q p).mp h))
    have unit : (l:ZMod p) ≠ 0 := by
      unfold l; push_cast
      exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ qn)
    have z : (E l B C:ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd_natAbs.mp (by simpa using d)
    exact ⟨p+2,fun _ _ => odd unit two z⟩
  have nz : (E l B C).natAbs ≠ 0 := by
    intro z
    exact side ⟨11,by decide,by decide,by omega,by rw [z]; exact dvd_zero _⟩
  obtain ⟨i,j,h⟩ := smooth _ q nz (by
    intro p hp d
    by_contra! no
    exact side ⟨p,hp,no.1,no.2,d⟩)
  have e : ((E l B C).natAbs:ℤ) = 2^i*q^j := by exact_mod_cast h
  rcases le_total (E l B C) 0 with neg|pos
  · apply bounded proof a b B C i j false
    change E l B C = _
    simp [sign,neg_mul]; omega
  · apply bounded proof a b B C i j true
    change E l B C = _
    simp [sign]; omega

#print axioms excluded
#print axioms bounded
#print axioms finite
end SmoothBlock263
