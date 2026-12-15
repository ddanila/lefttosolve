import Neighbor

namespace A269363.Carry
open OMA.S_oeis_a269363

/-- The preceding bit i must not meet a low one in the remaining word a. -/
def Allowed (i a : ℕ) := IsFibbinary a ∧ i + a%2 ≤ 1

theorem peel {i a : ℕ} (h : Allowed i a) : Allowed (a%2) (a/2) := by
  obtain ⟨h,_⟩ := h
  constructor
  · intro j
    simpa only [Nat.testBit_succ a] using h (j+1)
  · have := h 0
    simp only [Nat.testBit_succ, Nat.testBit_zero,decide_eq_true_eq] at this
    omega

theorem push {i a d : ℕ} (hd : i+d ≤ 1) (h : Allowed d a) : Allowed i (2*a+d) := by
  have he : (2*a+d)/2 = a := by omega
  obtain ⟨h,h0⟩ := h
  refine ⟨?_,by omega⟩
  intro j
  cases j with
  | zero =>
    simp only [Nat.testBit_succ, he, Nat.testBit_zero,decide_eq_true_eq]
    omega
  | succ j =>
    rw [Nat.testBit_succ (2*a+d) (j+1),Nat.testBit_succ (2*a+d) j,he]
    exact h j

/-- P contains the terminal states and is closed under valid predecessor steps.
Only the 4q triples with c < q and i,j ≤ 1 are inspected. -/
def Closed (q : ℕ) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ i j, i ≤ 1 → j ≤ 1 → P 0 i j) ∧
  ∀ c i j a b r, c < q → i+a ≤ 1 → j+b ≤ 1 → r < q →
    c+q*a = b+2*r → P r a b → P c i j

def Reaches (q c i j : ℕ) := ∀ P, Closed q P → P c i j

def Words (q c i j : ℕ) := ∃ x y, Allowed i x ∧ Allowed j y ∧ c+q*x = y

theorem wordsClosed (q : ℕ) : Closed q (Words q) := by
  constructor
  · intro i j hi hj
    exact ⟨0,0,by simp [Allowed,IsFibbinary,hi],by simp [Allowed,IsFibbinary,hj],by simp⟩
  · rintro c i j a b r _ hi hj _ eq ⟨x,y,hx,hy,e⟩
    exact ⟨_,_,push hi hx,push hj hy,by linarith⟩

theorem iff_words {q c i j : ℕ} (hc : c < q) :
    Reaches q c i j ↔ Words q c i j := by
  refine ⟨fun h => h _ (wordsClosed q),?_⟩
  rintro ⟨x,y,hx,hy,e⟩ P hP
  induction y using Nat.strong_induction_on generalizing c i j x with
  | h y ih =>
    by_cases h : y = 0
    · have h1 := hx.2
      have h2 := hy.2
      rw [show c=0 by omega]
      exact hP.1 i j (by omega) (by omega)
    have hq : q*(x%2) < q+1 := by
      have hle := Nat.mul_le_mul_left q (show x%2 ≤ 1 by omega)
      omega
    obtain ⟨r,er⟩ : ∃ r, c+q*(x%2) = y%2 + 2*r := by
      have he : c+q*(x%2) + 2*(q*(x/2)) = y := by
        rw [← e,add_assoc,mul_left_comm 2,←mul_add,Nat.mod_add_div]
      exact ⟨(c+q*(x%2))/2,by omega⟩
    have hr : r < q := by omega
    apply hP.2 c i j _ _ r hc hx.2 hy.2 hr er
    apply ih (y/2) (by omega) hr _ (peel hx) (peel hy)
    have hmul := congrArg (q * ·) (Nat.mod_add_div x 2)
    simp only [mul_add,mul_left_comm q 2] at hmul
    omega

def Good (x : ℕ) := x%4 = 1 ∧ IsFibbinary x

theorem suffix {x : ℕ} (h : Good x) : Allowed 0 (x/4) := by
  have ha : Allowed 0 x := ⟨h.2,by omega⟩
  have hh := (peel (peel ha)).1
  rw [Nat.div_div_eq_div_mul] at hh
  exact ⟨hh,by omega⟩

theorem oddWord {x : ℕ} (h : Allowed 0 x) : Good (4*x+1) := by
  have h0 : Allowed 1 (2*x+0) := push (by decide) h
  have h1 : Allowed 0 (2*(2*x+0)+1) := push (by decide) h0
  rw [show 2*(2*x+0)+1=4*x+1 by omega] at h1
  exact ⟨by omega,h1.1⟩

theorem quotient {q : ℕ} (hq : q%4=1) :
    Reaches q (q/4) 0 0 ↔ ∃ x, Good x ∧ Good (q*x) := by
  rw [iff_words (by omega : q/4 < q)]
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    refine ⟨_,oddWord hx,?_⟩
    rw [show q*(4*x+1) = 4*y+1 by linarith [show q=4*(q/4)+1 by omega]]
    exact oddWord hy
  · rintro ⟨x,hx,hy⟩
    refine ⟨_,_,suffix hx,suffix hy,?_⟩
    have hh := hx.1
    have he := congrArg (q * ·) (show x=4*(x/4)+1 by omega)
    rw [mul_add,mul_one,mul_left_comm] at he
    omega

def Upper (q : ℕ) := ∃ k : ℕ, 3*2^k ≤ 2*q ∧ q < 2*2^k

theorem scale {q : ℕ} (hq : 0 < q) : Upper q ∨ Upper (5*q) ∨ Upper (5*(5*q)) := by
  let k := Nat.log 2 q
  have hk : 2^k ≤ q := Nat.pow_log_le_self _ (by omega)
  have hk' : q < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hk'
  by_cases h : 3*2^k ≤ 2*q
  · exact .inl ⟨k,h,by omega⟩
  by_cases h' : 3*2^(k+2) ≤ 2*(5*q)
  · exact .inr (.inl ⟨k+2,h',by rw [pow_add];norm_num;omega⟩)
  rw [pow_add] at h'
  exact .inr (.inr ⟨k+4,by rw [pow_add];norm_num;omega,by rw [pow_add];norm_num;omega⟩)

/-- The alternating binary word is extremal among words with isolated ones. -/
theorem ceiling {x k : ℕ} (h : IsFibbinary x) (hk : x < 2*2^k) : 3*x < 4*2^k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    have h0 : Allowed 0 x := ⟨h,by omega⟩
    match k with
    | 0 => norm_num at hk ⊢; omega
    | 1 =>
      have := (peel h0).2
      norm_num at hk ⊢
      omega
    | k+2 =>
      rw [pow_succ,pow_succ] at hk ⊢
      by_cases he : x%2=0
      · have hh := ih (k+1) (by omega) (peel h0).1 (by rw [pow_succ];omega)
        rw [pow_succ] at hh
        omega
      have hh := (peel h0).2
      have hi := ih k (by omega) (peel (peel h0)).1 (by omega)
      omega

/-- No direct quotient lies in this gap between consecutive leading-bit ranges. -/
theorem gap {q k : ℕ} (hq : q%4=1) (hlo : 4*2^k ≤ 3*q) (hhi : 2*q ≤ 3*2^k) :
    ¬ Reaches q (q/4) 0 0 := by
  rw [quotient hq]
  rintro ⟨x,hx,hy⟩
  have hp := hx.1
  let j := Nat.log 2 x
  have hj : 2^j ≤ x := Nat.pow_log_le_self _ (by omega)
  have hj' : x < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at hj'
  have hu := ceiling hx.2 hj'
  have ht : q*x < 2*2^(k+j) := by
    rw [pow_add]
    linarith only [Nat.mul_le_mul_right x hhi,
      Nat.mul_lt_mul_of_pos_left hu (show 0 < 2^k by positivity)]
  have he := ceiling hy.2 ht
  rw [pow_add] at he
  linarith only [he,Nat.mul_le_mul hlo hj]

private theorem one : Good 1 := oddWord (x:=0) (by simp [Allowed,IsFibbinary])

private theorem appendOne {x k : ℕ} (h : Good x) (hk : 2 ≤ k) (hx : 2*x < 2^k) :
    Good (2^k+x) := by
  have hd : 4 ∣ 2^k := pow_dvd_pow 2 hk
  exact ⟨by have := h.1; omega, by simpa using block h.2 one.2 hx⟩

private theorem seed (k : ℕ) (hk : 2 ≤ k) :
    ∃ a c : ℕ, Good a ∧ 3*a+c = 2^k ∧ (c=1 ∨ c=5) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 4
    · interval_cases k
      · exact ⟨1,1,one,rfl,.inl rfl⟩
      · exact ⟨1,5,one,rfl,.inr rfl⟩
    obtain ⟨a,c,ha,he,hc⟩ := ih (k-2) (by omega) (by omega)
    refine ⟨_,c,appendOne ha (show 2 ≤ k-2 by omega) (by omega),?_,hc⟩
    rw [show (2:ℕ)^k = 2^(k-2)*4 by
      rw [show (4:ℕ)=2^2 by decide, ←pow_add,show k-2+2=k by omega]]
    omega

/-- All the first admissible odd multipliers above the lower band boundary. -/
theorem edge (k : ℕ) (hk : 2 ≤ k) :
    Reaches (3*2^k+1) ((3*2^k+1)/4) 0 0 := by
  have hd : 4 ∣ 2^k := pow_dvd_pow 2 hk
  rw [quotient (by omega)]
  obtain ⟨a,c,ha,he,hc⟩ := seed k hk
  have ha' := appendOne ha hk (by omega)
  rcases hc with rfl|rfl
  · refine ⟨_,ha',?_⟩
    have hg := appendOne ha (show 2 ≤ k+k+2 by omega)
      (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ k+k+2 by omega);omega)
    rw [pow_add,pow_add] at hg
    convert hg using 1
    nlinarith [congrArg (fun z : ℕ => z*2^k) he]
  · have hb := appendOne ha' (show 2 ≤ k+2 by omega) (by rw [pow_add];norm_num;omega)
    refine ⟨_,hb,?_⟩
    have hg := appendOne ha (show 2 ≤ k+k+4 by omega)
      (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ k+k+4 by omega);omega)
    rw [pow_add,pow_add] at hg
    convert hg using 1
    rw [pow_add]
    nlinarith [congrArg (fun z : ℕ => z*2^k) he]

def Factors (L : List ℕ) := ∀ n ∈ L, Good n

def UpperTest := ∀ q : ℕ, q%4=1 → Upper q → Reaches q (q/4) 0 0

private theorem five : Good 5 := by
  have one : Good 1 := oddWord (x:=0) (by simp [Allowed,IsFibbinary])
  exact oddWord (x:=1) ⟨one.2,by decide⟩

private theorem extend {q : ℕ} (h : ∃ L, Factors L ∧ Good (5*q*L.prod)) :
    ∃ L, Factors L ∧ Good (q*L.prod) := by
  obtain ⟨L,hl,hg⟩ := h
  refine ⟨5::L,?_,by rw [List.prod_cons,←mul_assoc,mul_comm q];exact hg⟩
  intro n hn
  rcases List.mem_cons.mp hn with rfl|hn
  · exact five
  exact hl _ hn

theorem clear (test : UpperTest) (q : ℕ) (hq : q%4=1) :
    ∃ L, Factors L ∧ Good (q*L.prod) := by
  have aux (n : ℕ) (hn : n%4=1) (hu : Upper n) :
      ∃ L, Factors L ∧ Good (n*L.prod) := by
    obtain ⟨x,hx,he⟩ := (quotient hn).mp (test n hn hu)
    exact ⟨[x],by simpa [Factors] using hx,by simpa using he⟩
  rcases scale (by omega : 0 < q) with h|h|h
  · exact aux q hq h
  · exact extend (aux _ (by omega) h)
  · exact extend (extend (aux _ (by omega) h))

theorem primes (test : UpperTest) : OMA.R_oeis_a269363_R2_H1_R1.H2 := by
  intro p hp hp2
  have hodd := hp.odd_of_ne_two hp2
  rw [Nat.odd_iff] at hodd
  by_cases h : p%4=1
  · obtain ⟨L,hl,hr⟩ := clear test p h
    exact ⟨L,[p*L.prod],hl,by simpa [Good] using hr,.inl (by simp)⟩
  obtain ⟨L,hl,hr⟩ := clear test (3*p) (by omega)
  refine ⟨9::L,[3*p*L.prod],?_,by simpa [Good] using hr,.inr (by simp;ring)⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨rfl,OMA.R_oeis_a269363_R2.first_compatible⟩
  exact hl x hx

theorem connected (test : UpperTest) : OMA.R_oeis_a269363_R2.H1 :=
  OMA.R_oeis_a269363_R2_H1_R1.main OMA.solution (primes test)

end A269363.Carry
#print axioms A269363.Carry.quotient
#print axioms A269363.Carry.connected
#print axioms A269363.Carry.gap
#print axioms A269363.Carry.edge
