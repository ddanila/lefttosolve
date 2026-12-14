import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
A373443. Source: Somu and Tran, Journal of Integer Sequences 27 (2024),
Table 1. Uses the practical multiplier from R1.H2.R1 and the parent's
seven-adic chain argument. For each of six scales and sixteen intervals,
the two surviving roots modulo P determine x and the normalized gap t
modulo P. Enumerate these progressions and check explicit divisors or
practical representations. The kernel checks all pruning and witnesses.
-/

open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1 A373443Bridge A373443LiftBase


private def G (x v q r : ℤ) := q+r*(2*v*r-4*x+1)
private theorem digit (t d : ℤ) (hd : ¬ 7 ∣ d) :
    ∃ i : ℕ, i < 7 ∧ 7 ∣ t + d*i := by
  have table : ∀ a b : Fin 7, b.val ≠ 0 →
      ∃ i : Fin 7, 7 ∣ (a.val : ℤ) + b.val*(i.val : ℤ) := by decide +kernel
  obtain ⟨i,hi⟩ := table ⟨(t%7).toNat,by omega⟩ ⟨(d%7).toNat,by omega⟩ (by simp; omega)
  refine ⟨i.val,i.isLt,?_⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (7:ℤ) ≠ 0))] at hi
  obtain ⟨k,hk⟩ := hi
  use k + t/7 + d/7*i.val
  rw [Int.emod_def, Int.emod_def] at hk
  linear_combination hk

private theorem liftRoot (x v q r : ℕ) (hr : r < 7)
    (h : 7 ∣ G x v q r) (hd : ¬ (7:ℤ) ∣ 4*(v:ℤ)*r-4*x+1)
    (b : ℕ) :
    ∃ s : ℕ, s < 7^(b+1) ∧ s%7 = r ∧ (7:ℤ)^(b+1) ∣ G x v q s := by
  induction b with
  | zero => exact ⟨r,by simpa,Nat.mod_eq_of_lt hr,by simpa⟩
  | succ b ih =>
    obtain ⟨s,hs,hsr,t,ht⟩ := ih
    obtain ⟨i,hi,k,hk⟩ := digit t (4*v*(s:ℤ)-4*x+1) (by
      rintro ⟨k,hk⟩
      apply hd
      use k-4*v*(s/7:ℕ)
      have e : (s:ℤ) = r+7*(s/7:ℕ) := by omega
      linear_combination hk - 4*(v:ℤ)*e)
    let p := 7^(b+1)
    refine ⟨s+p*i,?_,?_,?_⟩
    · rw [pow_succ 7 (b+1)]
      have := Nat.mul_le_mul_left p (show i ≤ 6 by omega)
      change s < p at hs
      change s+p*i < p*7
      omega
    · have hp : 7 ∣ p := dvd_pow_self _ (by omega)
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp i),add_zero,Nat.mod_mod,hsr]
    · use k + 7^b*2*v*i^2
      unfold G at *
      unfold p
      push_cast
      rw [pow_succ 7 (b+1),pow_succ 7 b]
      rw [pow_succ] at ht
      linear_combination ht + (7:ℤ)^b*7*hk



private def H (k : ℕ) := k*(2*k-1)
private theorem castH (k : ℕ) : (H k : ℤ) = 2*(k:ℤ)*k-k := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (hex_add k)
  push_cast at h
  unfold H
  omega


private theorem residue {x v q n z r p : ℕ}
    (hz : z ≤ x) (en : H x = n+v*q)
    (e : (p:ℤ) ∣ G x v q r) (he : z ≡ v*r [MOD p]) :
    n ≡ H (x-z) [MOD p] := by
  have hn := congrArg (Nat.cast : ℕ → ℤ) en
  rw [castH] at hn
  push_cast at hn
  rw [Nat.modEq_iff_dvd,castH,Nat.cast_sub hz]
  rw [Nat.modEq_iff_dvd] at he
  push_cast at he
  convert dvd_add (dvd_mul_of_dvd_right e (v:ℤ))
    (dvd_mul_of_dvd_right he (4*(x:ℤ)-1-2*(z+v*r))) using 1 <;> try rfl
  unfold G
  linear_combination hn


private theorem sigma (a : ℕ) :
    (∑ d ∈ (2^a).divisors, d) = 2*2^a-1 := by
  rw [Nat.sum_divisors_prime_pow (by norm_num)]
  simpa [pow_succ'] using geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)

private theorem cover {n k m : ℕ} (hn : n ∈ S) (hp : IsPractical m)
    (hc : n ≡ H k [MOD m]) (hk : H k < n)
    (hb : n-H k ≤ m*((∑ d ∈ m.divisors, d)+1)) : False := by
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hk.le).mp hc.symm
  have hqpos := Nat.pos_of_mul_pos_left (show 0 < m*q by omega)
  rw [hq] at hb
  exact hn.2 ⟨m*q,k,pracMul hp hqpos (Nat.le_of_mul_le_mul_left hb hp.1),by unfold H at *; omega⟩


private theorem base (a b : ℕ) (ha : 4 ≤ 2^a) :
    IsPractical (2^a*7^b) ∧
    (∑ d ∈ (2^a*7^b).divisors,d) = (2*2^a-1)*((7*7^b-1)/6) := by
  have eq (j : ℕ) : (∑ d ∈ (2^a*7^j).divisors,d) = (2*2^a-1)*((7*7^j-1)/6) := by
    rw [Nat.Coprime.sum_divisors_mul (((by decide : Nat.Coprime 2 7).pow_left a).pow_right j),
      sigma,Nat.sum_divisors_prime_pow (by norm_num)]
    congr 1
    have := geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 7) (j+1)
    rw [pow_succ'] at this
    omega
  refine ⟨?_,eq b⟩
  induction b with
  | zero => simpa using twoPrac a
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    apply pracMul ih (by decide)
    rw [eq]
    have h : 0 < 7^b := by positivity
    have := Nat.mul_le_mul_right ((7*7^b-1)/6) (show 7 ≤ 2*2^a-1 by omega)
    omega

private theorem gap {x M y z U : ℕ} (hy : y ≤ z)
    (hz : z*M ≤ x) (hu : x ≤ U*M) :
    H (x-y*M) ≤ H (x-z*M)+(z-y)*(4*U-2*(z+y))*M*M := by
  have h := Nat.mul_le_mul_right M hy
  have h1 := hex_add (x-y*M)
  have h2 := hex_add (x-z*M)
  change H _ + _ = _ at h1 h2
  have h3 : x-y*M = (x-z*M)+(z-y)*M := by rw [Nat.sub_mul]; omega
  have h4 : 4*(x-z*M)+2*((z-y)*M) ≤ (4*U-2*(z+y))*M := by
    rw [Nat.sub_mul,Nat.sub_mul]
    simp only [add_mul,mul_assoc]
    omega
  rw [h3] at h1 ⊢
  nlinarith only [h1,h2,Nat.mul_le_mul_left ((z-y)*M) h4,Nat.zero_le ((z-y)*M)]


private structure Box (V L U M : ℕ) where
  x : ℕ
  q : ℕ
  n : ℕ
  hn : n ∈ S
  hm : ∃ t : ℕ, M = 2^t
  lo : L*M ≤ x
  hi : x < U*M

  hc : n ≡ H x [MOD V*M]
  hb : n ≤ H x
  hl : 32*(V*M)^2 ≤ n
  en : H x = n+V*M*q
  hp : 0 < V*M
  h0 : (7:ℤ) ∣ G x (V*M:ℕ) q 0
  h6 : (7:ℤ) ∣ G x (V*M:ℕ) q 6

private def valid (V L U p r y : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (U ≤ y+4*V)
  | (z,a,i)::ls =>
    let w := 2^a
    let d := 7^i
    decide (y ≤ z ∧ z ≤ L ∧ 4 ≤ w ∧ V%w = 0 ∧ z%w = 0 ∧ p%d = 0 ∧
      (z%d = V*r%d ∨ (d = 7 ∧ (z%7 = V*6%7 ∨ z%7 = V*0%7))) ∧
      (z-y)*(4*U-2*(z+y)) ≤ w*d*((2*w-1)*((7*d-1)/6)+1)) &&
    valid V L U p r z ls

private theorem scale {w d M : ℕ} (hw : 4 ≤ w) (hm : 1 ≤ M) :
    w*d*((2*w-1)*((7*d-1)/6)+1)*M*M ≤
    w*M*d*((2*(w*M)-1)*((7*d-1)/6)+1) := by
  let c := (7*d-1)/6
  by_cases hd : d = 0
  · simp [hd]
  have h : (2*w-1)*M + (M-1) = 2*(w*M)-1 := by
    rw [Nat.sub_mul,mul_assoc]
    have := Nat.mul_le_mul_right M hw
    omega
  have hh : ((2*w-1)*c+1)*M ≤ (2*(w*M)-1)*c+1 := by
    have hc : 1 ≤ c := by unfold c; omega
    rw [← h]
    nlinarith [Nat.mul_le_mul_left (M-1) hc,show M-1+1=M by omega]
  convert Nat.mul_le_mul_left (w*M*d) hh using 1
  unfold c
  ring

private theorem chainSound {V L U M p r : ℕ} (c : Box V L U M)
    (er : (p:ℤ) ∣ G c.x (V*M : ℕ) c.q r)
    (y : ℕ) (hy : c.n ≤ H (c.x-y*M))
    (ls : List (ℕ × ℕ × ℕ)) (ok : valid V L U p r y ls) : False := by
  obtain ⟨t,ht⟩ := c.hm
  have hm : 1 ≤ M := ht.symm ▸ Nat.one_le_pow _ _ (by decide)
  induction ls generalizing y with
  | nil =>
    simp [valid] at ok
    have h := Nat.mul_le_mul_right M ok

    rw [add_mul,mul_assoc] at h
    have hu := c.hi
    have hv := c.hp
    have hlt : c.x-y*M < 4*(V*M) := by omega
    have hl := c.hl
    unfold H at hy
    nlinarith only [hy,hl,hex_add (c.x-y*M),Nat.mul_self_lt_mul_self hlt,Nat.zero_le (c.x-y*M)]
  | cons step ls ih =>
    obtain ⟨z,a,i⟩ := step
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hyz,hz,hw,hv,hz',hp,hr,hgap⟩,ok⟩ := ok
    apply ih z _ ok
    have hzx := (Nat.mul_le_mul_right M hz).trans c.lo
    by_contra! hlt
    have h7 : c.n ≡ H (c.x-z*M) [MOD 7^i] := by
      rcases hr with h | ⟨h,h'⟩
      · apply residue hzx c.en (dvd_trans (by exact_mod_cast Nat.dvd_of_mod_eq_zero hp :
          ((7^i:ℕ):ℤ) ∣ (p:ℤ)) er)
        rw [mul_right_comm V M r]
        exact Nat.ModEq.mul_right M h

      · rw [h]
        rcases h' with hh|hh
        · apply residue hzx c.en c.h6
          rw [mul_right_comm V M 6]
          exact Nat.ModEq.mul_right M hh
        · apply residue hzx c.en c.h0
          rw [mul_right_comm V M 0]
          exact Nat.ModEq.mul_right M hh
    have h2 : c.n ≡ H (c.x-z*M) [MOD 2^a*M] := by
      refine (c.hc.of_dvd
        (mul_dvd_mul (Nat.dvd_of_mod_eq_zero hv) (dvd_refl M))).trans (hex_congr ?_)
      symm
      rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _),Nat.sub_sub_self hzx]
      exact mul_dvd_mul (Nat.dvd_of_mod_eq_zero hz') (dvd_refl M)
    have hpow : 2^a*M = 2^(a+t) := by rw [pow_add,ht]
    have he := base (a+t) i (by rw [← hpow]; exact hw.trans (Nat.le_mul_of_pos_right _ hm))
    rw [← hpow] at he
    have cp : Nat.Coprime (2^a*M) (7^i) := by
      rw [hpow]
      exact ((by decide : Nat.Coprime 2 7).pow_left _).pow_right _
    apply cover c.hn he.1 ((Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h2,h7⟩) hlt
    rw [he.2]
    have h := gap hyz hzx c.hi.le
    have hh := (Nat.mul_le_mul_right M (Nat.mul_le_mul_right M hgap)).trans (scale hw hm)
    omega


private inductive RootTree where
  | keep
  | cut (ls : List (ℕ × ℕ × ℕ))
  | fork (a b c d e f g : RootTree)

private def test (V L U P : ℕ) (xs : List ℕ) (p r : ℕ) : RootTree → Bool
  | .keep => decide (p = P ∧ r ∈ xs)
  | .cut ls => valid V L U p r 0 ls
  | .fork a b c d e f g =>
    decide (P%(7*p) = 0) && test V L U P xs (7*p) r a &&
      test V L U P xs (7*p) (r+p) b && test V L U P xs (7*p) (r+2*p) c &&
      test V L U P xs (7*p) (r+3*p) d && test V L U P xs (7*p) (r+4*p) e &&
      test V L U P xs (7*p) (r+5*p) f && test V L U P xs (7*p) (r+6*p) g

private theorem treeSound {V L U M P R : ℕ} (C : Box V L U M)
    (er : (P:ℤ) ∣ G C.x (V*M : ℕ) C.q R) (hR : R < P)
    (xs : List ℕ) (t : RootTree) (p r : ℕ) (hp : 0 < p) (hd : p ∣ P) (hr : R%p = r)
    (h : test V L U P xs p r t) : R ∈ xs := by
  induction t generalizing p r with
  | keep =>
    simp only [test,decide_eq_true_eq] at h
    rw [h.1,Nat.mod_eq_of_lt hR] at hr
    exact hr.symm ▸ h.2
  | cut ls =>
    exfalso
    refine chainSound (p := p) (r := r) C ?_ 0 (by simpa using C.hb) ls h
    have e : r ≡ R [MOD p] := hr ▸ Nat.mod_modEq _ _
    have h' := dvd_trans (show (p:ℤ) ∣ P by exact_mod_cast hd) er
    convert dvd_add h' (dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp e)
      (4*(C.x:ℤ)-1-2*(V*M:ℕ)*(r+R))) using 1 <;> try rfl
    unfold G
    ring
  | fork a b c d e f g ia ib ic id ie iff1 ig =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hd',ha⟩,hb⟩,hc⟩,hd''⟩,he⟩,hf⟩,hg⟩ := h
    have hd7 := Nat.dvd_of_mod_eq_zero hd'
    have hp7 : 0 < 7*p := by omega
    let u := R%(7*p)
    have hu : u < 7*p := Nat.mod_lt _ hp7
    have hu' : u%p = r := (Nat.mod_mod_of_dvd _ (dvd_mul_left p 7)).trans hr
    have hq : u/p < 7 := (Nat.div_lt_iff_lt_mul hp).mpr hu
    have eq := Nat.mod_add_div u p
    have hh : u = r ∨ u = r+p ∨ u = r+2*p ∨ u = r+3*p ∨ u = r+4*p ∨ u = r+5*p ∨ u = r+6*p := by
      interval_cases hq' : u/p <;> simp only [mul_zero,mul_one,mul_two,
        show p*3=3*p by ring,show p*4=4*p by ring,show p*5=5*p by ring,show p*6=6*p by ring] at eq <;> omega
    rcases hh with h|h|h|h|h|h|h
    · exact ia _ _ hp7 hd7 h ha
    · exact ib _ _ hp7 hd7 h hb
    · exact ic _ _ hp7 hd7 h hc
    · exact id _ _ hp7 hd7 h hd''
    · exact ie _ _ hp7 hd7 h he

    · exact iff1 _ _ hp7 hd7 h hf
    · exact ig _ _ hp7 hd7 h hg

private theorem pairEq {x v q r s b : ℕ} (hr : r%7 = 0) (hs : s%7 = 6)
    (er : (7:ℤ)^b ∣ G x v q r) (es : (7:ℤ)^b ∣ G x v q s) :
    4*x ≡ 1+2*v*(r+s) [MOD 7^b] ∧
    q ≡ 2*v*(r*s) [MOD 7^b] := by
  obtain ⟨i,_,k,hk⟩ := digit (-1) ((s:ℤ)-r) (by omega)
  have hc : IsCoprime (7:ℤ) ((s:ℤ)-r) :=
    ⟨-k,i,by linear_combination hk⟩
  have he : (7:ℤ)^b ∣ 4*(x:ℤ)-(1+2*v*(r+s)) := by
    apply (show IsCoprime ((7:ℤ)^b) _ from hc.pow_left).dvd_of_dvd_mul_left
    convert dvd_sub er es using 1
    unfold G
    ring
  constructor
  · symm
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact he
  · symm
    rw [Nat.modEq_iff_dvd]
    push_cast
    convert dvd_add er (dvd_mul_of_dvd_right he (r:ℤ)) using 1 <;> try rfl
    unfold G
    ring

private def verify (q n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (k,a,d,e) := w
  decide ((1 < d ∧ d < q ∧ q%d = 0) ∨
    (n = 2^a*d*e + H k ∧ 0 < d ∧ d ≤ 2*2^a ∧ 0 < e ∧ e ≤ 2^a*d))

private theorem witnessSound {n q : ℕ} (hn : n ∈ S) (hq : q.Prime)
    (w : ℕ × ℕ × ℕ × ℕ) (hw : verify q n w) : False := by
  obtain ⟨k,a,d,e⟩ := w
  simp only [verify,decide_eq_true_eq] at hw
  rcases hw with ⟨h1,h2,h3⟩|⟨he,h1,h2,h3,h4⟩
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h3) with h|h <;> omega
  · have hp := pracMul (twoPrac a) h1 (by rw [sigma]; omega)
    have h := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ hp.1.ne')
    exact hn.2 ⟨_,k,pracMul hp h3 (by omega),by unfold H at he; omega⟩

private def scan (l u p r : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (u/p+1-l/p)).all fun i => f (r%p+p*(l/p+i))

private theorem scanSound {l u p r z : ℕ} {f : ℕ → Bool} (hl : l ≤ z) (hu : z ≤ u)
    (he : z ≡ r [MOD p]) (h : scan l u p r f) : f z := by
  have a := Nat.div_le_div_right hl (c := p)
  have b := Nat.div_le_div_right hu (c := p)
  have hh := List.all_eq_true.mp h (z/p-l/p) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le a,← show z%p = r%p from he,Nat.mod_add_div] at hh
  exact hh

private theorem special (hn : 10190519 ∈ S) : False := by
  have hp := pracMul (twoPrac 2) (by decide : 0 < 7) (by decide)
  have hp' := pracMul hp (by decide : 0 < 19) (by decide)
  have h := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self _ hp'.1.ne')
  exact hn.2 ⟨_,2239,pracMul hp' (by decide : 0 < 313) (by norm_num at h ⊢; omega),by decide⟩

private abbrev Witness := ℕ × ℕ × ℕ × ℕ

private def checkPoint (V x t : ℕ) (ws : List Witness) : Bool :=
  let w := V/2
  let k := x-7*w
  let n := H x-V*t
  let p := (n-H k)/(w*7)
  let q := (n-H (k+2*w))/(w*7)
  if 1332329 < n ∧ n%5 ≥ 2 ∧ n%3 ≠ 0 ∧ n%9 ≠ 1 ∧
     p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ q%3 ≠ 0 ∧ q%5 ≠ 0 then
    decide (n = 10190519) || ws.any (fun z => verify p n z || verify q n z)
  else true

private def screen (V L U P inv r s : ℕ) (ws : List Witness) : Bool :=
  scan L (U-1) P (inv*(1+2*V*(r+s))) fun x =>
  let w := V/2
  let floor := max (128*w^2) (H (x-7*w+2*w)+w*7*(15*w+1))
  if L ≤ x ∧ x < U ∧ 8*w < x ∧ floor ≤ H x then
    scan 0 ((H x-floor)/V) P (2*V*(r*s)) fun t =>
      if t ≤ (H x-floor)/V then checkPoint V x t ws else true
  else true

private structure Cert where
  b : ℕ
  inv : ℕ
  rs : List ℕ
  tr : RootTree
  ss : List ℕ
  ts : RootTree
  ws : List Witness

private def checks (V L U : ℕ) (c : Cert) : Bool :=
  let P := 7^(c.b+1)
  decide (4*c.inv%P=1) && test V L U P c.rs 7 0 c.tr && test V L U P c.ss 7 6 c.ts &&
    c.rs.all fun r => c.ss.all fun s => screen V L U P c.inv r s c.ws

private theorem pointSound {n k w p q t : ℕ} (hn : n ∈ S) (hw : 32 ≤ w)
    (hn' : 1332329 < n) (h9 : ¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9])
    (h5 : 2 ≤ n%5) (hp : p.Prime) (hq : q.Prime) (hl : 15*w < q) (hl' : q < p)
    (ep : n = H k+w*7*p) (eq : n = H (k+2*w)+w*7*q)
    (en : H (k+7*w) = n+2*w*t) (ws : List Witness)
    (ok : checkPoint (2*w) (k+7*w) t ws) : False := by
  have h3 : n%3 ≠ 0 := by
    intro e
    apply h9
    rcases (show n%9 = 0 ∨ n%9 = 3 ∨ n%9 = 6 by omega) with h|h|h
    · exact ⟨1,by unfold Nat.ModEq; norm_num; omega⟩
    · exact ⟨4,by unfold Nat.ModEq; norm_num; omega⟩
    · exact ⟨2,by unfold Nat.ModEq; norm_num; omega⟩
  have h1 : n%9 ≠ 1 := fun h => h9 ⟨0,by unfold Nat.ModEq; norm_num; omega⟩
  have rem {p d : ℕ} (h : p.Prime) (h1 : 1 < d) (h2 : d < p) : p%d ≠ 0 := by
    intro e
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero e) with h|h <;> omega
  have he : (n-H k)/(w*7) = p := by
    rw [ep,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]
  have he' : (n-H (k+2*w))/(w*7) = q := by
    rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]
  simp only [checkPoint,Nat.mul_div_cancel_left _ (by decide : 0 < 2),en,
    Nat.add_sub_cancel_right,he,he'] at ok
  rw [if_pos ⟨hn',h5,h3,h1,rem hp (by decide) (by omega),rem hp (by decide) (by omega),
    rem hq (by decide) (by omega),rem hq (by decide) (by omega)⟩] at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with e | ⟨z,_,h|h⟩
  · exact special (e ▸ hn)
  · exact witnessSound hn hp z h
  · exact witnessSound hn hq z h

private theorem screenSound {w k q t n L U P inv r s : ℕ}
    (hw : 32 ≤ w) (hk : w < k) (lo : L ≤ k+7*w) (hi : k+7*w < U)
    (hl : 128*w^2 ≤ n) (hq : 15*w < q)
    (eq : n = H (k+2*w)+w*7*q)
    (en : H (k+7*w) = n+2*w*t)
    (hx : 4*(k+7*w) ≡ 1+2*(2*w)*(r+s) [MOD P])
    (ht : t ≡ 2*(2*w)*(r*s) [MOD P]) (hinv : 4*inv%P=1) (hP : 1 < P)
    {ws : List Witness} (ok : screen (2*w) L U P inv r s ws) :
    checkPoint (2*w) (k+7*w) t ws := by
  have he : inv*4 ≡ 1 [MOD P] := by
    rw [mul_comm,Nat.ModEq,Nat.mod_eq_of_lt hP]; exact hinv
  have e := (he.symm.mul_right (k+7*w)).trans (by rw [mul_assoc]; exact hx.mul_left inv :
    inv*4*(k+7*w) ≡ inv*(1+2*(2*w)*(r+s)) [MOD P])
  rw [one_mul] at e
  have h := scanSound lo (show k+7*w ≤ U-1 by omega) e ok
  let m := max (128*w^2) (H (k+7*w-7*w+2*w)+w*7*(15*w+1))
  have hm : m ≤ n := by
    unfold m
    rw [Nat.add_sub_cancel_right]
    exact max_le hl (by rw [eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _)
  have he' : t ≤ (H (k+7*w)-m)/(2*w) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*w),mul_comm]
    omega
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  rw [
    if_pos (show L ≤ k+7*w ∧ k+7*w < U ∧ 8*w < k+7*w ∧ m ≤ H (k+7*w)
      from ⟨lo,hi,by omega,by omega⟩)] at h
  have hh := scanSound (Nat.zero_le t) he' ht h
  rw [if_pos he'] at hh; exact hh

private theorem solve {n a k p q L U : ℕ} (hn : n ∈ S)
    (h9 : ¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) (h5 : 2 ≤ n%5) (hn' : 1332329 < n)
    (w : ℕ) (hw' : w = 2^a) (hw : 32 ≤ w) (hl : 128*w^2 ≤ n)
    (hk : w < k) (lo : L ≤ k+7*w) (hi : k+7*w < U)
    (hb : n ≤ H (k+7*w)) (hc : n ≡ H (k+7*w) [MOD 2*w*7])
    (hp : p.Prime) (hq : q.Prime) (hql : 15*w < q) (hl' : q < p)
    (e : 7*q+8*k+8*w = 7*p+2)
    (ep : n = H k+w*7*p) (eq : n = H (k+2*w)+w*7*q)
    (c : Cert) (ok : checks (2*w) L U c) : False := by
  let v := 2*w
  let x := k+7*w
  have hv : ¬ 7 ∣ v := by
    unfold v
    rw [hw',← pow_succ']
    exact fun h => (by decide : ¬ 7 ∣ 2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow h)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hb).mp hc
  let t := 7*j
  have en : H x = n+v*t := by unfold x v t; rw [← mul_assoc]; omega
  have h0 : (7:ℤ) ∣ G x v t 0 := by simp [G,t]
  have h6 : (7:ℤ) ∣ G x v t 6 := by unfold G x v t; push_cast; omega
  have d0 : ¬ (7:ℤ) ∣ 4*(v:ℤ)*0-4*x+1 := by unfold v x at *; push_cast; omega
  have d6 : ¬ (7:ℤ) ∣ 4*(v:ℤ)*6-4*x+1 := by unfold v x at *; push_cast; omega
  obtain ⟨r,hr,hr0,er⟩ := liftRoot x v t 0 (by decide) h0 d0 c.b
  obtain ⟨s,hs,hs6,es⟩ := liftRoot x v t 6 (by decide) h6 d6 c.b
  let C : Box (2*w) L U 1 := ⟨x,t,n,hn,⟨0,rfl⟩,by simpa using lo,by simpa using hi,
    by rw [mul_one]; exact hc.of_dvd (dvd_mul_right _ _),hb,
    by rw [mul_one]; nlinarith,by rw [mul_one]; exact en,by omega,
    by rw [mul_one]; exact h0,by rw [mul_one]; exact h6⟩
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hinv,rt⟩,st⟩,all⟩ := ok
  have hd : 7 ∣ 7^(c.b+1) := dvd_pow_self _ (by omega)
  have rm := treeSound C (R := r) (by rw [mul_one]; push_cast; exact er)
    hr c.rs c.tr 7 0 (by decide) hd hr0 rt
  have sm := treeSound C (R := s) (by rw [mul_one]; push_cast; exact es)
    hs c.ss c.ts 7 6 (by decide) hd hs6 st
  obtain ⟨hx,ht⟩ := pairEq hr0 hs6 er es
  have h := List.all_eq_true.mp (List.all_eq_true.mp all r rm) s sm
  exact pointSound hn hw hn' h9 h5 hp hq hql hl' ep eq en c.ws
    (screenSound hw hk lo hi hl hql eq en hx ht hinv (by rw [pow_succ]; have hpow : 0 < 7^c.b := (by positivity); omega) h)

private def c8_32 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(196,2,3)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) .keep) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(336,4,2)]) (.fork .keep .keep (.cut [(168,3,3)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[251, 300, 48, 342],(.fork (.fork (.cut [(164,2,3)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) .keep .keep) (.cut [(192,6,2)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(304,4,2)]) (.fork .keep (.cut [(136,3,3)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) .keep)),[]⟩
private theorem ok8_32 : checks 256 1024 1056 c8_32 := by decide +kernel
private def c8_33 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(196,2,3)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) .keep) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(336,4,2)]) (.fork .keep .keep (.cut [(168,3,3)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[251, 300, 48, 342],(.fork (.fork (.cut [(164,2,3)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) .keep .keep) (.cut [(192,6,2)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(304,4,2)]) (.fork .keep (.cut [(136,3,3)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) .keep)),[(0, 0, 31, 0), (0, 0, 43, 0)]⟩
private theorem ok8_33 : checks 256 1056 1088 c8_33 := by decide +kernel
private def c8_34 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(196,2,3)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) .keep) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(336,4,2)]) (.fork .keep .keep (.cut [(168,3,3)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[251, 300, 48, 342],(.fork (.fork (.cut [(164,2,3)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) .keep .keep) (.cut [(192,6,2)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) .keep)),[(0, 0, 29, 0), (715, 7, 17, 519)]⟩
private theorem ok8_34 : checks 256 1088 1120 c8_34 := by decide +kernel
private def c8_35 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(196,2,3)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) .keep) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork .keep .keep (.cut [(168,3,3)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[251, 300, 48],(.fork (.fork (.cut [(164,2,3)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) .keep .keep) (.cut [(192,6,2)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) (.cut [(1116,2,3)]))),[]⟩
private theorem ok8_35 : checks 256 1120 1152 c8_35 := by decide +kernel
private def c8_36 : Cert := ⟨2,86,[0, 294, 91],(.fork (.fork .keep (.cut [(196,2,3)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) .keep) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork (.cut [(1148,2,3)]) .keep (.cut [(168,3,3)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[300, 48],(.fork (.fork (.cut [(164,2,3)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3),(640,7,1)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) (.cut [(1116,2,3)]))),[]⟩
private theorem ok8_36 : checks 256 1152 1184 c8_36 := by decide +kernel
private def c8_37 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(196,2,3)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork (.cut [(1148,2,3)]) .keep (.cut [(168,3,3),(640,7,1)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[300, 48],(.fork (.fork (.cut [(164,2,3),(640,7,1)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3),(640,7,1)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) (.cut [(1116,2,3)]))),[]⟩
private theorem ok8_37 : checks 256 1184 1216 c8_37 := by decide +kernel
private def c8_38 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork (.cut [(1148,2,3)]) .keep (.cut [(168,3,3),(640,7,1)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[300, 48],(.fork (.fork (.cut [(164,2,3),(640,7,1)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2),(640,7,1)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3),(640,7,1)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) (.cut [(1116,2,3)]))),[]⟩
private theorem ok8_38 : checks 256 1216 1248 c8_38 := by decide +kernel
private def c8_39 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork (.cut [(1148,2,3)]) .keep (.cut [(168,3,3),(640,7,1)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[300, 48],(.fork (.fork (.cut [(164,2,3),(640,7,1)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2),(640,7,1)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3),(640,7,1)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) (.cut [(1116,2,3)]))),[]⟩
private theorem ok8_39 : checks 256 1248 1280 c8_39 := by decide +kernel
private def c8_40 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork (.cut [(1148,2,3)]) .keep (.cut [(168,3,3),(640,7,1)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[300, 48],(.fork (.fork (.cut [(164,2,3),(640,7,1)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2),(640,7,1)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.fork .keep (.cut [(136,3,3),(192,6,1),(640,7,1)]) (.cut [(332,2,3)]) (.cut [(528,4,3)]) (.cut [(724,2,3)]) (.cut [(920,3,3)]) (.cut [(1116,2,3)]))),[]⟩
private theorem ok8_40 : checks 256 1280 1312 c8_40 := by decide +kernel
private def c8_41 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.fork (.cut [(1148,2,3)]) .keep (.cut [(168,3,3),(640,7,1)]) (.cut [(364,2,3)]) (.cut [(560,4,3)]) (.cut [(756,2,3)]) (.cut [(952,3,3)]))),[300],(.fork (.fork (.cut [(164,2,3),(640,7,1)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2),(640,7,1)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[]⟩
private theorem ok8_41 : checks 256 1312 1344 c8_41 := by decide +kernel
private def c8_42 : Cert := ⟨2,86,[0],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.cut [(1344,6,2)])),[],(.fork (.fork (.cut [(164,2,3),(192,6,1),(640,7,1)]) (.cut [(360,3,3)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) (.cut [(1340,2,3)])) (.cut [(192,6,2),(640,7,1)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[]⟩
private theorem ok8_42 : checks 256 1344 1376 c8_42 := by decide +kernel
private def c8_43 : Cert := ⟨2,86,[0],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.cut [(1344,6,2)])),[300],(.fork (.fork (.cut [(164,2,3),(192,6,1),(640,7,1)]) (.cut [(360,3,3),(896,7,1)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.cut [(192,6,2),(640,7,1)]) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[]⟩
private theorem ok8_43 : checks 256 1376 1408 c8_43 := by decide +kernel
private def c8_44 : Cert := ⟨2,86,[0],(.fork (.fork .keep (.cut [(196,2,3),(640,7,1)]) (.cut [(392,3,3),(896,7,1)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) (.cut [(980,2,3)]) (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.cut [(1344,6,2)])),[6, 300, 258],(.fork (.fork .keep (.cut [(360,3,3),(896,7,1)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.fork (.cut [(584,3,3)]) (.cut [(780,2,3)]) (.cut [(976,4,3)]) (.cut [(192,6,2),(1172,2,3)]) (.cut [(1368,3,3)]) .keep (.cut [(388,2,3),(896,7,1)])) (.cut [(416,5,2)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[]⟩
private theorem ok8_44 : checks 256 1408 1440 c8_44 := by decide +kernel
private def c8_45 : Cert := ⟨2,86,[0, 49, 245],(.fork (.fork .keep .keep (.cut [(392,3,3),(896,7,1)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) .keep (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.cut [(1344,6,2)])),[6, 300, 258],(.fork (.fork .keep (.cut [(360,3,3),(896,7,1)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) (.cut [(948,2,3)]) (.cut [(1144,3,3)]) .keep) (.fork (.cut [(584,3,3)]) (.cut [(780,2,3)]) (.cut [(976,4,3)]) (.cut [(192,6,2),(1172,2,3)]) (.cut [(1368,3,3)]) .keep (.cut [(388,2,3),(896,7,1)])) (.cut [(416,5,2),(896,7,1)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[(0, 0, 13, 0), (0, 0, 29, 0), (0, 0, 37, 0)]⟩
private theorem ok8_45 : checks 256 1440 1472 c8_45 := by decide +kernel
private def c8_46 : Cert := ⟨2,86,[0, 49, 245],(.fork (.fork .keep .keep (.cut [(392,3,3),(896,7,1)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) .keep (.cut [(1176,3,3)])) (.cut [(224,5,2),(640,7,1)]) (.cut [(448,6,2),(896,7,1)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.cut [(1344,6,2)])),[6, 202, 300, 258],(.fork (.fork .keep (.cut [(360,3,3),(640,7,1)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) .keep (.cut [(1144,3,3)]) .keep) (.fork (.cut [(584,3,3)]) (.cut [(780,2,3)]) (.cut [(976,4,3)]) (.cut [(192,6,2),(1172,2,3)]) (.cut [(1368,3,3)]) .keep (.cut [(388,2,3),(896,7,1)])) (.cut [(416,5,2),(896,7,1)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[]⟩
private theorem ok8_46 : checks 256 1472 1504 c8_46 := by decide +kernel
private def c8_47 : Cert := ⟨2,86,[0, 49, 245, 301],(.fork (.fork .keep .keep (.cut [(392,3,3),(896,7,1)]) (.cut [(588,2,3)]) (.cut [(784,4,3)]) .keep (.cut [(1176,3,3)])) (.fork (.cut [(420,2,3),(896,7,1)]) (.cut [(616,3,3)]) (.cut [(812,2,3)]) (.cut [(1008,4,3)]) (.cut [(224,5,2),(1204,2,3)]) (.cut [(1400,3,3)]) .keep) (.cut [(448,6,2),(896,7,1)]) (.cut [(672,5,2)]) (.cut [(896,7,2)]) (.cut [(1120,5,2)]) (.cut [(1344,6,2)])),[6, 202, 300, 258],(.fork (.fork .keep (.cut [(360,3,3),(640,7,1)]) (.cut [(556,2,3)]) (.cut [(752,4,3)]) .keep (.cut [(1144,3,3)]) .keep) (.fork (.cut [(584,3,3)]) (.cut [(780,2,3)]) (.cut [(976,4,3)]) (.cut [(192,6,2),(1172,2,3)]) (.cut [(1368,3,3)]) .keep (.cut [(388,2,3),(896,7,1)])) (.cut [(416,5,2),(896,7,1)]) (.cut [(640,7,2)]) (.cut [(864,5,2)]) (.cut [(1088,6,2)]) (.cut [(1312,5,2)])),[]⟩
private theorem ok8_47 : checks 256 1504 1536 c8_47 := by decide +kernel
private def c9_32 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(392,3,3)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) .keep) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(672,5,2)]) (.fork .keep .keep (.cut [(336,4,3)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[251, 300, 48, 342],(.fork (.fork (.cut [(328,3,3)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) .keep .keep) (.cut [(384,7,2)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(608,5,2)]) (.fork .keep (.cut [(272,4,3)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) .keep)),[(0, 0, 11, 0), (0, 0, 17, 0)]⟩
private theorem ok9_32 : checks 512 2048 2112 c9_32 := by decide +kernel
private def c9_33 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(392,3,3)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) .keep) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(672,5,2)]) (.fork .keep .keep (.cut [(336,4,3)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[251, 300, 48, 342],(.fork (.fork (.cut [(328,3,3)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) .keep .keep) (.cut [(384,7,2)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(608,5,2)]) (.fork .keep (.cut [(272,4,3)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) .keep)),[(0, 0, 13, 0)]⟩
private theorem ok9_33 : checks 512 2112 2176 c9_33 := by decide +kernel
private def c9_34 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(392,3,3)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) .keep) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(672,5,2)]) (.fork .keep .keep (.cut [(336,4,3)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[251, 300, 48, 342],(.fork (.fork (.cut [(328,3,3)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) .keep .keep) (.cut [(384,7,2)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) .keep)),[(0, 0, 37, 0), (0, 0, 29, 0), (1463, 8, 13, 1373), (0, 0, 11, 0), (0, 0, 47, 0), (0, 0, 19, 0), (0, 0, 13, 0)]⟩
private theorem ok9_34 : checks 512 2176 2240 c9_34 := by decide +kernel
private def c9_35 : Cert := ⟨2,86,[0, 294, 42, 91],(.fork (.fork .keep (.cut [(392,3,3)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) .keep) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork .keep .keep (.cut [(336,4,3)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[251, 300, 48],(.fork (.fork (.cut [(328,3,3)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) .keep .keep) (.cut [(384,7,2)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) (.cut [(2232,3,3)]))),[(0, 0, 11, 0), (0, 0, 13, 0)]⟩
private theorem ok9_35 : checks 512 2240 2304 c9_35 := by decide +kernel
private def c9_36 : Cert := ⟨2,86,[0, 294, 91],(.fork (.fork .keep (.cut [(392,3,3)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) .keep) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork (.cut [(2296,3,3)]) .keep (.cut [(336,4,3)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[300, 48],(.fork (.fork (.cut [(328,3,3)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.cut [(384,7,2)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3),(1280,8,1)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) (.cut [(2232,3,3)]))),[]⟩
private theorem ok9_36 : checks 512 2304 2368 c9_36 := by decide +kernel
private def c9_37 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(392,3,3)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork (.cut [(2296,3,3)]) .keep (.cut [(336,4,3),(1280,8,1)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[300, 48],(.fork (.fork (.cut [(328,3,3),(1280,8,1)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.cut [(384,7,2)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3),(1280,8,1)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) (.cut [(2232,3,3)]))),[(1915, 9, 11, 727), (0, 0, 19, 0), (0, 0, 29, 0), (1915, 9, 11, 601), (0, 0, 59, 0), (1887, 9, 47, 107)]⟩
private theorem ok9_37 : checks 512 2368 2432 c9_37 := by decide +kernel
private def c9_38 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork (.cut [(2296,3,3)]) .keep (.cut [(336,4,3),(1280,8,1)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[300, 48],(.fork (.fork (.cut [(328,3,3),(1280,8,1)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.cut [(384,7,2),(1280,8,1)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3),(1280,8,1)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) (.cut [(2232,3,3)]))),[(0, 0, 17, 0), (0, 0, 13, 0), (1815, 7, 143, 241), (0, 0, 11, 0), (0, 0, 19, 0)]⟩
private theorem ok9_38 : checks 512 2432 2496 c9_38 := by decide +kernel
private def c9_39 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork (.cut [(2296,3,3)]) .keep (.cut [(336,4,3),(1280,8,1)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[300, 48],(.fork (.fork (.cut [(328,3,3),(1280,8,1)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.cut [(384,7,2),(1280,8,1)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3),(1280,8,1)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) (.cut [(2232,3,3)]))),[]⟩
private theorem ok9_39 : checks 512 2496 2560 c9_39 := by decide +kernel
private def c9_40 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork (.cut [(2296,3,3)]) .keep (.cut [(336,4,3),(1280,8,1)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[300, 48],(.fork (.fork (.cut [(328,3,3),(1280,8,1)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.cut [(384,7,2),(1280,8,1)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.fork .keep (.cut [(272,4,3),(384,7,1),(1280,8,1)]) (.cut [(664,3,3)]) (.cut [(1056,5,3)]) (.cut [(1448,3,3)]) (.cut [(1840,4,3)]) (.cut [(2232,3,3)]))),[]⟩
private theorem ok9_40 : checks 512 2560 2624 c9_40 := by decide +kernel
private def c9_41 : Cert := ⟨2,86,[0, 91],(.fork (.fork .keep (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.fork (.cut [(2296,3,3)]) .keep (.cut [(336,4,3),(1280,8,1)]) (.cut [(728,3,3)]) (.cut [(1120,5,3)]) (.cut [(1512,3,3)]) (.cut [(1904,4,3)]))),[300],(.fork (.fork (.cut [(328,3,3),(1280,8,1)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.cut [(384,7,2),(1280,8,1)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[]⟩
private theorem ok9_41 : checks 512 2624 2688 c9_41 := by decide +kernel
private def c9_42 : Cert := ⟨2,86,[0],(.fork (.fork .keep (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.cut [(2688,7,2)])),[],(.fork (.fork (.cut [(328,3,3),(384,7,1),(1280,8,1)]) (.cut [(720,4,3)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) (.cut [(2680,3,3)])) (.cut [(384,7,2),(1280,8,1)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[]⟩
private theorem ok9_42 : checks 512 2688 2752 c9_42 := by decide +kernel
private def c9_43 : Cert := ⟨2,86,[],(.fork (.fork (.cut [(2744,3,3)]) (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.cut [(2688,7,2)])),[],(.fork (.fork (.cut [(328,3,3),(384,7,1),(1280,8,1)]) (.cut [(720,4,3),(1792,8,1)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) (.cut [(2680,3,3)])) (.cut [(384,7,2),(1280,8,1)]) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[]⟩
private theorem ok9_43 : checks 512 2752 2816 c9_43 := by decide +kernel
private def c9_44 : Cert := ⟨2,86,[0],(.fork (.fork .keep (.cut [(392,3,3),(1280,8,1)]) (.cut [(784,4,3),(1792,8,1)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.cut [(2688,7,2)])),[6, 300, 258],(.fork (.fork .keep (.cut [(720,4,3),(1792,8,1)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.fork (.cut [(1168,4,3)]) (.cut [(1560,3,3)]) (.cut [(1952,5,3)]) (.cut [(2344,3,3)]) (.cut [(2736,4,3)]) .keep (.cut [(776,3,3),(1792,8,1)])) (.cut [(832,6,2)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[]⟩
private theorem ok9_44 : checks 512 2816 2880 c9_44 := by decide +kernel
private def c9_45 : Cert := ⟨2,86,[0, 49],(.fork (.fork .keep .keep (.cut [(784,4,3),(1792,8,1)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.cut [(2688,7,2)])),[6, 300, 258],(.fork (.fork .keep (.cut [(720,4,3),(1792,8,1)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.fork (.cut [(1168,4,3)]) (.cut [(1560,3,3)]) (.cut [(1952,5,3)]) (.cut [(384,7,2),(2344,3,3)]) (.cut [(2736,4,3)]) .keep (.cut [(776,3,3),(1792,8,1)])) (.cut [(832,6,2),(1792,8,1)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[]⟩
private theorem ok9_45 : checks 512 2880 2944 c9_45 := by decide +kernel
private def c9_46 : Cert := ⟨2,86,[0, 49],(.fork (.fork .keep .keep (.cut [(784,4,3),(1792,8,1)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.cut [(448,6,2),(1280,8,1)]) (.cut [(896,7,2),(1792,8,1)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.cut [(2688,7,2)])),[6, 300, 258],(.fork (.fork .keep (.cut [(720,4,3),(1280,8,1)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.fork (.cut [(1168,4,3)]) (.cut [(1560,3,3)]) (.cut [(1952,5,3)]) (.cut [(384,7,2),(2344,3,3)]) (.cut [(2736,4,3)]) .keep (.cut [(776,3,3),(1792,8,1)])) (.cut [(832,6,2),(1792,8,1)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[(0, 0, 71, 0), (0, 0, 53, 0), (2482, 9, 19, 107), (0, 0, 11, 0), (0, 0, 23, 0), (2482, 9, 31, 113), (0, 0, 13, 0)]⟩
private theorem ok9_46 : checks 512 2944 3008 c9_46 := by decide +kernel
private def c9_47 : Cert := ⟨2,86,[0, 49, 301],(.fork (.fork .keep .keep (.cut [(784,4,3),(1792,8,1)]) (.cut [(1176,3,3)]) (.cut [(1568,5,3)]) (.cut [(1960,3,3)]) (.cut [(2352,4,3)])) (.fork (.cut [(840,3,3),(1792,8,1)]) (.cut [(1232,4,3)]) (.cut [(1624,3,3)]) (.cut [(2016,5,3)]) (.cut [(448,6,2),(2408,3,3)]) (.cut [(2800,4,3)]) .keep) (.cut [(896,7,2),(1792,8,1)]) (.cut [(1344,6,2)]) (.cut [(1792,8,2)]) (.cut [(2240,6,2)]) (.cut [(2688,7,2)])),[6, 300, 258],(.fork (.fork .keep (.cut [(720,4,3),(1280,8,1)]) (.cut [(1112,3,3)]) (.cut [(1504,5,3)]) (.cut [(1896,3,3)]) (.cut [(2288,4,3)]) .keep) (.fork (.cut [(1168,4,3)]) (.cut [(1560,3,3)]) (.cut [(1952,5,3)]) (.cut [(384,7,2),(2344,3,3)]) (.cut [(2736,4,3)]) .keep (.cut [(776,3,3),(1792,8,1)])) (.cut [(832,6,2),(1792,8,1)]) (.cut [(1280,8,2)]) (.cut [(1728,6,2)]) (.cut [(2176,7,2)]) (.cut [(2624,6,2)])),[(0, 0, 17, 0), (0, 0, 11, 0), (0, 0, 29, 0), (0, 0, 13, 0), (2510, 9, 4, 1651), (0, 0, 61, 0), (0, 0, 47, 0), (0, 0, 23, 0), (2510, 9, 4, 1336), (2510, 9, 37, 61), (2254, 8, 41, 309)]⟩
private theorem ok9_47 : checks 512 3008 3072 c9_47 := by decide +kernel
private def c10_32 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 2058, 637, 980, 1666, 2352, 42, 728, 1414, 2100, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep .keep) (.cut [(784,4,3)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.fork (.cut [(3332,2,4)]) .keep .keep (.cut [(588,2,4)]) .keep (.cut [(1960,3,4)]) .keep)) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(1344,6,2)]) (.fork (.fork .keep (.cut [(476,2,4)]) .keep (.cut [(1848,3,4)]) .keep (.cut [(3220,2,4)]) .keep) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[251, 937, 1280, 1966, 300, 643, 1329, 2015, 391, 1077, 1763, 2106, 342, 1028, 1714, 2400],(.fork (.fork (.cut [(656,4,3)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.fork .keep (.cut [(3204,2,4)]) .keep .keep (.cut [(460,2,4)]) .keep (.cut [(1832,3,4)])) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(1216,6,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.fork .keep (.cut [(348,2,4)]) .keep (.cut [(1720,3,4)]) .keep (.cut [(3092,2,4)]) .keep))),[]⟩
private theorem ok10_32 : checks 1024 4096 4224 c10_32 := by decide +kernel
private def c10_33 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 637, 980, 1666, 2352, 42, 728, 1414, 2100, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.fork (.cut [(3332,2,4)]) .keep .keep (.cut [(588,2,4)]) .keep (.cut [(1960,3,4)]) .keep)) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(1344,6,2)]) (.fork (.fork .keep (.cut [(476,2,4)]) .keep (.cut [(1848,3,4)]) .keep (.cut [(3220,2,4)]) .keep) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[251, 937, 1280, 1966, 300, 643, 1329, 2015, 391, 1077, 1763, 2106, 342, 1028, 1714, 2400],(.fork (.fork (.cut [(656,4,3)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.fork .keep (.cut [(3204,2,4)]) .keep .keep (.cut [(460,2,4)]) .keep (.cut [(1832,3,4)])) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(1216,6,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.fork .keep (.cut [(348,2,4)]) .keep (.cut [(1720,3,4)]) .keep (.cut [(3092,2,4)]) .keep))),[(0, 0, 11, 0), (0, 0, 41, 0), (0, 0, 53, 0), (0, 0, 23, 0), (0, 0, 29, 0)]⟩
private theorem ok10_33 : checks 1024 4224 4352 c10_33 := by decide +kernel
private def c10_34 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 637, 980, 1666, 2352, 42, 728, 1414, 2100, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.fork (.cut [(3332,2,4)]) .keep .keep (.cut [(588,2,4)]) .keep (.cut [(1960,3,4)]) .keep)) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(1344,6,2)]) (.fork (.fork .keep (.cut [(476,2,4)]) .keep (.cut [(1848,3,4)]) .keep (.cut [(3220,2,4)]) .keep) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[251, 937, 1280, 1966, 300, 643, 1329, 2015, 391, 1077, 1763, 2106, 342, 1028, 1714, 2400],(.fork (.fork (.cut [(656,4,3)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.fork .keep (.cut [(3204,2,4)]) .keep .keep (.cut [(460,2,4)]) .keep (.cut [(1832,3,4)])) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.fork .keep (.cut [(348,2,4),(2560,9,1)]) .keep (.cut [(1720,3,4)]) .keep (.cut [(3092,2,4)]) .keep))),[(3401, 10, 4, 3827), (0, 0, 13, 0), (0, 0, 11, 0), (3089, 8, 19, 3589), (0, 0, 17, 0), (0, 0, 23, 0), (0, 0, 19, 0)]⟩
private theorem ok10_34 : checks 1024 4352 4480 c10_34 := by decide +kernel
private def c10_35 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 637, 980, 1666, 2352, 42, 728, 1414, 2100, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.fork (.cut [(3332,2,4)]) .keep .keep (.cut [(588,2,4)]) .keep (.cut [(1960,3,4)]) .keep)) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.fork .keep (.cut [(476,2,4),(2560,9,1)]) .keep (.cut [(1848,3,4)]) .keep (.cut [(3220,2,4)]) .keep) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[251, 937, 1280, 1966, 300, 643, 1329, 2015, 391, 1077, 1763, 2106],(.fork (.fork (.cut [(656,4,3)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.fork .keep (.cut [(3204,2,4)]) .keep .keep (.cut [(460,2,4),(2560,9,1)]) .keep (.cut [(1832,3,4)])) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.cut [(4464,4,3)]))),[(0, 0, 11, 0), (0, 0, 83, 0)]⟩
private theorem ok10_35 : checks 1024 4480 4608 c10_35 := by decide +kernel
private def c10_36 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 637, 980, 1666, 2352, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.fork (.cut [(3332,2,4)]) .keep .keep (.cut [(588,2,4),(2560,9,1)]) .keep (.cut [(1960,3,4)]) .keep)) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.cut [(4592,4,3)]) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[300, 643, 1329, 2015, 391, 1077, 1763, 2106],(.fork (.fork (.cut [(656,4,3)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3),(2560,9,1)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.cut [(4464,4,3)]))),[(0, 0, 13, 0)]⟩
private theorem ok10_36 : checks 1024 4608 4736 c10_36 := by decide +kernel
private def c10_37 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.cut [(4592,4,3)]) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3),(2560,9,1)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[300, 643, 1329, 2015, 391, 1077, 1763, 2106],(.fork (.fork (.cut [(656,4,3),(2560,9,1)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3),(2560,9,1)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.cut [(4464,4,3)]))),[(0, 0, 13, 0)]⟩
private theorem ok10_37 : checks 1024 4736 4864 c10_37 := by decide +kernel
private def c10_38 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.cut [(4592,4,3)]) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3),(2560,9,1)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[300, 643, 1329, 2015, 391, 1077, 1763, 2106],(.fork (.fork (.cut [(656,4,3),(2560,9,1)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2),(2560,9,1)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3),(2560,9,1)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.cut [(4464,4,3)]))),[]⟩
private theorem ok10_38 : checks 1024 4864 4992 c10_38 := by decide +kernel
private def c10_39 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.cut [(4592,4,3)]) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3),(2560,9,1)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[300, 643, 1329, 2015, 391, 1077, 1763, 2106],(.fork (.fork (.cut [(656,4,3),(2560,9,1)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2),(2560,9,1)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3),(2560,9,1)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.cut [(4464,4,3)]))),[(4087, 10, 11, 1454), (0, 0, 23, 0), (3319, 8, 133, 877), (0, 0, 11, 0), (0, 0, 13, 0), (0, 0, 47, 0), (4031, 10, 19, 746), (3447, 7, 113, 1967)]⟩
private theorem ok10_39 : checks 1024 4992 5120 c10_39 := by decide +kernel
private def c10_40 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.cut [(4592,4,3)]) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4)])) (.cut [(672,5,3),(2560,9,1)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[300, 643, 1329, 2015, 391, 1077, 1763, 2106],(.fork (.fork (.cut [(656,4,3),(2560,9,1)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep .keep (.cut [(1244,2,4)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2),(2560,9,1)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.fork (.fork (.cut [(1132,2,4),(3584,9,1)]) .keep (.cut [(2504,3,4)]) .keep (.cut [(3876,2,4)]) .keep .keep) (.cut [(544,5,3),(768,8,1),(2560,9,1)]) (.cut [(1328,4,3)]) (.cut [(2112,6,3)]) (.cut [(2896,4,3)]) (.cut [(3680,5,3)]) (.cut [(4464,4,3)]))),[(0, 0, 67, 0), (0, 0, 17, 0), (0, 0, 53, 0), (4143, 10, 4, 2168)]⟩
private theorem ok10_40 : checks 1024 5120 5248 c10_40 := by decide +kernel
private def c10_41 : Cert := ⟨3,1801,[0, 343, 1029, 1715, 91, 777, 1463, 1806],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.fork (.cut [(4592,4,3)]) (.fork .keep (.cut [(2632,3,4)]) .keep (.cut [(4004,2,4)]) .keep .keep (.cut [(1260,2,4),(3584,9,1)])) (.cut [(672,5,3),(2560,9,1)]) (.cut [(1456,4,3)]) (.cut [(2240,6,3)]) (.cut [(3024,4,3)]) (.cut [(3808,5,3)]))),[300, 643, 1329, 2015],(.fork (.fork (.cut [(656,4,3),(2560,9,1)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep .keep (.cut [(1244,2,4),(3584,9,1)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.cut [(768,8,2),(2560,9,1)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[]⟩
private theorem ok10_41 : checks 1024 5248 5376 c10_41 := by decide +kernel
private def c10_42 : Cert := ⟨3,1801,[0, 343, 1029, 1715],(.fork (.fork (.fork .keep .keep (.cut [(1372,2,4),(3584,9,1)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.cut [(5376,8,2)])),[],(.fork (.fork (.cut [(656,4,3),(768,8,1),(2560,9,1)]) (.cut [(1440,5,3)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.cut [(5360,4,3)])) (.cut [(768,8,2),(2560,9,1)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[]⟩
private theorem ok10_42 : checks 1024 5376 5504 c10_42 := by decide +kernel
private def c10_43 : Cert := ⟨3,1801,[],(.fork (.fork (.cut [(5488,4,3)]) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.cut [(5376,8,2)])),[],(.fork (.fork (.cut [(656,4,3),(768,8,1),(2560,9,1)]) (.cut [(1440,5,3),(3584,9,1)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.cut [(5360,4,3)])) (.cut [(768,8,2),(2560,9,1)]) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[]⟩
private theorem ok10_43 : checks 1024 5504 5632 c10_43 := by decide +kernel
private def c10_44 : Cert := ⟨3,1801,[],(.fork (.fork (.cut [(5488,4,3)]) (.cut [(784,4,3),(2560,9,1)]) (.cut [(1568,5,3),(3584,9,1)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.cut [(5376,8,2)])),[6, 692, 1378, 2064, 601, 944, 1630, 2316],(.fork (.fork (.fork .keep (.cut [(2028,2,4)]) .keep (.cut [(3400,3,4)]) .keep (.cut [(4772,2,4)]) .keep) (.cut [(1440,5,3),(3584,9,1)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.cut [(5360,4,3)])) (.fork (.cut [(2336,5,3)]) (.cut [(3120,4,3)]) (.cut [(3904,6,3)]) (.cut [(4688,4,3)]) (.cut [(5472,5,3)]) (.fork (.cut [(4884,2,4)]) .keep .keep (.cut [(2140,2,4)]) .keep (.cut [(3512,3,4)]) .keep) (.cut [(1552,4,3),(3584,9,1)])) (.cut [(1664,7,2)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[]⟩
private theorem ok10_44 : checks 1024 5632 5760 c10_44 := by decide +kernel
private def c10_45 : Cert := ⟨3,1801,[0, 1029, 1715, 392, 1078, 1764, 2107],(.fork (.fork (.fork .keep (.cut [(5488,4,4)]) (.cut [(1372,2,4),(5488,4,3)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.fork (.cut [(2156,2,4)]) .keep (.cut [(3528,3,4)]) .keep (.cut [(4900,2,4)]) .keep .keep) (.cut [(1568,5,3),(3584,9,1)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.cut [(5376,8,2)])),[6, 692, 1378, 2064, 300, 1329, 2015, 601, 944, 1630, 2316],(.fork (.fork (.fork .keep (.cut [(2028,2,4)]) .keep (.cut [(3400,3,4)]) .keep (.cut [(4772,2,4)]) .keep) (.cut [(1440,5,3),(3584,9,1)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep (.cut [(5360,4,4)]) (.cut [(1244,2,4),(5360,4,3)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.fork (.cut [(2336,5,3)]) (.cut [(3120,4,3)]) (.cut [(3904,6,3)]) (.cut [(4688,4,3)]) (.cut [(5472,5,3)]) (.fork (.cut [(4884,2,4)]) .keep .keep (.cut [(2140,2,4)]) .keep (.cut [(3512,3,4)]) .keep) (.cut [(1552,4,3),(3584,9,1)])) (.cut [(1664,7,2),(3584,9,1)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[(4829, 10, 11, 1069), (0, 0, 17, 0), (0, 0, 23, 0)]⟩
private theorem ok10_45 : checks 1024 5760 5888 c10_45 := by decide +kernel
private def c10_46 : Cert := ⟨3,1801,[0, 1029, 1715, 392, 1078, 1764, 2107],(.fork (.fork (.fork .keep (.cut [(5488,4,4)]) (.cut [(1372,2,4),(5488,4,3)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.fork (.cut [(2156,2,4)]) .keep (.cut [(3528,3,4)]) .keep (.cut [(4900,2,4)]) .keep .keep) (.cut [(1568,5,3),(3584,9,1)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.cut [(896,7,2),(2560,9,1)]) (.cut [(1792,8,2),(3584,9,1)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.cut [(5376,8,2)])),[6, 692, 1378, 2064, 300, 1329, 2015, 601, 944, 1630, 2316],(.fork (.fork (.fork .keep (.cut [(2028,2,4)]) .keep (.cut [(3400,3,4)]) .keep (.cut [(4772,2,4)]) .keep) (.cut [(1440,5,3),(2560,9,1)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep (.cut [(5360,4,4)]) (.cut [(1244,2,4),(5360,4,3)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.fork (.cut [(2336,5,3)]) (.cut [(3120,4,3)]) (.cut [(3904,6,3)]) (.cut [(768,8,2),(4688,4,3)]) (.cut [(5472,5,3)]) (.fork (.cut [(4884,2,4)]) .keep .keep (.cut [(2140,2,4)]) .keep (.cut [(3512,3,4)]) .keep) (.cut [(1552,4,3),(3584,9,1)])) (.cut [(1664,7,2),(3584,9,1)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[(0, 0, 37, 0), (0, 0, 67, 0), (0, 0, 17, 0), (4422, 9, 43, 523), (0, 0, 71, 0), (0, 0, 61, 0), (0, 0, 29, 0), (0, 0, 11, 0), (4599, 7, 127, 1439), (0, 0, 23, 0), (0, 0, 59, 0), (0, 0, 13, 0), (0, 0, 47, 0), (4983, 10, 53, 166), (4110, 8, 91, 1187), (4878, 10, 67, 166)]⟩
private theorem ok10_46 : checks 1024 5888 6016 c10_46 := by decide +kernel
private def c10_47 : Cert := ⟨3,1801,[0, 1029, 1715, 392, 1078, 1764, 2107, 301, 644, 1330, 2016],(.fork (.fork (.fork .keep (.cut [(5488,4,4)]) (.cut [(1372,2,4),(5488,4,3)]) .keep (.cut [(2744,3,4)]) .keep (.cut [(4116,2,4)])) (.fork (.cut [(2156,2,4)]) .keep (.cut [(3528,3,4)]) .keep (.cut [(4900,2,4)]) .keep .keep) (.cut [(1568,5,3),(3584,9,1)]) (.cut [(2352,4,3)]) (.cut [(3136,6,3)]) (.cut [(3920,4,3)]) (.cut [(4704,5,3)])) (.fork (.cut [(1680,4,3),(3584,9,1)]) (.cut [(2464,5,3)]) (.cut [(3248,4,3)]) (.cut [(4032,6,3)]) (.cut [(896,7,2),(4816,4,3)]) (.cut [(5600,5,3)]) (.fork .keep .keep (.cut [(2268,2,4)]) .keep (.cut [(3640,3,4)]) .keep (.cut [(5012,2,4)]))) (.cut [(1792,8,2),(3584,9,1)]) (.cut [(2688,7,2)]) (.cut [(3584,9,2)]) (.cut [(4480,7,2)]) (.cut [(5376,8,2)])),[6, 692, 1378, 2064, 300, 1329, 2015, 601, 944, 1630, 2316],(.fork (.fork (.fork .keep (.cut [(2028,2,4),(3584,9,1)]) .keep (.cut [(3400,3,4)]) .keep (.cut [(4772,2,4)]) .keep) (.cut [(1440,5,3),(2560,9,1)]) (.cut [(2224,4,3)]) (.cut [(3008,6,3)]) (.cut [(3792,4,3)]) (.cut [(4576,5,3)]) (.fork .keep (.cut [(5360,4,4)]) (.cut [(1244,2,4),(5360,4,3)]) .keep (.cut [(2616,3,4)]) .keep (.cut [(3988,2,4)]))) (.fork (.cut [(2336,5,3)]) (.cut [(3120,4,3)]) (.cut [(3904,6,3)]) (.cut [(768,8,2),(4688,4,3)]) (.cut [(5472,5,3)]) (.fork (.cut [(4884,2,4)]) .keep .keep (.cut [(2140,2,4)]) .keep (.cut [(3512,3,4)]) .keep) (.cut [(1552,4,3),(3584,9,1)])) (.cut [(1664,7,2),(3584,9,1)]) (.cut [(2560,9,2)]) (.cut [(3456,7,2)]) (.cut [(4352,8,2)]) (.cut [(5248,7,2)])),[(0, 0, 13, 0)]⟩
private theorem ok10_47 : checks 1024 6016 6144 c10_47 := by decide +kernel
private def c11_32 : Cert := ⟨3,1801,[0, 2058, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) .keep) (.cut [(1568,5,3)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.fork (.cut [(6664,3,4)]) (.cut [(8036,2,4)]) .keep (.cut [(1176,3,4)]) (.cut [(2548,2,4)]) (.cut [(3920,4,4)]) (.cut [(5292,2,4)]))) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(2688,7,2)]) (.fork (.fork .keep (.cut [(952,3,4)]) (.cut [(2324,2,4)]) (.cut [(3696,4,4)]) (.cut [(5068,2,4)]) (.cut [(6440,3,4)]) (.cut [(7812,2,4)])) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[1280, 300, 1763, 342],(.fork (.fork (.cut [(1312,5,3)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.fork (.cut [(5036,2,4)]) (.cut [(6408,3,4)]) (.cut [(7780,2,4)]) .keep (.cut [(920,3,4)]) (.cut [(2292,2,4)]) (.cut [(3664,4,4)])) (.fork .keep (.cut [(1116,2,4)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(2432,7,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4)])) (.cut [(1088,6,3)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.fork .keep (.cut [(696,3,4)]) (.cut [(2068,2,4)]) (.cut [(3440,4,4)]) (.cut [(4812,2,4)]) (.cut [(6184,3,4)]) (.cut [(7556,2,4)])))),[]⟩
private theorem ok11_32 : checks 2048 8192 8448 c11_32 := by decide +kernel
private def c11_33 : Cert := ⟨3,1801,[0, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.fork (.cut [(6664,3,4)]) (.cut [(8036,2,4)]) .keep (.cut [(1176,3,4)]) (.cut [(2548,2,4)]) (.cut [(3920,4,4)]) (.cut [(5292,2,4)]))) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(2688,7,2)]) (.fork (.fork .keep (.cut [(952,3,4)]) (.cut [(2324,2,4)]) (.cut [(3696,4,4)]) (.cut [(5068,2,4)]) (.cut [(6440,3,4)]) (.cut [(7812,2,4)])) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[1280, 300, 1763, 342],(.fork (.fork (.cut [(1312,5,3)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.fork (.cut [(5036,2,4)]) (.cut [(6408,3,4)]) (.cut [(7780,2,4)]) .keep (.cut [(920,3,4)]) (.cut [(2292,2,4)]) (.cut [(3664,4,4)])) (.fork .keep (.cut [(1116,2,4)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(2432,7,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4)])) (.cut [(1088,6,3)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.fork .keep (.cut [(696,3,4)]) (.cut [(2068,2,4)]) (.cut [(3440,4,4)]) (.cut [(4812,2,4)]) (.cut [(6184,3,4)]) (.cut [(7556,2,4)])))),[(5096, 9, 119, 1619), (5608, 10, 67, 1063), (0, 0, 43, 0), (0, 0, 83, 0), (0, 0, 23, 0)]⟩
private theorem ok11_33 : checks 2048 8448 8704 c11_33 := by decide +kernel
private def c11_34 : Cert := ⟨3,1801,[0, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.fork (.cut [(6664,3,4)]) (.cut [(8036,2,4)]) .keep (.cut [(1176,3,4)]) (.cut [(2548,2,4)]) (.cut [(3920,4,4)]) (.cut [(5292,2,4)]))) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(2688,7,2)]) (.fork (.fork .keep (.cut [(952,3,4)]) (.cut [(2324,2,4)]) (.cut [(3696,4,4)]) (.cut [(5068,2,4)]) (.cut [(6440,3,4)]) (.cut [(7812,2,4)])) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[1280, 300, 1763, 342],(.fork (.fork (.cut [(1312,5,3)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.fork (.cut [(5036,2,4)]) (.cut [(6408,3,4)]) (.cut [(7780,2,4)]) .keep (.cut [(920,3,4)]) (.cut [(2292,2,4)]) (.cut [(3664,4,4)])) (.fork .keep (.cut [(1116,2,4)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4)])) (.cut [(1088,6,3)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.fork .keep (.cut [(696,3,4),(5120,10,1)]) (.cut [(2068,2,4)]) (.cut [(3440,4,4)]) (.cut [(4812,2,4)]) (.cut [(6184,3,4)]) (.cut [(7556,2,4)])))),[(0, 0, 13, 0), (6716, 11, 4, 5939)]⟩
private theorem ok11_34 : checks 2048 8704 8960 c11_34 := by decide +kernel
private def c11_35 : Cert := ⟨3,1801,[0, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.fork (.cut [(6664,3,4)]) (.cut [(8036,2,4)]) .keep (.cut [(1176,3,4)]) (.cut [(2548,2,4)]) (.cut [(3920,4,4)]) (.cut [(5292,2,4)]))) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.fork .keep (.cut [(952,3,4),(5120,10,1)]) (.cut [(2324,2,4)]) (.cut [(3696,4,4)]) (.cut [(5068,2,4)]) (.cut [(6440,3,4)]) (.cut [(7812,2,4)])) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[1280, 300, 1763],(.fork (.fork (.cut [(1312,5,3)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.fork (.cut [(5036,2,4)]) (.cut [(6408,3,4)]) (.cut [(7780,2,4)]) .keep (.cut [(920,3,4),(5120,10,1)]) (.cut [(2292,2,4)]) (.cut [(3664,4,4)])) (.fork .keep (.cut [(1116,2,4)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4),(5120,10,1)])) (.cut [(1088,6,3)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.cut [(8928,5,3)]))),[]⟩
private theorem ok11_35 : checks 2048 8960 9216 c11_35 := by decide +kernel
private def c11_36 : Cert := ⟨3,1801,[0, 980, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.fork (.cut [(6664,3,4)]) (.cut [(8036,2,4)]) .keep (.cut [(1176,3,4),(5120,10,1)]) (.cut [(2548,2,4)]) (.cut [(3920,4,4)]) (.cut [(5292,2,4)]))) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.cut [(9184,5,3)]) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4),(5120,10,1)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[300],(.fork (.fork (.cut [(1312,5,3)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(1116,2,4),(5120,10,1)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) (.cut [(9124,2,4)]) (.cut [(892,2,4),(5120,10,1)])) (.cut [(1088,6,3),(5120,10,1)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.cut [(8928,5,3)]))),[]⟩
private theorem ok11_36 : checks 2048 9216 9472 c11_36 := by decide +kernel
private def c11_37 : Cert := ⟨3,1801,[0, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4),(5120,10,1)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.cut [(9184,5,3)]) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4),(5120,10,1)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3),(5120,10,1)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[300, 1763],(.fork (.fork (.cut [(1312,5,3),(5120,10,1)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(1116,2,4),(5120,10,1)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4),(5120,10,1)])) (.cut [(1088,6,3),(5120,10,1)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.cut [(8928,5,3)]))),[]⟩
private theorem ok11_37 : checks 2048 9472 9728 c11_37 := by decide +kernel
private def c11_38 : Cert := ⟨3,1801,[0, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4),(5120,10,1)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.cut [(9184,5,3)]) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4),(5120,10,1)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3),(5120,10,1)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[300, 1763],(.fork (.fork (.cut [(1312,5,3),(5120,10,1)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(1116,2,4),(5120,10,1)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2),(5120,10,1)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4),(1536,9,1),(5120,10,1)])) (.cut [(1088,6,3),(5120,10,1)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.cut [(8928,5,3)]))),[]⟩
private theorem ok11_38 : checks 2048 9728 9984 c11_38 := by decide +kernel
private def c11_39 : Cert := ⟨3,1801,[0, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4),(5120,10,1)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) (.cut [(6860,2,4)]) (.cut [(8232,3,4)])) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.cut [(9184,5,3)]) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) (.cut [(6636,2,4)]) (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4),(5120,10,1)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3),(5120,10,1)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[300, 1763],(.fork (.fork (.cut [(1312,5,3),(5120,10,1)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(1116,2,4),(5120,10,1)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) (.cut [(6604,2,4)]) (.cut [(7976,3,4)]))) (.cut [(1536,9,2),(5120,10,1)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4),(1536,9,1),(5120,10,1)])) (.cut [(1088,6,3),(5120,10,1)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.cut [(8928,5,3)]))),[]⟩
private theorem ok11_39 : checks 2048 9984 10240 c11_39 := by decide +kernel
private def c11_40 : Cert := ⟨3,1801,[0, 1715, 777, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4),(5120,10,1)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) .keep (.cut [(8232,3,4)])) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.cut [(9184,5,3)]) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) .keep (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4),(5120,10,1)]) (.cut [(2520,3,4)])) (.cut [(1344,6,3),(5120,10,1)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[300, 2015, 1763],(.fork (.fork (.cut [(1312,5,3),(5120,10,1)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(1116,2,4),(1536,9,1),(5120,10,1)]) (.cut [(2488,3,4)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) .keep (.cut [(7976,3,4)]))) (.cut [(1536,9,2),(5120,10,1)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.fork (.fork (.cut [(2264,3,4),(7168,10,1)]) (.cut [(3636,2,4)]) (.cut [(5008,4,4)]) (.cut [(6380,2,4)]) (.cut [(7752,3,4)]) .keep (.cut [(892,2,4),(1536,9,1),(5120,10,1)])) (.cut [(1088,6,3),(1536,9,1),(5120,10,1)]) (.cut [(2656,5,3)]) (.cut [(4224,7,3)]) (.cut [(5792,5,3)]) (.cut [(7360,6,3)]) (.cut [(8928,5,3)]))),[]⟩
private theorem ok11_40 : checks 2048 10240 10496 c11_40 := by decide +kernel
private def c11_41 : Cert := ⟨3,1801,[0, 1715, 777, 1463],(.fork (.fork (.fork .keep (.cut [(1372,2,4),(5120,10,1)]) (.cut [(2744,3,4)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) .keep (.cut [(8232,3,4)])) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.fork (.cut [(9184,5,3)]) (.fork (.cut [(3892,2,4)]) (.cut [(5264,4,4)]) .keep (.cut [(8008,3,4)]) .keep (.cut [(1148,2,4),(1536,9,1),(5120,10,1)]) (.cut [(2520,3,4),(7168,10,1)])) (.cut [(1344,6,3),(5120,10,1)]) (.cut [(2912,5,3)]) (.cut [(4480,7,3)]) (.cut [(6048,5,3)]) (.cut [(7616,6,3)]))),[300, 2015],(.fork (.fork (.cut [(1312,5,3),(5120,10,1)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(1116,2,4),(1536,9,1),(5120,10,1)]) (.cut [(2488,3,4),(7168,10,1)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) .keep (.cut [(7976,3,4)]))) (.cut [(1536,9,2),(5120,10,1)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[]⟩
private theorem ok11_41 : checks 2048 10496 10752 c11_41 := by decide +kernel
private def c11_42 : Cert := ⟨3,1801,[0, 1715],(.fork (.fork (.fork .keep (.cut [(1372,2,4),(5120,10,1)]) (.cut [(2744,3,4),(7168,10,1)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) .keep (.cut [(8232,3,4)])) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.cut [(10752,9,2)])),[],(.fork (.fork (.cut [(1312,5,3),(1536,9,1),(5120,10,1)]) (.cut [(2880,6,3)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.cut [(10720,5,3)])) (.cut [(1536,9,2),(5120,10,1)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[]⟩
private theorem ok11_42 : checks 2048 10752 11008 c11_42 := by decide +kernel
private def c11_43 : Cert := ⟨3,1801,[],(.fork (.fork (.cut [(10976,5,3)]) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.cut [(10752,9,2)])),[],(.fork (.fork (.cut [(1312,5,3),(1536,9,1),(5120,10,1)]) (.cut [(2880,6,3),(7168,10,1)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.cut [(10720,5,3)])) (.cut [(1536,9,2),(5120,10,1)]) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[]⟩
private theorem ok11_43 : checks 2048 11008 11264 c11_43 := by decide +kernel
private def c11_44 : Cert := ⟨3,1801,[],(.fork (.fork (.cut [(10976,5,3)]) (.cut [(1568,5,3),(5120,10,1)]) (.cut [(3136,6,3),(7168,10,1)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.cut [(10752,9,2)])),[2064, 601],(.fork (.fork (.fork (.cut [(2684,2,4),(5120,10,1)]) (.cut [(4056,3,4)]) (.cut [(1312,5,3),(5428,2,4)]) (.cut [(6800,4,4)]) (.cut [(1312,5,3),(8172,2,4)]) (.cut [(9544,3,4)]) .keep) (.cut [(2880,6,3),(7168,10,1)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.cut [(10720,5,3)])) (.fork (.cut [(4672,6,3)]) (.cut [(6240,5,3)]) (.cut [(7808,7,3)]) (.cut [(9376,5,3)]) (.cut [(10944,6,3)]) (.fork (.cut [(9768,3,4)]) .keep (.cut [(2908,2,4),(7168,10,1)]) (.cut [(4280,3,4)]) (.cut [(1536,9,3),(5652,2,4)]) (.cut [(7024,4,4)]) (.cut [(1536,9,3),(8396,2,4)])) (.cut [(3104,5,3),(7168,10,1)])) (.cut [(3328,8,2)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[]⟩
private theorem ok11_44 : checks 2048 11264 11520 c11_44 := by decide +kernel
private def c11_45 : Cert := ⟨3,1801,[1764],(.fork (.fork (.cut [(10976,5,3)]) (.fork (.cut [(4312,3,4)]) (.cut [(1568,5,3),(5684,2,4)]) (.cut [(7056,4,4)]) (.cut [(1568,5,3),(8428,2,4)]) (.cut [(9800,3,4)]) .keep (.cut [(2940,2,4),(7168,10,1)])) (.cut [(3136,6,3),(7168,10,1)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.cut [(10752,9,2)])),[2064, 601],(.fork (.fork (.fork (.cut [(2684,2,4),(5120,10,1)]) (.cut [(4056,3,4)]) (.cut [(1312,5,3),(5428,2,4)]) (.cut [(6800,4,4)]) (.cut [(1312,5,3),(1536,9,1),(8172,2,4)]) (.cut [(9544,3,4)]) .keep) (.cut [(2880,6,3),(7168,10,1)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.cut [(10720,5,3)])) (.fork (.cut [(4672,6,3)]) (.cut [(6240,5,3)]) (.cut [(7808,7,3)]) (.cut [(9376,5,3)]) (.cut [(10944,6,3)]) (.fork (.cut [(9768,3,4)]) .keep (.cut [(2908,2,4),(7168,10,1)]) (.cut [(4280,3,4)]) (.cut [(1536,9,3),(5652,2,4)]) (.cut [(7024,4,4)]) (.cut [(1536,9,3),(8396,2,4)])) (.cut [(3104,5,3),(7168,10,1)])) (.cut [(3328,8,2),(7168,10,1)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[]⟩
private theorem ok11_45 : checks 2048 11520 11776 c11_45 := by decide +kernel
private def c11_46 : Cert := ⟨3,1801,[0, 1715, 1078, 1764],(.fork (.fork (.fork .keep (.cut [(10976,5,4)]) (.cut [(2744,3,4),(10976,5,3)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) .keep (.cut [(8232,3,4)])) (.fork (.cut [(4312,3,4)]) (.cut [(1568,5,3),(5684,2,4)]) (.cut [(7056,4,4)]) .keep (.cut [(9800,3,4)]) .keep (.cut [(2940,2,4),(5120,10,1)])) (.cut [(3136,6,3),(7168,10,1)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.cut [(1792,8,2),(5120,10,1)]) (.cut [(3584,9,2),(7168,10,1)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.cut [(10752,9,2)])),[1378, 2064, 300, 2015, 601, 2316],(.fork (.fork (.fork (.cut [(2684,2,4),(5120,10,1)]) (.cut [(4056,3,4)]) (.cut [(1312,5,3),(5428,2,4)]) (.cut [(6800,4,4)]) .keep (.cut [(9544,3,4)]) .keep) (.cut [(2880,6,3),(5120,10,1)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(10720,5,4)]) (.cut [(2488,3,4),(10720,5,3)]) (.cut [(3860,2,4)]) (.cut [(5232,4,4)]) .keep (.cut [(7976,3,4)]))) (.fork (.cut [(4672,6,3)]) (.cut [(6240,5,3)]) (.cut [(7808,7,3)]) (.cut [(9376,5,3)]) (.cut [(10944,6,3)]) (.fork (.cut [(9768,3,4)]) .keep (.cut [(2908,2,4),(5120,10,1)]) (.cut [(4280,3,4)]) (.cut [(1536,9,3),(5652,2,4)]) (.cut [(7024,4,4)]) .keep) (.cut [(3104,5,3),(7168,10,1)])) (.cut [(3328,8,2),(7168,10,1)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[(0, 0, 31, 0), (0, 0, 11, 0), (0, 0, 43, 0), (0, 0, 29, 0)]⟩
private theorem ok11_46 : checks 2048 11776 12032 c11_46 := by decide +kernel
private def c11_47 : Cert := ⟨3,1801,[0, 1715, 1078, 1764, 301, 2016],(.fork (.fork (.fork .keep (.cut [(10976,5,4)]) (.cut [(2744,3,4),(10976,5,3)]) (.cut [(4116,2,4)]) (.cut [(5488,4,4)]) .keep (.cut [(8232,3,4)])) (.fork (.cut [(4312,3,4)]) (.cut [(1568,5,3),(5684,2,4)]) (.cut [(7056,4,4)]) .keep (.cut [(9800,3,4)]) .keep (.cut [(2940,2,4),(5120,10,1)])) (.cut [(3136,6,3),(7168,10,1)]) (.cut [(4704,5,3)]) (.cut [(6272,7,3)]) (.cut [(7840,5,3)]) (.cut [(9408,6,3)])) (.fork (.cut [(3360,5,3),(7168,10,1)]) (.cut [(4928,6,3)]) (.cut [(6496,5,3)]) (.cut [(8064,7,3)]) (.cut [(1792,8,2),(9632,5,3)]) (.cut [(11200,6,3)]) (.fork .keep (.cut [(3164,2,4),(7168,10,1)]) (.cut [(4536,3,4)]) (.cut [(1792,8,3),(5908,2,4)]) (.cut [(7280,4,4)]) .keep (.cut [(10024,3,4)]))) (.cut [(3584,9,2),(7168,10,1)]) (.cut [(5376,8,2)]) (.cut [(7168,10,2)]) (.cut [(8960,8,2)]) (.cut [(10752,9,2)])),[1378, 2064, 300, 2015, 601, 2316],(.fork (.fork (.fork (.cut [(2684,2,4),(5120,10,1)]) (.cut [(4056,3,4),(7168,10,1)]) (.cut [(1312,5,3),(5428,2,4)]) (.cut [(6800,4,4)]) .keep (.cut [(9544,3,4)]) .keep) (.cut [(2880,6,3),(5120,10,1)]) (.cut [(4448,5,3)]) (.cut [(6016,7,3)]) (.cut [(7584,5,3)]) (.cut [(9152,6,3)]) (.fork .keep (.cut [(10720,5,4)]) (.cut [(2488,3,4),(10720,5,3)]) (.cut [(3860,2,4),(10720,5,3)]) (.cut [(5232,4,4)]) .keep (.cut [(7976,3,4)]))) (.fork (.cut [(4672,6,3)]) (.cut [(6240,5,3)]) (.cut [(7808,7,3)]) (.cut [(1536,9,2),(9376,5,3)]) (.cut [(10944,6,3)]) (.fork (.cut [(9768,3,4)]) .keep (.cut [(2908,2,4),(5120,10,1)]) (.cut [(4280,3,4)]) (.cut [(1536,9,3),(5652,2,4)]) (.cut [(7024,4,4)]) .keep) (.cut [(3104,5,3),(7168,10,1)])) (.cut [(3328,8,2),(7168,10,1)]) (.cut [(5120,10,2)]) (.cut [(6912,8,2)]) (.cut [(8704,9,2)]) (.cut [(10496,8,2)])),[(0, 0, 139, 0), (10013, 11, 8, 4618), (0, 0, 11, 0), (0, 0, 31, 0), (0, 0, 19, 0), (0, 0, 97, 0), (0, 0, 17, 0), (0, 0, 53, 0), (0, 0, 13, 0), (9101, 10, 13, 6563)]⟩
private theorem ok11_47 : checks 2048 12032 12288 c11_47 := by decide +kernel
private def c12_32 : Cert := ⟨3,1801,[0, 2058, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) .keep) (.cut [(3136,6,3)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.fork (.cut [(13328,4,4)]) (.cut [(16072,3,4)]) .keep (.cut [(2352,4,4)]) (.cut [(5096,3,4)]) (.cut [(7840,5,4)]) (.cut [(10584,3,4)]))) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(5376,8,2)]) (.fork (.fork .keep (.cut [(1904,4,4)]) (.cut [(4648,3,4)]) (.cut [(7392,5,4)]) (.cut [(10136,3,4)]) (.cut [(12880,4,4)]) (.cut [(15624,3,4)])) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[1280, 300, 1763, 342],(.fork (.fork (.cut [(2624,6,3)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.fork (.cut [(10072,3,4)]) (.cut [(12816,4,4)]) (.cut [(15560,3,4)]) .keep (.cut [(1840,4,4)]) (.cut [(4584,3,4)]) (.cut [(7328,5,4)])) (.fork .keep (.cut [(2232,3,4)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(4864,8,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) .keep (.cut [(1784,3,4)])) (.cut [(2176,7,3)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.fork .keep (.cut [(1392,4,4)]) (.cut [(4136,3,4)]) (.cut [(6880,5,4)]) (.cut [(9624,3,4)]) (.cut [(12368,4,4)]) (.cut [(15112,3,4)])))),[]⟩
private theorem ok12_32 : checks 4096 16384 16896 c12_32 := by decide +kernel
private def c12_33 : Cert := ⟨3,1801,[0, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.fork (.cut [(13328,4,4)]) (.cut [(16072,3,4)]) .keep (.cut [(2352,4,4)]) (.cut [(5096,3,4)]) (.cut [(7840,5,4)]) (.cut [(10584,3,4)]))) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(5376,8,2)]) (.fork (.fork .keep (.cut [(1904,4,4)]) (.cut [(4648,3,4)]) (.cut [(7392,5,4)]) (.cut [(10136,3,4)]) (.cut [(12880,4,4)]) (.cut [(15624,3,4)])) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[1280, 300, 1763, 342],(.fork (.fork (.cut [(2624,6,3)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.fork (.cut [(10072,3,4)]) (.cut [(12816,4,4)]) (.cut [(15560,3,4)]) .keep (.cut [(1840,4,4)]) (.cut [(4584,3,4)]) (.cut [(7328,5,4)])) (.fork .keep (.cut [(2232,3,4)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(4864,8,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) .keep (.cut [(1784,3,4)])) (.cut [(2176,7,3)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.fork .keep (.cut [(1392,4,4)]) (.cut [(4136,3,4)]) (.cut [(6880,5,4)]) (.cut [(9624,3,4)]) (.cut [(12368,4,4)]) (.cut [(15112,3,4)])))),[]⟩
private theorem ok12_33 : checks 4096 16896 17408 c12_33 := by decide +kernel
private def c12_34 : Cert := ⟨3,1801,[0, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.fork (.cut [(13328,4,4)]) (.cut [(16072,3,4)]) .keep (.cut [(2352,4,4)]) (.cut [(5096,3,4)]) (.cut [(7840,5,4)]) (.cut [(10584,3,4)]))) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(5376,8,2)]) (.fork (.fork .keep (.cut [(1904,4,4)]) (.cut [(4648,3,4)]) (.cut [(7392,5,4)]) (.cut [(10136,3,4)]) (.cut [(12880,4,4)]) (.cut [(15624,3,4)])) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[1280, 300, 1763, 342],(.fork (.fork (.cut [(2624,6,3)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.fork (.cut [(10072,3,4)]) (.cut [(12816,4,4)]) (.cut [(15560,3,4)]) .keep (.cut [(1840,4,4)]) (.cut [(4584,3,4)]) (.cut [(7328,5,4)])) (.fork .keep (.cut [(2232,3,4)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) .keep (.cut [(1784,3,4)])) (.cut [(2176,7,3)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.fork .keep (.cut [(1392,4,4),(10240,11,1)]) (.cut [(4136,3,4)]) (.cut [(6880,5,4)]) (.cut [(9624,3,4)]) (.cut [(12368,4,4)]) (.cut [(15112,3,4)])))),[(0, 0, 19, 0), (0, 0, 97, 0), (0, 0, 29, 0), (0, 0, 11, 0), (0, 0, 37, 0), (12588, 10, 23, 12181), (0, 0, 13, 0)]⟩
private theorem ok12_34 : checks 4096 17408 17920 c12_34 := by decide +kernel
private def c12_35 : Cert := ⟨3,1801,[0, 980, 42, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.fork (.cut [(13328,4,4)]) (.cut [(16072,3,4)]) .keep (.cut [(2352,4,4)]) (.cut [(5096,3,4)]) (.cut [(7840,5,4)]) (.cut [(10584,3,4)]))) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.fork .keep (.cut [(1904,4,4),(10240,11,1)]) (.cut [(4648,3,4)]) (.cut [(7392,5,4)]) (.cut [(10136,3,4)]) (.cut [(12880,4,4)]) (.cut [(15624,3,4)])) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[1280, 300, 1763],(.fork (.fork (.cut [(2624,6,3)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.fork (.cut [(10072,3,4)]) (.cut [(12816,4,4)]) (.cut [(15560,3,4)]) .keep (.cut [(1840,4,4),(10240,11,1)]) (.cut [(4584,3,4)]) (.cut [(7328,5,4)])) (.fork .keep (.cut [(2232,3,4)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) .keep (.cut [(1784,3,4),(10240,11,1)])) (.cut [(2176,7,3)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.cut [(17856,6,3)]))),[(0, 0, 89, 0), (0, 0, 11, 0), (0, 0, 103, 0), (14256, 12, 4, 14503), (0, 0, 13, 0), (0, 0, 149, 0), (0, 0, 23, 0), (11788, 11, 257, 613), (0, 0, 107, 0), (0, 0, 17, 0), (0, 0, 47, 0), (13836, 12, 17, 2843), (0, 0, 71, 0), (0, 0, 19, 0), (0, 0, 83, 0)]⟩
private theorem ok12_35 : checks 4096 17920 18432 c12_35 := by decide +kernel
private def c12_36 : Cert := ⟨3,1801,[0, 980, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.fork (.cut [(13328,4,4)]) (.cut [(16072,3,4)]) .keep (.cut [(2352,4,4),(10240,11,1)]) (.cut [(5096,3,4)]) (.cut [(7840,5,4)]) (.cut [(10584,3,4)]))) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.cut [(18368,6,3)]) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4),(10240,11,1)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[300],(.fork (.fork (.cut [(2624,6,3)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork .keep (.cut [(2232,3,4),(10240,11,1)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) (.cut [(18248,3,4)]) (.cut [(1784,3,4),(10240,11,1)])) (.cut [(2176,7,3),(10240,11,1)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.cut [(17856,6,3)]))),[]⟩
private theorem ok12_36 : checks 4096 18432 18944 c12_36 := by decide +kernel
private def c12_37 : Cert := ⟨3,1801,[0],(.fork (.fork (.fork .keep (.cut [(2744,3,4),(10240,11,1)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.cut [(18368,6,3)]) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) (.cut [(18760,3,4)]) (.cut [(2296,3,4),(10240,11,1)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3),(10240,11,1)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[],(.fork (.fork (.cut [(2624,6,3),(10240,11,1)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork (.cut [(18696,3,4)]) (.cut [(2232,3,4),(10240,11,1)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) (.cut [(18248,3,4)]) (.cut [(1784,3,4),(10240,11,1)])) (.cut [(2176,7,3),(10240,11,1)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.cut [(17856,6,3)]))),[]⟩
private theorem ok12_37 : checks 4096 18944 19456 c12_37 := by decide +kernel
private def c12_38 : Cert := ⟨3,1801,[],(.fork (.fork (.fork (.cut [(19208,3,4)]) (.cut [(2744,3,4),(10240,11,1)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.cut [(18368,6,3)]) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) (.cut [(18760,3,4)]) (.cut [(2296,3,4),(10240,11,1)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3),(10240,11,1)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[],(.fork (.fork (.cut [(2624,6,3),(10240,11,1)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork (.cut [(18696,3,4)]) (.cut [(2232,3,4),(10240,11,1)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2),(10240,11,1)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) (.cut [(18248,3,4)]) (.cut [(1784,3,4),(3072,10,1),(10240,11,1)])) (.cut [(2176,7,3),(10240,11,1)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.cut [(17856,6,3)]))),[]⟩
private theorem ok12_38 : checks 4096 19456 19968 c12_38 := by decide +kernel
private def c12_39 : Cert := ⟨3,1801,[0, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4),(10240,11,1)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.cut [(18368,6,3)]) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4),(10240,11,1)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3),(10240,11,1)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[300, 1763],(.fork (.fork (.cut [(2624,6,3),(10240,11,1)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork .keep (.cut [(2232,3,4),(10240,11,1)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2),(10240,11,1)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) .keep (.cut [(1784,3,4),(3072,10,1),(10240,11,1)])) (.cut [(2176,7,3),(10240,11,1)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.cut [(17856,6,3)]))),[(0, 0, 29, 0), (0, 0, 43, 0), (0, 0, 13, 0), (0, 0, 11, 0)]⟩
private theorem ok12_39 : checks 4096 19968 20480 c12_39 := by decide +kernel
private def c12_40 : Cert := ⟨3,1801,[0, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4),(10240,11,1)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.cut [(18368,6,3)]) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4),(10240,11,1)]) (.cut [(5040,4,4)])) (.cut [(2688,7,3),(10240,11,1)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[300, 1763],(.fork (.fork (.cut [(2624,6,3),(10240,11,1)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork .keep (.cut [(2232,3,4),(3072,10,1),(10240,11,1)]) (.cut [(4976,4,4)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2),(10240,11,1)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.fork (.fork (.cut [(4528,4,4),(14336,11,1)]) (.cut [(7272,3,4)]) (.cut [(10016,5,4)]) (.cut [(12760,3,4)]) (.cut [(15504,4,4)]) .keep (.cut [(1784,3,4),(3072,10,1),(10240,11,1)])) (.cut [(2176,7,3),(3072,10,1),(10240,11,1)]) (.cut [(5312,6,3)]) (.cut [(8448,8,3)]) (.cut [(11584,6,3)]) (.cut [(14720,7,3)]) (.cut [(17856,6,3)]))),[(0, 0, 13, 0), (16657, 12, 4, 14503), (0, 0, 53, 0), (0, 0, 59, 0), (0, 0, 19, 0), (0, 0, 11, 0), (14385, 11, 11, 12059), (0, 0, 17, 0)]⟩
private theorem ok12_40 : checks 4096 20480 20992 c12_40 := by decide +kernel
private def c12_41 : Cert := ⟨3,1801,[0, 1463],(.fork (.fork (.fork .keep (.cut [(2744,3,4),(10240,11,1)]) (.cut [(5488,4,4)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) (.cut [(13720,3,4)]) (.cut [(16464,4,4)])) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.fork (.cut [(18368,6,3)]) (.fork (.cut [(7784,3,4)]) (.cut [(10528,5,4)]) (.cut [(13272,3,4)]) (.cut [(16016,4,4)]) .keep (.cut [(2296,3,4),(3072,10,1),(10240,11,1)]) (.cut [(5040,4,4),(14336,11,1)])) (.cut [(2688,7,3),(10240,11,1)]) (.cut [(5824,6,3)]) (.cut [(8960,8,3)]) (.cut [(12096,6,3)]) (.cut [(15232,7,3)]))),[300],(.fork (.fork (.cut [(2624,6,3),(10240,11,1)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork .keep (.cut [(2232,3,4),(3072,10,1),(10240,11,1)]) (.cut [(4976,4,4),(14336,11,1)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) (.cut [(13208,3,4)]) (.cut [(15952,4,4)]))) (.cut [(3072,10,2),(10240,11,1)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[]⟩
private theorem ok12_41 : checks 4096 20992 21504 c12_41 := by decide +kernel
private def c12_42 : Cert := ⟨3,1801,[0, 1715],(.fork (.fork (.fork .keep (.cut [(2744,3,4),(10240,11,1)]) (.cut [(5488,4,4),(14336,11,1)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) .keep (.cut [(16464,4,4)])) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.cut [(21504,10,2)])),[],(.fork (.fork (.cut [(2624,6,3),(3072,10,1),(10240,11,1)]) (.cut [(5760,7,3)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.cut [(21440,6,3)])) (.cut [(3072,10,2),(10240,11,1)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[]⟩
private theorem ok12_42 : checks 4096 21504 22016 c12_42 := by decide +kernel
private def c12_43 : Cert := ⟨3,1801,[],(.fork (.fork (.cut [(21952,6,3)]) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.cut [(21504,10,2)])),[],(.fork (.fork (.cut [(2624,6,3),(3072,10,1),(10240,11,1)]) (.cut [(5760,7,3),(14336,11,1)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.cut [(21440,6,3)])) (.cut [(3072,10,2),(10240,11,1)]) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[]⟩
private theorem ok12_43 : checks 4096 22016 22528 c12_43 := by decide +kernel
private def c12_44 : Cert := ⟨3,1801,[],(.fork (.fork (.cut [(21952,6,3)]) (.cut [(3136,6,3),(10240,11,1)]) (.cut [(6272,7,3),(14336,11,1)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.cut [(21504,10,2)])),[],(.fork (.fork (.fork (.cut [(5368,3,4),(10240,11,1)]) (.cut [(8112,4,4)]) (.cut [(10856,3,4)]) (.cut [(13600,5,4)]) (.cut [(2624,6,3),(16344,3,4)]) (.cut [(19088,4,4)]) (.cut [(2624,6,4),(3072,10,1),(21832,3,4)])) (.cut [(5760,7,3),(14336,11,1)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.cut [(21440,6,3)])) (.fork (.cut [(9344,7,3)]) (.cut [(12480,6,3)]) (.cut [(15616,8,3)]) (.cut [(18752,6,3)]) (.cut [(21888,7,3)]) (.fork (.cut [(19536,4,4)]) (.cut [(3072,10,4),(22280,3,4)]) (.cut [(5816,3,4),(14336,11,1)]) (.cut [(8560,4,4)]) (.cut [(11304,3,4)]) (.cut [(14048,5,4)]) (.cut [(3072,10,3),(16792,3,4)])) (.cut [(6208,6,3),(14336,11,1)])) (.cut [(6656,9,2)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[]⟩
private theorem ok12_44 : checks 4096 22528 23040 c12_44 := by decide +kernel
private def c12_45 : Cert := ⟨3,1801,[1764],(.fork (.fork (.cut [(21952,6,3)]) (.fork (.cut [(8624,4,4)]) (.cut [(3136,6,3),(11368,3,4)]) (.cut [(14112,5,4)]) (.cut [(3136,6,3),(16856,3,4)]) (.cut [(19600,4,4)]) .keep (.cut [(5880,3,4),(14336,11,1)])) (.cut [(6272,7,3),(14336,11,1)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.cut [(21504,10,2)])),[2064, 601],(.fork (.fork (.fork (.cut [(5368,3,4),(10240,11,1)]) (.cut [(8112,4,4)]) (.cut [(10856,3,4)]) (.cut [(13600,5,4)]) (.cut [(2624,6,3),(16344,3,4)]) (.cut [(19088,4,4)]) .keep) (.cut [(5760,7,3),(14336,11,1)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.cut [(21440,6,3)])) (.fork (.cut [(9344,7,3)]) (.cut [(12480,6,3)]) (.cut [(15616,8,3)]) (.cut [(18752,6,3)]) (.cut [(21888,7,3)]) (.fork (.cut [(19536,4,4)]) .keep (.cut [(5816,3,4),(14336,11,1)]) (.cut [(8560,4,4)]) (.cut [(3072,10,3),(11304,3,4)]) (.cut [(14048,5,4)]) (.cut [(3072,10,3),(16792,3,4)])) (.cut [(6208,6,3),(14336,11,1)])) (.cut [(6656,9,2),(14336,11,1)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[]⟩
private theorem ok12_45 : checks 4096 23040 23552 c12_45 := by decide +kernel
private def c12_46 : Cert := ⟨3,1801,[0, 1715, 1764],(.fork (.fork (.fork .keep (.cut [(21952,6,4)]) (.cut [(5488,4,4),(21952,6,3)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) .keep (.cut [(16464,4,4)])) (.fork (.cut [(8624,4,4)]) (.cut [(3136,6,3),(11368,3,4)]) (.cut [(14112,5,4)]) (.cut [(3136,6,3),(16856,3,4)]) (.cut [(19600,4,4)]) .keep (.cut [(5880,3,4),(10240,11,1)])) (.cut [(6272,7,3),(14336,11,1)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.cut [(3584,9,2),(10240,11,1)]) (.cut [(7168,10,2),(14336,11,1)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.cut [(21504,10,2)])),[2064, 300, 2015, 601],(.fork (.fork (.fork (.cut [(5368,3,4),(10240,11,1)]) (.cut [(8112,4,4)]) (.cut [(2624,6,3),(10856,3,4)]) (.cut [(13600,5,4)]) (.cut [(2624,6,3),(16344,3,4)]) (.cut [(19088,4,4)]) .keep) (.cut [(5760,7,3),(10240,11,1)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork .keep (.cut [(21440,6,4)]) (.cut [(4976,4,4),(21440,6,3)]) (.cut [(7720,3,4)]) (.cut [(10464,5,4)]) .keep (.cut [(15952,4,4)]))) (.fork (.cut [(9344,7,3)]) (.cut [(12480,6,3)]) (.cut [(15616,8,3)]) (.cut [(18752,6,3)]) (.cut [(21888,7,3)]) (.fork (.cut [(19536,4,4)]) .keep (.cut [(5816,3,4),(10240,11,1)]) (.cut [(8560,4,4)]) (.cut [(3072,10,3),(11304,3,4)]) (.cut [(14048,5,4)]) (.cut [(3072,10,3),(16792,3,4)])) (.cut [(6208,6,3),(14336,11,1)])) (.cut [(6656,9,2),(14336,11,1)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[(0, 0, 37, 0), (0, 0, 43, 0), (0, 0, 197, 0), (0, 0, 11, 0)]⟩
private theorem ok12_46 : checks 4096 23552 24064 c12_46 := by decide +kernel
private def c12_47 : Cert := ⟨3,1801,[0, 1715, 1764, 301],(.fork (.fork (.fork .keep (.cut [(21952,6,4)]) (.cut [(5488,4,4),(21952,6,3)]) (.cut [(8232,3,4)]) (.cut [(10976,5,4)]) .keep (.cut [(16464,4,4)])) (.fork (.cut [(8624,4,4)]) (.cut [(3136,6,3),(11368,3,4)]) (.cut [(14112,5,4)]) (.cut [(3136,6,3),(16856,3,4)]) (.cut [(19600,4,4)]) .keep (.cut [(5880,3,4),(10240,11,1)])) (.cut [(6272,7,3),(14336,11,1)]) (.cut [(9408,6,3)]) (.cut [(12544,8,3)]) (.cut [(15680,6,3)]) (.cut [(18816,7,3)])) (.fork (.cut [(6720,6,3),(14336,11,1)]) (.cut [(9856,7,3)]) (.cut [(12992,6,3)]) (.cut [(16128,8,3)]) (.cut [(3584,9,2),(19264,6,3)]) (.cut [(22400,7,3)]) (.fork .keep (.cut [(6328,3,4),(14336,11,1)]) (.cut [(9072,4,4)]) (.cut [(3584,9,3),(11816,3,4)]) (.cut [(14560,5,4)]) (.cut [(3584,9,3),(17304,3,4)]) (.cut [(20048,4,4)]))) (.cut [(7168,10,2),(14336,11,1)]) (.cut [(10752,9,2)]) (.cut [(14336,11,2)]) (.cut [(17920,9,2)]) (.cut [(21504,10,2)])),[2064, 300, 2015, 601],(.fork (.fork (.fork (.cut [(5368,3,4),(10240,11,1)]) (.cut [(8112,4,4),(14336,11,1)]) (.cut [(2624,6,3),(10856,3,4)]) (.cut [(13600,5,4)]) (.cut [(2624,6,3),(3072,10,1),(16344,3,4)]) (.cut [(19088,4,4)]) .keep) (.cut [(5760,7,3),(10240,11,1)]) (.cut [(8896,6,3)]) (.cut [(12032,8,3)]) (.cut [(15168,6,3)]) (.cut [(18304,7,3)]) (.fork .keep (.cut [(21440,6,4)]) (.cut [(4976,4,4),(21440,6,3)]) (.cut [(7720,3,4),(21440,6,3)]) (.cut [(10464,5,4)]) .keep (.cut [(15952,4,4)]))) (.fork (.cut [(9344,7,3)]) (.cut [(12480,6,3)]) (.cut [(15616,8,3)]) (.cut [(3072,10,2),(18752,6,3)]) (.cut [(21888,7,3)]) (.fork (.cut [(19536,4,4)]) .keep (.cut [(5816,3,4),(10240,11,1)]) (.cut [(8560,4,4)]) (.cut [(3072,10,3),(11304,3,4)]) (.cut [(14048,5,4)]) (.cut [(3072,10,3),(16792,3,4)])) (.cut [(6208,6,3),(14336,11,1)])) (.cut [(6656,9,2),(14336,11,1)]) (.cut [(10240,11,2)]) (.cut [(13824,9,2)]) (.cut [(17408,10,2)]) (.cut [(20992,9,2)])),[(0, 0, 19, 0), (20283, 12, 8, 8893), (0, 0, 37, 0), (0, 0, 97, 0), (0, 0, 17, 0), (17211, 10, 109, 3353), (0, 0, 11, 0), (0, 0, 131, 0), (0, 0, 43, 0), (0, 0, 53, 0), (0, 0, 13, 0), (0, 0, 31, 0), (0, 0, 23, 0), (0, 0, 29, 0), (17969, 11, 13, 17221), (0, 0, 79, 0), (20017, 12, 4, 9484), (0, 0, 83, 0), (17969, 11, 137, 1811), (0, 0, 67, 0), (20017, 12, 43, 829), (20241, 12, 13, 4967), (20241, 12, 11, 4997), (0, 0, 47, 0), (20241, 12, 4, 7139), (0, 0, 61, 0), (0, 0, 73, 0)]⟩
private theorem ok12_47 : checks 4096 24064 24576 c12_47 := by decide +kernel
private def c13_32 : Cert := ⟨4,4202,[0, 2401, 7203, 12005, 2058, 6860, 9261, 14063, 3381, 5782, 10584, 15386, 2443, 7245, 12047, 14448, 3864, 8666, 11067, 15869],(.fork (.fork (.fork (.fork .keep .keep (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.fork .keep (.cut [(23324,2,5)]) .keep .keep (.cut [(4116,2,5)]) .keep (.cut [(13720,3,5)]))) (.cut [(6272,7,3)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.fork (.cut [(26656,5,4)]) (.cut [(32144,4,4)]) (.fork (.cut [(28028,2,5)]) .keep .keep (.cut [(8820,2,5)]) .keep (.cut [(18424,3,5)]) .keep) (.cut [(4704,5,4)]) (.cut [(10192,4,4)]) (.cut [(15680,6,4)]) (.cut [(21168,4,4)]))) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(10752,9,2)]) (.fork (.fork (.fork (.cut [(7924,2,5)]) .keep (.cut [(17528,3,5)]) .keep (.cut [(27132,2,5)]) .keep .keep) (.cut [(3808,5,4)]) (.cut [(9296,4,4)]) (.cut [(14784,6,4)]) (.cut [(20272,4,4)]) (.cut [(25760,5,4)]) (.cut [(31248,4,4)])) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep .keep (.cut [(8708,2,5)]) .keep) (.cut [(4592,4,4)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[1280, 3681, 8483, 13285, 300, 5102, 9904, 14706, 1763, 6565, 8966, 13768, 342, 5144, 9946, 12347],(.fork (.fork (.cut [(5248,7,3)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.fork (.cut [(20144,4,4)]) (.cut [(25632,5,4)]) (.cut [(31120,4,4)]) (.fork .keep .keep (.cut [(7796,2,5)]) .keep (.cut [(17400,3,5)]) .keep (.cut [(27004,2,5)])) (.cut [(3680,5,4)]) (.cut [(9168,4,4)]) (.cut [(14656,6,4)])) (.fork (.fork .keep (.cut [(8580,2,5)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(9728,9,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.fork .keep (.cut [(26892,2,5)]) .keep .keep (.cut [(7684,2,5)]) .keep (.cut [(17288,3,5)])) (.cut [(3568,4,4)])) (.cut [(4352,8,3)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.fork (.fork .keep (.cut [(16504,3,5)]) .keep (.cut [(26108,2,5)]) .keep .keep (.cut [(6900,2,5)])) (.cut [(2784,5,4)]) (.cut [(8272,4,4)]) (.cut [(13760,6,4)]) (.cut [(19248,4,4)]) (.cut [(24736,5,4)]) (.cut [(30224,4,4)])))),[(0, 0, 13, 0), (0, 0, 11, 0), (0, 0, 17, 0)]⟩
private theorem ok13_32 : checks 8192 32768 33792 c13_32 := by decide +kernel
private def c13_33 : Cert := ⟨4,4202,[0, 2401, 7203, 12005, 3381, 5782, 10584, 15386, 2443, 7245, 12047, 14448, 3864, 8666, 11067, 15869],(.fork (.fork (.fork (.fork .keep .keep (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.fork (.cut [(26656,5,4)]) (.cut [(32144,4,4)]) (.fork (.cut [(28028,2,5)]) .keep .keep (.cut [(8820,2,5)]) .keep (.cut [(18424,3,5)]) .keep) (.cut [(4704,5,4)]) (.cut [(10192,4,4)]) (.cut [(15680,6,4)]) (.cut [(21168,4,4)]))) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(10752,9,2)]) (.fork (.fork (.fork (.cut [(7924,2,5)]) .keep (.cut [(17528,3,5)]) .keep (.cut [(27132,2,5)]) .keep .keep) (.cut [(3808,5,4)]) (.cut [(9296,4,4)]) (.cut [(14784,6,4)]) (.cut [(20272,4,4)]) (.cut [(25760,5,4)]) (.cut [(31248,4,4)])) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep .keep (.cut [(8708,2,5)]) .keep) (.cut [(4592,4,4)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[1280, 3681, 8483, 13285, 300, 5102, 9904, 14706, 1763, 6565, 8966, 13768, 342, 5144, 9946, 12347],(.fork (.fork (.cut [(5248,7,3)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.fork (.cut [(20144,4,4)]) (.cut [(25632,5,4)]) (.cut [(31120,4,4)]) (.fork .keep .keep (.cut [(7796,2,5)]) .keep (.cut [(17400,3,5)]) .keep (.cut [(27004,2,5)])) (.cut [(3680,5,4)]) (.cut [(9168,4,4)]) (.cut [(14656,6,4)])) (.fork (.fork .keep (.cut [(8580,2,5)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(9728,9,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.fork .keep (.cut [(26892,2,5)]) .keep .keep (.cut [(7684,2,5)]) .keep (.cut [(17288,3,5)])) (.cut [(3568,4,4)])) (.cut [(4352,8,3)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.fork (.fork .keep (.cut [(16504,3,5)]) .keep (.cut [(26108,2,5)]) .keep .keep (.cut [(6900,2,5)])) (.cut [(2784,5,4)]) (.cut [(8272,4,4)]) (.cut [(13760,6,4)]) (.cut [(19248,4,4)]) (.cut [(24736,5,4)]) (.cut [(30224,4,4)])))),[(0, 0, 31, 0), (0, 0, 23, 0), (0, 0, 11, 0), (0, 0, 17, 0), (0, 0, 163, 0), (21775, 12, 11, 27989), (0, 0, 103, 0), (0, 0, 19, 0), (25815, 13, 31, 3691)]⟩
private theorem ok13_33 : checks 8192 33792 34816 c13_33 := by decide +kernel
private def c13_34 : Cert := ⟨4,4202,[0, 2401, 7203, 12005, 3381, 5782, 10584, 15386, 2443, 7245, 12047, 14448, 3864, 8666, 11067, 15869],(.fork (.fork (.fork (.fork .keep .keep (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.fork (.cut [(26656,5,4)]) (.cut [(32144,4,4)]) (.fork (.cut [(28028,2,5)]) .keep .keep (.cut [(8820,2,5)]) .keep (.cut [(18424,3,5)]) .keep) (.cut [(4704,5,4)]) (.cut [(10192,4,4)]) (.cut [(15680,6,4)]) (.cut [(21168,4,4)]))) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(10752,9,2)]) (.fork (.fork (.fork (.cut [(7924,2,5)]) .keep (.cut [(17528,3,5)]) .keep (.cut [(27132,2,5)]) .keep .keep) (.cut [(3808,5,4)]) (.cut [(9296,4,4)]) (.cut [(14784,6,4)]) (.cut [(20272,4,4)]) (.cut [(25760,5,4)]) (.cut [(31248,4,4)])) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep .keep (.cut [(8708,2,5)]) .keep) (.cut [(4592,4,4)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[1280, 3681, 8483, 13285, 300, 5102, 9904, 14706, 1763, 6565, 8966, 13768, 342, 5144, 9946, 12347],(.fork (.fork (.cut [(5248,7,3)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.fork (.cut [(20144,4,4)]) (.cut [(25632,5,4)]) (.cut [(31120,4,4)]) (.fork .keep .keep (.cut [(7796,2,5)]) .keep (.cut [(17400,3,5)]) .keep (.cut [(27004,2,5)])) (.cut [(3680,5,4)]) (.cut [(9168,4,4)]) (.cut [(14656,6,4)])) (.fork (.fork .keep (.cut [(8580,2,5)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.fork .keep (.cut [(26892,2,5)]) .keep .keep (.cut [(7684,2,5)]) .keep (.cut [(17288,3,5)])) (.cut [(3568,4,4)])) (.cut [(4352,8,3)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.fork (.fork .keep (.cut [(16504,3,5)]) .keep (.cut [(26108,2,5)]) .keep .keep (.cut [(6900,2,5)])) (.cut [(2784,5,4),(20480,12,1)]) (.cut [(8272,4,4)]) (.cut [(13760,6,4)]) (.cut [(19248,4,4)]) (.cut [(24736,5,4)]) (.cut [(30224,4,4)])))),[(0, 0, 67, 0), (0, 0, 23, 0)]⟩
private theorem ok13_34 : checks 8192 34816 35840 c13_34 := by decide +kernel
private def c13_35 : Cert := ⟨4,4202,[0, 2401, 7203, 12005, 3381, 5782, 10584, 15386, 2443, 7245, 12047, 14448, 3864, 8666, 11067, 15869],(.fork (.fork (.fork (.fork .keep .keep (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.fork (.cut [(26656,5,4)]) (.cut [(32144,4,4)]) (.fork (.cut [(28028,2,5)]) .keep .keep (.cut [(8820,2,5)]) .keep (.cut [(18424,3,5)]) .keep) (.cut [(4704,5,4)]) (.cut [(10192,4,4)]) (.cut [(15680,6,4)]) (.cut [(21168,4,4)]))) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.fork (.fork (.cut [(7924,2,5)]) .keep (.cut [(17528,3,5)]) .keep (.cut [(27132,2,5)]) .keep .keep) (.cut [(3808,5,4),(20480,12,1)]) (.cut [(9296,4,4)]) (.cut [(14784,6,4)]) (.cut [(20272,4,4)]) (.cut [(25760,5,4)]) (.cut [(31248,4,4)])) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep .keep (.cut [(8708,2,5)]) .keep) (.cut [(4592,4,4)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[1280, 3681, 8483, 13285, 300, 5102, 9904, 14706, 1763, 6565, 8966, 13768],(.fork (.fork (.cut [(5248,7,3)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.fork (.cut [(20144,4,4)]) (.cut [(25632,5,4)]) (.cut [(31120,4,4)]) (.fork .keep .keep (.cut [(7796,2,5)]) .keep (.cut [(17400,3,5)]) .keep (.cut [(27004,2,5)])) (.cut [(3680,5,4),(20480,12,1)]) (.cut [(9168,4,4)]) (.cut [(14656,6,4)])) (.fork (.fork .keep (.cut [(8580,2,5)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.fork .keep (.cut [(26892,2,5)]) .keep .keep (.cut [(7684,2,5)]) .keep (.cut [(17288,3,5)])) (.cut [(3568,4,4),(20480,12,1)])) (.cut [(4352,8,3)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.cut [(35712,7,3)]))),[(0, 0, 53, 0), (0, 0, 13, 0), (0, 0, 19, 0), (27880, 13, 4, 27326), (0, 0, 79, 0), (0, 0, 17, 0), (0, 0, 193, 0)]⟩
private theorem ok13_35 : checks 8192 35840 36864 c13_35 := by decide +kernel
private def c13_36 : Cert := ⟨4,4202,[0, 2401, 7203, 12005, 3381, 5782, 10584, 15386, 3864, 8666, 11067, 15869],(.fork (.fork (.fork (.fork .keep .keep (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.fork (.cut [(26656,5,4)]) (.cut [(32144,4,4)]) (.fork (.cut [(28028,2,5)]) .keep .keep (.cut [(8820,2,5)]) .keep (.cut [(18424,3,5)]) .keep) (.cut [(4704,5,4),(20480,12,1)]) (.cut [(10192,4,4)]) (.cut [(15680,6,4)]) (.cut [(21168,4,4)]))) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.cut [(36736,7,3)]) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep .keep (.cut [(8708,2,5)]) .keep) (.cut [(4592,4,4),(20480,12,1)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[300, 5102, 9904, 14706],(.fork (.fork (.cut [(5248,7,3)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.fork .keep (.cut [(8580,2,5)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4),(20480,12,1)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.cut [(36496,4,4)]) (.cut [(3568,4,4),(20480,12,1)])) (.cut [(4352,8,3),(20480,12,1)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.cut [(35712,7,3)]))),[]⟩
private theorem ok13_36 : checks 8192 36864 37888 c13_36 := by decide +kernel
private def c13_37 : Cert := ⟨4,4202,[0, 2401, 7203, 12005],(.fork (.fork (.fork (.fork .keep .keep (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4),(20480,12,1)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.cut [(36736,7,3)]) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.cut [(37520,4,4)]) (.cut [(4592,4,4),(20480,12,1)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3),(20480,12,1)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[],(.fork (.fork (.cut [(5248,7,3),(20480,12,1)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.cut [(37392,4,4)]) (.cut [(4464,4,4),(20480,12,1)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.cut [(36496,4,4)]) (.cut [(3568,4,4),(20480,12,1)])) (.cut [(4352,8,3),(20480,12,1)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.cut [(35712,7,3)]))),[]⟩
private theorem ok13_37 : checks 8192 37888 38912 c13_37 := by decide +kernel
private def c13_38 : Cert := ⟨4,4202,[],(.fork (.fork (.fork (.cut [(38416,4,4)]) (.cut [(5488,4,4),(20480,12,1)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.cut [(36736,7,3)]) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.cut [(37520,4,4)]) (.cut [(4592,4,4),(20480,12,1)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3),(20480,12,1)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[],(.fork (.fork (.cut [(5248,7,3),(20480,12,1)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.cut [(37392,4,4)]) (.cut [(4464,4,4),(20480,12,1)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2),(20480,12,1)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.cut [(36496,4,4)]) (.cut [(3568,4,4),(6144,11,1),(20480,12,1)])) (.cut [(4352,8,3),(20480,12,1)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.cut [(35712,7,3)]))),[]⟩
private theorem ok13_38 : checks 8192 38912 39936 c13_38 := by decide +kernel
private def c13_39 : Cert := ⟨4,4202,[0, 7203, 12005],(.fork (.fork (.fork (.fork .keep (.cut [(38416,4,5)]) (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4),(20480,12,1)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.cut [(36736,7,3)]) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.cut [(37520,4,4)]) (.cut [(4592,4,4),(20480,12,1)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3),(20480,12,1)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[],(.fork (.fork (.cut [(5248,7,3),(20480,12,1)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.cut [(37392,4,4)]) (.cut [(4464,4,4),(20480,12,1)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2),(20480,12,1)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.cut [(36496,4,4)]) (.cut [(3568,4,4),(6144,11,1),(20480,12,1)])) (.cut [(4352,8,3),(20480,12,1)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.cut [(35712,7,3)]))),[]⟩
private theorem ok13_39 : checks 8192 39936 40960 c13_39 := by decide +kernel
private def c13_40 : Cert := ⟨4,4202,[0, 7203, 12005, 3864, 8666, 15869],(.fork (.fork (.fork (.fork .keep (.cut [(38416,4,5)]) (.cut [(9604,2,5)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4),(20480,12,1)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.cut [(36736,7,3)]) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep (.cut [(37520,4,5)]) (.cut [(8708,2,5),(37520,4,4)]) .keep) (.cut [(4592,4,4),(20480,12,1)]) (.cut [(10080,5,4)])) (.cut [(5376,8,3),(20480,12,1)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[5102, 9904, 14706, 1763, 6565, 13768],(.fork (.fork (.cut [(5248,7,3),(20480,12,1)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.fork (.cut [(37392,4,5)]) (.cut [(8580,2,5),(37392,4,4)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4),(6144,11,1),(20480,12,1)]) (.cut [(9952,5,4)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2),(20480,12,1)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.fork (.fork (.cut [(9056,5,4),(28672,12,1)]) (.cut [(14544,4,4)]) (.cut [(20032,6,4)]) (.cut [(25520,4,4)]) (.cut [(31008,5,4)]) (.fork .keep (.cut [(26892,2,5)]) .keep (.cut [(36496,4,5)]) (.cut [(7684,2,5),(36496,4,4)]) .keep (.cut [(17288,3,5)])) (.cut [(3568,4,4),(6144,11,1),(20480,12,1)])) (.cut [(4352,8,3),(6144,11,1),(20480,12,1)]) (.cut [(10624,7,3)]) (.cut [(16896,9,3)]) (.cut [(23168,7,3)]) (.cut [(29440,8,3)]) (.cut [(35712,7,3)]))),[]⟩
private theorem ok13_40 : checks 8192 40960 41984 c13_40 := by decide +kernel
private def c13_41 : Cert := ⟨4,4202,[0, 7203, 12005, 3864, 8666, 15869],(.fork (.fork (.fork (.fork .keep (.cut [(38416,4,5)]) (.cut [(9604,2,5),(38416,4,4)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4),(20480,12,1)]) (.cut [(10976,5,4)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.fork (.cut [(36736,7,3)]) (.fork (.cut [(15568,4,4)]) (.cut [(21056,6,4)]) (.cut [(26544,4,4)]) (.cut [(32032,5,4)]) (.fork (.cut [(18312,3,5)]) .keep (.cut [(27916,2,5)]) .keep (.cut [(37520,4,5)]) (.cut [(8708,2,5),(37520,4,4)]) .keep) (.cut [(4592,4,4),(6144,11,1),(20480,12,1)]) (.cut [(10080,5,4),(28672,12,1)])) (.cut [(5376,8,3),(20480,12,1)]) (.cut [(11648,7,3)]) (.cut [(17920,9,3)]) (.cut [(24192,7,3)]) (.cut [(30464,8,3)]))),[5102, 9904, 14706],(.fork (.fork (.cut [(5248,7,3),(20480,12,1)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.fork (.cut [(37392,4,5)]) (.cut [(8580,2,5),(37392,4,4)]) .keep (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(4464,4,4),(6144,11,1),(20480,12,1)]) (.cut [(9952,5,4),(28672,12,1)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.cut [(26416,4,4)]) (.cut [(31904,5,4)]))) (.cut [(6144,11,2),(20480,12,1)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[]⟩
private theorem ok13_41 : checks 8192 41984 43008 c13_41 := by decide +kernel
private def c13_42 : Cert := ⟨4,4202,[0, 7203, 12005],(.fork (.fork (.fork (.fork .keep (.cut [(38416,4,5)]) (.cut [(9604,2,5),(38416,4,4)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(5488,4,4),(20480,12,1)]) (.cut [(10976,5,4),(28672,12,1)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.cut [(27440,4,4)]) (.cut [(32928,5,4)])) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.cut [(43008,11,2)])),[],(.fork (.fork (.cut [(5248,7,3),(6144,11,1),(20480,12,1)]) (.cut [(11520,8,3)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.cut [(42880,7,3)])) (.cut [(6144,11,2),(20480,12,1)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[]⟩
private theorem ok13_42 : checks 8192 43008 44032 c13_42 := by decide +kernel
private def c13_43 : Cert := ⟨4,4202,[],(.fork (.fork (.cut [(43904,7,3)]) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.cut [(43008,11,2)])),[],(.fork (.fork (.cut [(5248,7,3),(6144,11,1),(20480,12,1)]) (.cut [(11520,8,3),(28672,12,1)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.cut [(42880,7,3)])) (.cut [(6144,11,2),(20480,12,1)]) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[]⟩
private theorem ok13_43 : checks 8192 44032 45056 c13_43 := by decide +kernel
private def c13_44 : Cert := ⟨4,4202,[],(.fork (.fork (.cut [(43904,7,3)]) (.cut [(6272,7,3),(20480,12,1)]) (.cut [(12544,8,3),(28672,12,1)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.cut [(43008,11,2)])),[],(.fork (.fork (.fork (.cut [(10736,4,4),(20480,12,1)]) (.cut [(16224,5,4)]) (.cut [(21712,4,4)]) (.cut [(27200,6,4)]) (.cut [(5248,7,3),(32688,4,4)]) (.cut [(38176,5,4)]) (.cut [(5248,7,4),(43664,4,4)])) (.cut [(11520,8,3),(28672,12,1)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.cut [(42880,7,3)])) (.fork (.cut [(18688,8,3)]) (.cut [(24960,7,3)]) (.cut [(31232,9,3)]) (.cut [(37504,7,3)]) (.cut [(43776,8,3)]) (.fork (.cut [(39072,5,4)]) (.cut [(6144,11,4),(44560,4,4)]) (.cut [(11632,4,4),(28672,12,1)]) (.cut [(17120,5,4)]) (.cut [(22608,4,4)]) (.cut [(28096,6,4)]) (.cut [(6144,11,3),(33584,4,4)])) (.cut [(12416,7,3),(28672,12,1)])) (.cut [(13312,10,2)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[]⟩
private theorem ok13_44 : checks 8192 45056 46080 c13_44 := by decide +kernel
private def c13_45 : Cert := ⟨4,4202,[],(.fork (.fork (.cut [(43904,7,3)]) (.fork (.cut [(17248,5,4)]) (.cut [(22736,4,4)]) (.cut [(28224,6,4)]) (.cut [(6272,7,3),(33712,4,4)]) (.cut [(39200,5,4)]) (.cut [(6272,7,4),(44688,4,4)]) (.cut [(11760,4,4),(28672,12,1)])) (.cut [(12544,8,3),(28672,12,1)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.cut [(43008,11,2)])),[3002, 7804, 12606],(.fork (.fork (.fork (.cut [(10736,4,4),(20480,12,1)]) (.cut [(16224,5,4)]) (.cut [(21712,4,4)]) (.cut [(27200,6,4)]) (.cut [(5248,7,3),(32688,4,4)]) (.cut [(38176,5,4)]) (.cut [(5248,7,4),(6144,11,1),(43664,4,4)])) (.cut [(11520,8,3),(28672,12,1)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.cut [(42880,7,3)])) (.fork (.cut [(18688,8,3)]) (.cut [(24960,7,3)]) (.cut [(31232,9,3)]) (.cut [(37504,7,3)]) (.cut [(43776,8,3)]) (.fork (.cut [(39072,5,4)]) (.fork (.cut [(15748,2,5)]) .keep (.cut [(25352,3,5)]) .keep (.cut [(34956,2,5)]) .keep (.cut [(44560,4,5)])) (.cut [(11632,4,4),(28672,12,1)]) (.cut [(17120,5,4)]) (.cut [(22608,4,4)]) (.cut [(28096,6,4)]) (.cut [(6144,11,3),(33584,4,4)])) (.cut [(12416,7,3),(28672,12,1)])) (.cut [(13312,10,2),(28672,12,1)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[]⟩
private theorem ok13_45 : checks 8192 46080 47104 c13_45 := by decide +kernel
private def c13_46 : Cert := ⟨4,4202,[0, 7203, 12005, 1715, 13720, 1764, 6566, 13769],(.fork (.fork (.fork (.fork .keep (.cut [(38416,4,5)]) (.cut [(9604,2,5),(43904,7,3)]) .keep (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(43904,7,4)]) (.cut [(10976,5,4),(43904,7,3)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.fork .keep (.cut [(37044,2,5)]) (.cut [(8232,3,5),(43904,7,3)]) (.cut [(46648,3,5)]) (.cut [(17836,2,5)]) .keep (.cut [(27440,4,5)])) (.cut [(32928,5,4)])) (.fork (.cut [(17248,5,4)]) (.cut [(6272,7,3),(22736,4,4)]) (.cut [(28224,6,4)]) (.cut [(6272,7,3),(33712,4,4)]) (.cut [(39200,5,4)]) (.fork .keep (.cut [(35084,2,5)]) .keep (.cut [(44688,4,5)]) (.cut [(15876,2,5)]) .keep (.cut [(25480,3,5)])) (.cut [(11760,4,4),(20480,12,1)])) (.cut [(12544,8,3),(28672,12,1)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.cut [(7168,10,2),(20480,12,1)]) (.cut [(14336,11,2),(28672,12,1)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.cut [(43008,11,2)])),[4465, 11668, 16470, 9904, 14706, 11619, 16421, 3002, 7804, 12606],(.fork (.fork (.fork (.cut [(10736,4,4),(20480,12,1)]) (.cut [(16224,5,4)]) (.cut [(21712,4,4)]) (.cut [(27200,6,4)]) (.cut [(5248,7,3),(32688,4,4)]) (.cut [(38176,5,4)]) (.fork (.cut [(34060,2,5)]) .keep (.cut [(43664,4,5)]) (.cut [(14852,2,5),(43664,4,4)]) .keep (.cut [(24456,3,5)]) .keep)) (.cut [(11520,8,3),(20480,12,1)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.fork (.cut [(37392,4,5)]) (.cut [(8580,2,5),(42880,7,3)]) (.cut [(46996,2,5)]) (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(42880,7,4)]) (.cut [(9952,5,4),(42880,7,3)]) (.cut [(15440,4,4)]) (.cut [(20928,6,4)]) (.fork (.cut [(36020,2,5)]) (.cut [(7208,3,5),(42880,7,3)]) (.cut [(45624,3,5)]) (.cut [(16812,2,5)]) .keep (.cut [(26416,4,5)]) .keep) (.cut [(31904,5,4)]))) (.fork (.cut [(18688,8,3)]) (.cut [(24960,7,3)]) (.cut [(31232,9,3)]) (.cut [(37504,7,3)]) (.cut [(43776,8,3)]) (.fork (.cut [(39072,5,4)]) (.fork (.cut [(15748,2,5)]) .keep (.cut [(25352,3,5)]) .keep (.cut [(34956,2,5)]) .keep (.cut [(44560,4,5)])) (.cut [(11632,4,4),(20480,12,1)]) (.cut [(17120,5,4)]) (.cut [(22608,4,4)]) (.cut [(28096,6,4)]) (.cut [(6144,11,3),(33584,4,4)])) (.cut [(12416,7,3),(28672,12,1)])) (.cut [(13312,10,2),(28672,12,1)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[(0, 0, 19, 0), (39451, 13, 67, 593), (0, 0, 17, 0), (0, 0, 103, 0), (39899, 13, 227, 331), (0, 0, 79, 0), (0, 0, 11, 0), (0, 0, 163, 0), (0, 0, 149, 0), (39451, 13, 11, 14089), (0, 0, 43, 0), (0, 0, 13, 0), (0, 0, 109, 0), (35117, 12, 41, 10537), (0, 0, 41, 0), (39745, 13, 2, 10678), (35355, 12, 149, 3331), (39451, 13, 269, 457), (0, 0, 29, 0), (39451, 13, 13, 6686)]⟩
private theorem ok13_46 : checks 8192 47104 48128 c13_46 := by decide +kernel
private def c13_47 : Cert := ⟨4,4202,[0, 12005, 1715, 13720, 1764, 6566, 13769, 5103, 9905, 14707],(.fork (.fork (.fork (.fork .keep (.cut [(38416,4,5)]) (.cut [(9604,2,5),(43904,7,3)]) (.cut [(48020,2,5)]) (.cut [(19208,3,5)]) .keep (.cut [(28812,2,5)])) (.cut [(43904,7,4)]) (.cut [(10976,5,4),(43904,7,3)]) (.cut [(16464,4,4)]) (.cut [(21952,6,4)]) (.fork .keep (.cut [(37044,2,5)]) (.cut [(8232,3,5),(43904,7,3)]) (.cut [(46648,3,5)]) (.cut [(17836,2,5)]) .keep (.cut [(27440,4,5)])) (.cut [(32928,5,4)])) (.fork (.cut [(17248,5,4)]) (.cut [(6272,7,3),(22736,4,4)]) (.cut [(28224,6,4)]) (.cut [(6272,7,3),(33712,4,4)]) (.cut [(39200,5,4)]) (.fork .keep (.cut [(35084,2,5)]) .keep (.cut [(44688,4,5)]) (.cut [(15876,2,5),(44688,4,4)]) .keep (.cut [(25480,3,5)])) (.cut [(11760,4,4),(20480,12,1)])) (.cut [(12544,8,3),(28672,12,1)]) (.cut [(18816,7,3)]) (.cut [(25088,9,3)]) (.cut [(31360,7,3)]) (.cut [(37632,8,3)])) (.fork (.cut [(13440,7,3),(28672,12,1)]) (.cut [(19712,8,3)]) (.cut [(25984,7,3)]) (.cut [(32256,9,3)]) (.cut [(7168,10,2),(38528,7,3)]) (.cut [(44800,8,3)]) (.fork (.fork (.cut [(45584,4,5)]) (.cut [(16772,2,5)]) .keep (.cut [(26376,3,5)]) .keep (.cut [(35980,2,5)]) .keep) (.cut [(12656,4,4),(28672,12,1)]) (.cut [(18144,5,4)]) (.cut [(7168,10,3),(23632,4,4)]) (.cut [(29120,6,4)]) (.cut [(7168,10,3),(34608,4,4)]) (.cut [(40096,5,4)]))) (.cut [(14336,11,2),(28672,12,1)]) (.cut [(21504,10,2)]) (.cut [(28672,12,2)]) (.cut [(35840,10,2)]) (.cut [(43008,11,2)])),[4465, 11668, 16470, 9904, 14706, 11619, 16421, 3002, 7804, 12606],(.fork (.fork (.fork (.cut [(10736,4,4),(20480,12,1)]) (.cut [(16224,5,4),(28672,12,1)]) (.cut [(21712,4,4)]) (.cut [(27200,6,4)]) (.cut [(5248,7,3),(32688,4,4)]) (.cut [(38176,5,4)]) (.fork (.cut [(34060,2,5)]) .keep (.cut [(43664,4,5)]) (.cut [(14852,2,5),(43664,4,4)]) .keep (.cut [(24456,3,5)]) .keep)) (.cut [(11520,8,3),(20480,12,1)]) (.cut [(17792,7,3)]) (.cut [(24064,9,3)]) (.cut [(30336,7,3)]) (.cut [(36608,8,3)]) (.fork (.fork (.cut [(37392,4,5)]) (.cut [(8580,2,5),(42880,7,3)]) (.cut [(46996,2,5)]) (.cut [(18184,3,5)]) .keep (.cut [(27788,2,5)]) .keep) (.cut [(42880,7,4)]) (.cut [(9952,5,4),(42880,7,3)]) (.cut [(15440,4,4),(42880,7,3)]) (.cut [(20928,6,4)]) (.fork (.cut [(36020,2,5)]) (.cut [(7208,3,5),(42880,7,3)]) (.cut [(45624,3,5)]) (.cut [(16812,2,5)]) .keep (.cut [(26416,4,5)]) .keep) (.cut [(31904,5,4)]))) (.fork (.cut [(18688,8,3)]) (.cut [(24960,7,3)]) (.cut [(31232,9,3)]) (.cut [(6144,11,2),(37504,7,3)]) (.cut [(43776,8,3)]) (.fork (.cut [(39072,5,4)]) (.fork (.cut [(15748,2,5),(44560,4,4)]) .keep (.cut [(25352,3,5)]) .keep (.cut [(34956,2,5)]) .keep (.cut [(44560,4,5)])) (.cut [(11632,4,4),(20480,12,1)]) (.cut [(17120,5,4)]) (.cut [(6144,11,3),(22608,4,4)]) (.cut [(28096,6,4)]) (.cut [(6144,11,3),(33584,4,4)])) (.cut [(12416,7,3),(28672,12,1)])) (.cut [(13312,10,2),(28672,12,1)]) (.cut [(20480,12,2)]) (.cut [(27648,10,2)]) (.cut [(34816,11,2)]) (.cut [(41984,10,2)])),[(0, 0, 13, 0), (36335, 12, 23, 10471), (0, 0, 11, 0), (40431, 13, 4, 27634), (0, 0, 17, 0), (0, 0, 19, 0)]⟩
private theorem ok13_47 : checks 8192 48128 49152 c13_47 := by decide +kernel

private theorem bounds (a i : ℕ) (ha : 7 ≤ a) (hb : a < 13) (hi : 32 ≤ i) (hj : i < 48) :
    ∃ L U c, 4*L = i*2^a ∧ 4*U = (i+1)*2^a ∧ checks (2*2^a) L U c := by
  interval_cases a <;> interval_cases i
  · exact ⟨1024,1056,_,rfl,rfl,ok8_32⟩
  · exact ⟨1056,1088,_,rfl,rfl,ok8_33⟩
  · exact ⟨1088,1120,_,rfl,rfl,ok8_34⟩
  · exact ⟨1120,1152,_,rfl,rfl,ok8_35⟩
  · exact ⟨1152,1184,_,rfl,rfl,ok8_36⟩
  · exact ⟨1184,1216,_,rfl,rfl,ok8_37⟩
  · exact ⟨1216,1248,_,rfl,rfl,ok8_38⟩
  · exact ⟨1248,1280,_,rfl,rfl,ok8_39⟩
  · exact ⟨1280,1312,_,rfl,rfl,ok8_40⟩
  · exact ⟨1312,1344,_,rfl,rfl,ok8_41⟩
  · exact ⟨1344,1376,_,rfl,rfl,ok8_42⟩
  · exact ⟨1376,1408,_,rfl,rfl,ok8_43⟩
  · exact ⟨1408,1440,_,rfl,rfl,ok8_44⟩
  · exact ⟨1440,1472,_,rfl,rfl,ok8_45⟩
  · exact ⟨1472,1504,_,rfl,rfl,ok8_46⟩
  · exact ⟨1504,1536,_,rfl,rfl,ok8_47⟩
  · exact ⟨2048,2112,_,rfl,rfl,ok9_32⟩
  · exact ⟨2112,2176,_,rfl,rfl,ok9_33⟩
  · exact ⟨2176,2240,_,rfl,rfl,ok9_34⟩
  · exact ⟨2240,2304,_,rfl,rfl,ok9_35⟩
  · exact ⟨2304,2368,_,rfl,rfl,ok9_36⟩
  · exact ⟨2368,2432,_,rfl,rfl,ok9_37⟩
  · exact ⟨2432,2496,_,rfl,rfl,ok9_38⟩
  · exact ⟨2496,2560,_,rfl,rfl,ok9_39⟩
  · exact ⟨2560,2624,_,rfl,rfl,ok9_40⟩
  · exact ⟨2624,2688,_,rfl,rfl,ok9_41⟩
  · exact ⟨2688,2752,_,rfl,rfl,ok9_42⟩
  · exact ⟨2752,2816,_,rfl,rfl,ok9_43⟩
  · exact ⟨2816,2880,_,rfl,rfl,ok9_44⟩
  · exact ⟨2880,2944,_,rfl,rfl,ok9_45⟩
  · exact ⟨2944,3008,_,rfl,rfl,ok9_46⟩
  · exact ⟨3008,3072,_,rfl,rfl,ok9_47⟩
  · exact ⟨4096,4224,_,rfl,rfl,ok10_32⟩
  · exact ⟨4224,4352,_,rfl,rfl,ok10_33⟩
  · exact ⟨4352,4480,_,rfl,rfl,ok10_34⟩
  · exact ⟨4480,4608,_,rfl,rfl,ok10_35⟩
  · exact ⟨4608,4736,_,rfl,rfl,ok10_36⟩
  · exact ⟨4736,4864,_,rfl,rfl,ok10_37⟩
  · exact ⟨4864,4992,_,rfl,rfl,ok10_38⟩
  · exact ⟨4992,5120,_,rfl,rfl,ok10_39⟩
  · exact ⟨5120,5248,_,rfl,rfl,ok10_40⟩
  · exact ⟨5248,5376,_,rfl,rfl,ok10_41⟩
  · exact ⟨5376,5504,_,rfl,rfl,ok10_42⟩
  · exact ⟨5504,5632,_,rfl,rfl,ok10_43⟩
  · exact ⟨5632,5760,_,rfl,rfl,ok10_44⟩
  · exact ⟨5760,5888,_,rfl,rfl,ok10_45⟩
  · exact ⟨5888,6016,_,rfl,rfl,ok10_46⟩
  · exact ⟨6016,6144,_,rfl,rfl,ok10_47⟩
  · exact ⟨8192,8448,_,rfl,rfl,ok11_32⟩
  · exact ⟨8448,8704,_,rfl,rfl,ok11_33⟩
  · exact ⟨8704,8960,_,rfl,rfl,ok11_34⟩
  · exact ⟨8960,9216,_,rfl,rfl,ok11_35⟩
  · exact ⟨9216,9472,_,rfl,rfl,ok11_36⟩
  · exact ⟨9472,9728,_,rfl,rfl,ok11_37⟩
  · exact ⟨9728,9984,_,rfl,rfl,ok11_38⟩
  · exact ⟨9984,10240,_,rfl,rfl,ok11_39⟩
  · exact ⟨10240,10496,_,rfl,rfl,ok11_40⟩
  · exact ⟨10496,10752,_,rfl,rfl,ok11_41⟩
  · exact ⟨10752,11008,_,rfl,rfl,ok11_42⟩
  · exact ⟨11008,11264,_,rfl,rfl,ok11_43⟩
  · exact ⟨11264,11520,_,rfl,rfl,ok11_44⟩
  · exact ⟨11520,11776,_,rfl,rfl,ok11_45⟩
  · exact ⟨11776,12032,_,rfl,rfl,ok11_46⟩
  · exact ⟨12032,12288,_,rfl,rfl,ok11_47⟩
  · exact ⟨16384,16896,_,rfl,rfl,ok12_32⟩
  · exact ⟨16896,17408,_,rfl,rfl,ok12_33⟩
  · exact ⟨17408,17920,_,rfl,rfl,ok12_34⟩
  · exact ⟨17920,18432,_,rfl,rfl,ok12_35⟩
  · exact ⟨18432,18944,_,rfl,rfl,ok12_36⟩
  · exact ⟨18944,19456,_,rfl,rfl,ok12_37⟩
  · exact ⟨19456,19968,_,rfl,rfl,ok12_38⟩
  · exact ⟨19968,20480,_,rfl,rfl,ok12_39⟩
  · exact ⟨20480,20992,_,rfl,rfl,ok12_40⟩
  · exact ⟨20992,21504,_,rfl,rfl,ok12_41⟩
  · exact ⟨21504,22016,_,rfl,rfl,ok12_42⟩
  · exact ⟨22016,22528,_,rfl,rfl,ok12_43⟩
  · exact ⟨22528,23040,_,rfl,rfl,ok12_44⟩
  · exact ⟨23040,23552,_,rfl,rfl,ok12_45⟩
  · exact ⟨23552,24064,_,rfl,rfl,ok12_46⟩
  · exact ⟨24064,24576,_,rfl,rfl,ok12_47⟩
  · exact ⟨32768,33792,_,rfl,rfl,ok13_32⟩
  · exact ⟨33792,34816,_,rfl,rfl,ok13_33⟩
  · exact ⟨34816,35840,_,rfl,rfl,ok13_34⟩
  · exact ⟨35840,36864,_,rfl,rfl,ok13_35⟩
  · exact ⟨36864,37888,_,rfl,rfl,ok13_36⟩
  · exact ⟨37888,38912,_,rfl,rfl,ok13_37⟩
  · exact ⟨38912,39936,_,rfl,rfl,ok13_38⟩
  · exact ⟨39936,40960,_,rfl,rfl,ok13_39⟩
  · exact ⟨40960,41984,_,rfl,rfl,ok13_40⟩
  · exact ⟨41984,43008,_,rfl,rfl,ok13_41⟩
  · exact ⟨43008,44032,_,rfl,rfl,ok13_42⟩
  · exact ⟨44032,45056,_,rfl,rfl,ok13_43⟩
  · exact ⟨45056,46080,_,rfl,rfl,ok13_44⟩
  · exact ⟨46080,47104,_,rfl,rfl,ok13_45⟩
  · exact ⟨47104,48128,_,rfl,rfl,ok13_46⟩
  · exact ⟨48128,49152,_,rfl,rfl,ok13_47⟩

theorem OMA.solution : OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn h9 _ h0 h5 a k p q w ha _ hw hl hu _ hk hk' hb hc hp hq hql hl' _ e ep eq
  by_contra! hlarge
  have ha' : 7 ≤ a := by
    by_contra! h
    have h1 : w ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 6 by omega)
    have h2 := Nat.pow_le_pow_left h1 2
    omega
  let i := 4*(k+7*w)/w
  have hw' : 0 < w := by omega
  have hi : 32 ≤ i := (Nat.le_div_iff_mul_le hw').mpr (by omega)
  have hj : i < 48 := (Nat.div_lt_iff_lt_mul hw').mpr (by omega)
  obtain ⟨L,U,c,hL,hU,ok⟩ := bounds a i ha' ha hi hj
  change 4*L = i*w at hL
  change 4*U = (i+1)*w at hU
  have h1 : i*w ≤ 4*(k+7*w) := (Nat.le_div_iff_mul_le hw').mp (le_refl i)
  have h2 : 4*(k+7*w) < (i+1)*w := (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self i)
  exact solve (a := a) hn h9 (by omega) hlarge w rfl hw hl hk (by omega) (by omega)
    hb hc hp hq hql hl' e ep eq c ok
