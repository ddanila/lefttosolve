import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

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



private abbrev Step := ℕ × ℕ × ℕ × ℕ

private def expand (V r : ℕ) (u : Step) : ℕ × ℕ × ℕ :=
  let (j,i,s,t) := u
  let m := V/2^j * 7^i
  let R := if s = 0 then r else if s = 1 then 0 else 6
  (V*R%m + t*m, V.log2-j, i)

private inductive RootTree where
  | keep
  | cut (ls : List Step)
  | fork (a b c d e f g : RootTree)


private def tips (p r : ℕ) : RootTree → List ℕ
  | .keep => [r]
  | .cut _ => []
  | .fork a b c d e f g =>
    tips (7*p) r a ++ tips (7*p) (r+p) b ++ tips (7*p) (r+2*p) c ++
    tips (7*p) (r+3*p) d ++ tips (7*p) (r+4*p) e ++ tips (7*p) (r+5*p) f ++
    tips (7*p) (r+6*p) g

private def test (V L U P : ℕ) (p r : ℕ) : RootTree → Bool
  | .keep => decide (p = P)
  | .cut ls => valid V L U p r 0 (ls.map (expand V r))
  | .fork a b c d e f g =>
    decide (P%(7*p) = 0) && test V L U P (7*p) r a &&
      test V L U P (7*p) (r+p) b && test V L U P (7*p) (r+2*p) c &&
      test V L U P (7*p) (r+3*p) d && test V L U P (7*p) (r+4*p) e &&
      test V L U P (7*p) (r+5*p) f && test V L U P (7*p) (r+6*p) g

private theorem treeSound {V L U M P R : ℕ} (C : Box V L U M)
    (er : (P:ℤ) ∣ G C.x (V*M : ℕ) C.q R) (hR : R < P)
    (t : RootTree) (p r : ℕ) (hp : 0 < p) (hd : p ∣ P) (hr : R%p = r)
    (h : test V L U P p r t) : R ∈ tips p r t := by
  induction t generalizing p r with
  | keep =>
    simp only [test,decide_eq_true_eq] at h
    rw [h,Nat.mod_eq_of_lt hR] at hr
    simpa [tips] using hr
  | cut ls =>
    exfalso
    refine chainSound (p := p) (r := r) C ?_ 0 (by simpa using C.hb) (ls.map (expand V r)) h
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
    simp only [tips,List.mem_append]
    rcases hh with h|h|h|h|h|h|h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (ia _ _ hp7 hd7 h ha))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (ib _ _ hp7 hd7 h hb))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (ic _ _ hp7 hd7 h hc)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (id _ _ hp7 hd7 h hd''))))
    · exact Or.inl (Or.inl (Or.inr (ie _ _ hp7 hd7 h he)))

    · exact Or.inl (Or.inr (iff1 _ _ hp7 hd7 h hf))
    · exact Or.inr (ig _ _ hp7 hd7 h hg)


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

private def factorial128 : ℕ := 385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000000

private def stepWitness (V x n j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a := V.log2-j.log2
  let z := x-j*2^a
  let r := (n-H z)/2^a
  let f := Nat.gcd r factorial128
  (z,a,f,r/f)

private def easy (V x p q n : ℕ) : Bool :=
  verify p n (0,0,Nat.gcd p factorial128,0) ||
  verify q n (0,0,Nat.gcd q factorial128,0) ||
  verify p n (0,0,149,0) || verify q n (0,0,149,0) ||
  (List.range 64).any (fun i => verify p n (stepWitness V x n (i+1)))

private theorem easySound {V x p q n : ℕ} (hn : n ∈ S) (hp : p.Prime) (hq : q.Prime)
    (h : easy V x p q n) : False := by
  simp only [easy,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (((h|h)|h)|h)|⟨i,_,h⟩
  · exact witnessSound hn hp _ h
  · exact witnessSound hn hq _ h
  · exact witnessSound hn hp _ h
  · exact witnessSound hn hq _ h
  · exact witnessSound hn hp _ h

private def checkPoint (V x t : ℕ) : Bool :=
  let w := V/2
  let k := x-7*w
  let n := H x-V*t
  let p := (n-H k)/(w*7)
  let q := (n-H (k+2*w))/(w*7)
  if 1332329 < n ∧ n%5 ≥ 2 ∧ n%3 ≠ 0 ∧ n%9 ≠ 1 ∧
     p%3 ≠ 0 ∧ p%5 ≠ 0 ∧ q%3 ≠ 0 ∧ q%5 ≠ 0 then
    easy V x p q n
  else true

private def screen (V L U P inv r s : ℕ) : Bool :=
  scan L (U-1) P (inv*(1+2*V*(r+s))) fun x =>
  let w := V/2
  let floor := max (128*w^2) (H (x-7*w+2*w)+w*7*(15*w+1))
  if L ≤ x ∧ x < U ∧ 8*w < x ∧ floor ≤ H x then
    scan 0 ((H x-floor)/V) P (2*V*(r*s)) fun t =>
      if t ≤ (H x-floor)/V then checkPoint V x t else true
  else true

private structure Cert where
  b : ℕ
  inv : ℕ
  tr : RootTree
  ts : RootTree

private def checks (V L U : ℕ) (c : Cert) : Bool :=
  let P := 7^(c.b+1)
  decide (4*c.inv%P=1) && test V L U P 7 0 c.tr && test V L U P 7 6 c.ts &&
    (tips 7 0 c.tr).all fun r => (tips 7 6 c.ts).all fun s => screen V L U P c.inv r s

private theorem pointSound {n k w p q t : ℕ} (hn : n ∈ S) (hw : 32 ≤ w)
    (hn' : 1332329 < n) (h9 : ¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9])
    (h5 : 2 ≤ n%5) (hp : p.Prime) (hq : q.Prime) (hl : 15*w < q) (hl' : q < p)
    (ep : n = H k+w*7*p) (eq : n = H (k+2*w)+w*7*q)
    (en : H (k+7*w) = n+2*w*t)
    (ok : checkPoint (2*w) (k+7*w) t) : False := by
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
  exact easySound hn hp hq ok

private theorem screenSound {w k q t n L U P inv r s : ℕ}
    (hw : 32 ≤ w) (hk : w < k) (lo : L ≤ k+7*w) (hi : k+7*w < U)
    (hl : 128*w^2 ≤ n) (hq : 15*w < q)
    (eq : n = H (k+2*w)+w*7*q)
    (en : H (k+7*w) = n+2*w*t)
    (hx : 4*(k+7*w) ≡ 1+2*(2*w)*(r+s) [MOD P])
    (ht : t ≡ 2*(2*w)*(r*s) [MOD P]) (hinv : 4*inv%P=1) (hP : 1 < P)
    (ok : screen (2*w) L U P inv r s) :
    checkPoint (2*w) (k+7*w) t := by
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
    hr c.tr 7 0 (by decide) hd hr0 rt
  have sm := treeSound C (R := s) (by rw [mul_one]; push_cast; exact es)
    hs c.ts 7 6 (by decide) hd hs6 st
  obtain ⟨hx,ht⟩ := pairEq hr0 hs6 er es
  have h := List.all_eq_true.mp (List.all_eq_true.mp all r rm) s sm
  exact pointSound hn hw hn' h9 h5 hp hq hql hl' ep eq en
    (screenSound hw hk lo hi hl hql eq en hx ht hinv (by rw [pow_succ]; have hpow : 0 < 7^c.b := (by positivity); omega) h)



private def rows (V L U : ℕ) (c : Cert) (l : List ℕ) : Bool :=
  l.all fun r => (tips 7 6 c.ts).all fun s => screen V L U (7^(c.b+1)) c.inv r s

private def batch (V L U : ℕ) (c : Cert) (i n : ℕ) : Bool :=
  rows V L U c (((tips 7 0 c.tr).drop i).take n)

private theorem joinBatch {V L U : ℕ} {c : Cert} {i n m : ℕ}
    (h : batch V L U c i n) (k : batch V L U c (i+n) m) :
    batch V L U c i (n+m) := by
  unfold batch rows at *
  rw [List.take_add, List.all_append, List.drop_drop, h, k]
  rfl

private theorem finishBatch {V L U : ℕ} {c : Cert} {n : ℕ}
    (h : batch V L U c 0 n)
    (k : (let P := 7^(c.b+1)
          decide (4*c.inv%P=1) && test V L U P 7 0 c.tr && test V L U P 7 6 c.ts))
    (e : (tips 7 0 c.tr).length ≤ n) : checks V L U c := by
  unfold batch at h
  rw [List.drop_zero, List.take_of_length_le e] at h
  unfold checks
  simp only [Bool.and_eq_true] at k ⊢
  exact ⟨k,h⟩
namespace SevenCodes
private def F := RootTree.fork
private def C := RootTree.cut
private def K := RootTree.keep
private def B := K
private def Qa := C [(12,5,0,0)]
private def Y := C [(11,5,0,0)]
private def Ma := C [(10,5,0,0)]
private def AQ := F B Qa Y Qa Ma Qa Y
private def X := C [(9,4,0,0)]
private def Aa := C [(8,4,0,0)]
private def Oa := C [(7,4,0,0)]
private def ZP := F AQ X Aa X Oa X Aa
private def Z := C [(6,3,0,0)]
private def La := C [(5,3,0,0)]
private def Ta := C [(4,3,0,0)]
private def XV := F Y B Qa Y Qa Ma Qa
private def WV := F Aa X XV Aa X Oa X
private def VV := F ZP Z La Z Ta Z WV
private def Pa := C [(3,2,0,0)]
private def Xa := C [(2,2,0,0)]
private def Bb := C [(1,2,0,0)]
private def BQ := C [(4,2,0,0)]
private def AW := F Y Qa Ma Qa Y B Qa
private def ZV := F AW Aa X Oa X Aa X
private def DW := F Ma Qa Y B Qa Y Qa
private def BW := F X Oa X Aa DW X Aa
private def YV := F ZV BW La Z Ta Z La
private def WE := F VV Pa Xa Pa Bb BQ YV
private def EW := F Qa Y Qa Ma Qa Y B
private def XE := F EW X Aa X Oa X Aa
private def cert14_33 : Cert := ⟨4,4202,WE,(F (F Z La Z Ta Z (F X Aa X AQ Aa X Oa) XE) Xa Pa Bb Pa BQ (F (F Aa X Oa X Aa (F Qa Y B Qa Y Qa Ma) X) La Z Ta Z La (F (F Qa Ma Qa Y B Qa Y) Aa X Oa X Aa X)))⟩
private theorem ok14_33 : checks 16384 67584 69632 cert14_33 := by decide +kernel
private def Ee := C [(12,5,0,0),(1,1,0,0)]
private def Sv := F B Ee Y Qa Ma Qa Y
private def Tv := F Qa Y B Ee Y Qa Ma
private def Yj := C [(8,4,0,0),(1,1,0,0)]
private def cert14_34 : Cert := ⟨4,4202,WE,(F (F Z La Z Ta Z (F X Aa X Sv Aa X Oa) XE) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa Tv X) La Z Ta Z La (F (F Qa Ma Qa Y B Ee Y) Yj X Oa X Aa X)))⟩
private theorem ok14_34 : checks 16384 69632 71680 cert14_34 := by decide +kernel
private def Bc := C [(12,5,0,0),(1,1,2,0)]
private def Eg := C [(8,4,0,0),(1,1,2,0)]
private def Wb := C [(9,4,0,0),(1,1,0,0)]
private def cert14_35 : Cert := ⟨4,4202,(F (F (F (F B Qa Y Qa Ma B Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y B Bc Y Qa Ma B) Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y B Bc) Eg X Oa X Aa X) (F X Oa X Aa (F Ma B Y B Bc Y Qa) X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X Sv Yj X Oa) (F (F Ee Y Qa Ma B Y B) X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa Tv Wb) La Z Ta Z La Z))⟩
private theorem ok14_35 : checks 16384 71680 73728 cert14_35 := by decide +kernel
private def Dc := C [(9,4,0,0),(1,1,2,0)]
private def GW := F Aa X Oa X Aa X Wb
private def Tf := C [(5,3,0,0),(1,1,0,0)]
private def Yh := F GW Tf Z Ta Z La Z
private def cert14_36 : Cert := ⟨4,4202,(F (F (F (F B Bc Y Qa Ma B Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y B Bc Y Qa Ma B) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma B Y B Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma B Y B) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok14_36 : checks 16384 73728 75776 cert14_36 := by decide +kernel
private def Ua := C [(9,5,0,0)]
private def Ng := C [(6,3,0,0),(1,1,2,0)]
private def Ef := C [(3,2,0,0),(1,1,2,0)]
private def Sd := C [(11,5,0,0),(9,4,0,0)]
private def Uv := F Ma B Y B Ua Sd Qa
private def Tg := C [(5,3,0,0),(1,1,2,0)]
private def Ug := C [(6,3,0,0),(1,1,0,0)]
private def Vv := F Ua Sd Qa Ma B Y B
private def Uf := C [(9,4,0,0),(2,1,0,0),(1,1,0,0)]
private def Vg := C [(2,2,0,0),(1,1,0,0)]
private def Ie := C [(8,4,0,0),(1,1,1,1)]
private def Om := C [(5,3,0,0),(2,1,0,0),(1,1,0,0)]
private def cert14_40 : Cert := ⟨4,4202,(F (F (F (F B Ua Y Qa Ma B Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa Uv Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F Vv Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F B Y B Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok14_40 : checks 16384 81920 83968 cert14_40 := by decide +kernel
private def Zb := C [(11,5,0,0),(9,4,0,1)]
private def Li := C [(9,4,0,0),(2,1,2,0),(1,1,2,0)]
private def Mi := C [(8,4,0,0),(1,1,0,1)]
private def cert14_41 : Cert := ⟨4,4202,(F (F (F (F B Ua Zb Qa Ma B Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa Uv Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F Vv Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok14_41 : checks 16384 83968 86016 cert14_41 := by decide +kernel
private def Og := C [(11,5,0,0),(6,3,0,1)]
private def Pd := C [(6,4,0,0)]
private def Gg := C [(8,4,0,0),(6,3,0,1)]
private def Wg := C [(10,5,0,0),(6,3,0,1)]
private def YE := F B Y Wg Ma Y B Ua
private def Ad := C [(6,3,0,0),(9,4,0,0)]
private def Hd := C [(6,4,0,0),(12,5,0,0)]
private def Zf := C [(5,3,0,0),(1,1,0,1)]
private def Ag := C [(2,2,0,0),(1,1,0,1)]
private def ZE := F Y B Ua Zb Hd Ma B
private def Xg := C [(11,5,0,0),(6,3,0,0)]
private def AF := F Ua Xg Y Ma B Y B
private def Hg := C [(8,4,0,0),(6,3,0,0)]
private def Jh := C [(10,5,0,0),(6,3,0,0)]
private def BF := F Y Jh Ma Y B Ua B
private def Vf := C [(2,4,0,0),(12,5,0,0)]
private def Nf := C [(2,3,0,0),(9,4,0,0)]
private def Wf := C [(6,3,0,0),(1,1,1,1)]
private def Xf := C [(3,2,0,0),(1,1,1,1)]
private def cert14_46 : Cert := ⟨4,4202,(F (F (F (F B Ua Og B Ma B Y) Pd Gg X Oa YE Aa) (F Aa X Oa Ad Aa (F B Y B Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa ZE) Tf Z Ta Z La (F AF Pd Hg X Oa BF Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma B Y B Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok14_46 : checks 16384 94208 96256 cert14_46 := by decide +kernel
private def Qj := C [(6,3,0,0),(1,1,0,1)]
private def Rj := C [(3,2,0,0),(6,3,0,0)]
private def Sj := C [(3,4,0,0),(12,5,0,0)]
private def Tj := C [(9,4,0,0),(1,1,0,1)]
private def Yg := C [(3,3,0,0),(9,4,0,0)]
private def Bi := C [(9,4,0,0),(6,3,0,0)]
private def Vh := C [(2,2,0,0),(6,3,0,0)]
private def cert14_47 : Cert := ⟨4,4202,(F (F (F (F B Ua Og Y Ma B Y) Pd Gg X Oa YE Aa) (F Aa Ad Oa Ad Aa (F B Y B Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma B Y B) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa ZE) Tf Z Ta Z La (F AF Pd Hg Bi Oa BF Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma B Y B Ua) Wb Aa Nf Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok14_47 : checks 16384 96256 98304 cert14_47 := by decide +kernel
private def cert15_34 : Cert := ⟨4,4202,WE,(F (F Z La Z Ta Z (F X Aa X Sv Aa X Oa) XE) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa Tv X) La Z Ta Z La (F (F Qa Ma Qa Y B Ee Y) Yj X Oa X Aa X)))⟩
private theorem ok15_34 : checks 32768 139264 143360 cert15_34 := by decide +kernel
private def cert15_35 : Cert := ⟨4,4202,(F (F ZP Z La Z Ta Z (F Aa X (F Y B Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y B Bc) Eg X Oa X Aa X) (F X Oa X Aa (F Ma Qa Y B Bc Y Qa) X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X Sv Yj X Oa) (F (F Ee Y Qa Ma Qa Y B) X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa Tv Wb) La Z Ta Z La Z))⟩
private theorem ok15_35 : checks 32768 143360 147456 cert15_35 := by decide +kernel
private def cert15_36 : Cert := ⟨4,4202,(F (F (F (F B Bc Y Qa Ma B Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y B Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y B Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y B) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok15_36 : checks 32768 147456 151552 cert15_36 := by decide +kernel
private def cert15_40 : Cert := ⟨4,4202,(F (F (F (F B Ua Y Qa Ma B Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa Uv Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F Vv Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F B Y B Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok15_40 : checks 32768 163840 167936 cert15_40 := by decide +kernel
private def cert15_41 : Cert := ⟨4,4202,(F (F (F (F B Ua Zb Qa Ma B Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa Uv Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F Vv Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok15_41 : checks 32768 167936 172032 cert15_41 := by decide +kernel
private def Uk := C [(12,5,0,0),(6,3,0,1)]
private def cert15_46 : Cert := ⟨4,4202,(F (F (F (F B Ua Og Uk Ma B Y) Pd Gg X Oa YE Aa) (F Aa X Oa Ad Aa (F B Y B Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa ZE) Tf Z Ta Z La (F AF Pd Hg X Oa BF Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma B Y B Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok15_46 : checks 32768 188416 192512 cert15_46 := by decide +kernel
private def Ha := C [(12,6,0,0)]
private def Ia := C [(13,6,0,0)]
private def Jd := C [(13,6,0,0),(6,3,0,1)]
private def Sb := C [(13,6,0,0),(9,4,0,1)]
private def Wc := C [(13,6,0,0),(6,3,0,0)]
private def cert15_47 : Cert := ⟨5,88237,(F (F (F (F (F B Ha B B Ia B B) Ua Og Y Ma (F B Ha B B Jd Ia B) Y) Pd Gg X Oa (F (F B B B Ha B B Jd) Y Wg Ma Y (F Ia B B Ha B B Jd) Ua) Aa) (F Aa Ad Oa Ad Aa (F (F B Sb Ia B B Ha B) Y (F Ia B B B Ha B B) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F B B Ha B B Sb Ia) Y (F B Ha B B Ia B B)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F B Ia B B B Ha B) Ua Zb Hd Ma (F B Sb Ia B B Ha B))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F B B Ha B B Wc Ia) Y (F B Ha B B Wc B B)) Pd Hg Bi Oa (F Y Jh Ma Y (F Wc Ia B B Ha B B) Ua (F Ia B B Ha B B Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia B B Ha B B Sb) Y (F B B Ha B B Ia B) Ua) Wb Aa Nf Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok15_47 : checks 32768 192512 196608 cert15_47 := by decide +kernel
private def P := C [(14,6,0,0)]
private def Wv := F B Ha P B Ia B P
private def Xv := F B P B Ha P B Ia
private def cert16_35 : Cert := ⟨5,88237,(F (F (F (F Wv Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y Xv Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y (F B Ia B P B Ha P) Bc) Eg X Oa X Aa X) (F X Oa X Aa (F Ma Qa Y Xv Bc Y Qa) X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X (F (F Ia B P B Ha P B) Ee Y Qa Ma Qa Y) Yj X Oa) (F (F Ee Y Qa Ma Qa Y Wv) X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia B P B Ha P B) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok16_35 : checks 65536 286720 294912 cert16_35 := by decide +kernel
private def cert16_36 : Cert := ⟨5,88237,(F (F (F (F Wv Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y Xv Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y Xv Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y Wv) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok16_36 : checks 65536 294912 303104 cert16_36 := by decide +kernel
private def Tb := C [(14,6,0,0),(9,4,0,1)]
private def Yp := F B Ha Tb B Ia B P
private def Zp := F B Ha B P Sb Ia P
private def Oe := C [(13,6,0,0),(9,4,0,0)]
private def Yv := F Oe Ia P B Ha B P
private def Yd := C [(14,6,0,0),(9,4,0,0)]
private def Zv := F P B Ha B P Oe Ia
private def JW := F P Oe Ia P B Ha B
private def LW := F Ia B P B Ha Yd P
private def IW := F JW Y LW Ua Sd Qa Ma
private def HW := F Ie X Oa X Aa IW Uf
private def DF := F HW Om Z Ta Z La Z
private def cert16_40 : Cert := ⟨5,88237,(F (F (F (F Yp Ua Y Qa Ma Zp Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Yv Y (F B P B Ha Yd B Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma Zv Y (F B Ha Yd B Ia B P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa DF)⟩
private theorem ok16_40 : checks 65536 327680 335872 cert16_40 := by decide +kernel
private def OW := F B P B Ha Yd P Ia
private def NW := F Ma Yv Y OW Ua Sd Qa
private def MW := F X Oa X Aa NW Li Mi
private def EF := F Z MW Tg Z Ta Z La
private def SW := F B Ha Yd P Ia B P
private def RW := F Ua Sd Qa Ma Zv Y SW
private def QW := F RW Uf Ie X Oa X Aa
private def PW := F Ug La Z Ta Z La QW
private def GF := F PW Vg Pa Bb Pa Xa Pa
private def cert16_41 : Cert := ⟨5,88237,(F (F (F (F Yp Ua Zb Qa Ma Zp Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa EF),GF⟩
private theorem ok16_41 : checks 65536 335872 344064 cert16_41 := by decide +kernel
private def Mc := C [(14,6,0,0),(6,3,0,1)]
private def Aw := F B Ha Mc P Ia B P
private def Hn := F P Sb Ia P B Ha B
private def Bw := F Ia B P B Ha Tb B
private def Sc := C [(14,6,0,0),(6,3,0,0)]
private def Dw := F Sc B Ha B P Wc Ia
private def Ew := F Wc Ia Sc P Ha B P
private def Gw := F Ia P B Ha B P Sb
private def Hw := F P B Ha Tb B Ia B
private def cert16_46 : Cert := ⟨5,88237,(F (F (F (F Aw Ua Og Uk Ma (F B Ha B P Jd Ia P) Y) Pd Gg X Oa (F (F B P B Ha Mc P Ia) Y Wg Ma Y (F Ia Mc B Ha B P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Hn Y Bw Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F B Ia B P B Ha Tb) Ua Zb Hd Ma Hn)) Tf Z Ta Z La (F (F Ua Xg Y Ma Dw Y (F B Ha Sc P Ia B P)) Pd Hg X Oa (F Y Jh Ma Y Ew Ua (F B P B Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma Gw Y Hw Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok16_46 : checks 65536 376832 385024 cert16_46 := by decide +kernel
private def cert16_47 : Cert := ⟨5,88237,(F (F (F (F Aw Ua Og Y Ma (F B Ha B P Jd Ia Mc) Y) Pd Gg X Oa (F (F B P B Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha B P Jd) Ua) Aa) (F Aa Ad Oa Ad Aa (F Hn Y Bw Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P B Ha B P Sb Ia) Y Yp) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia B P B Ha Tb) Ua Zb Hd Ma Hn)) Tf Z Ta Z La (F (F Ua Xg Y Ma Dw Y (F B Ha Sc P Wc B P)) Pd Hg Bi Oa (F Y Jh Ma Y Ew Ua (F Ia P B Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma Gw Y Hw Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok16_47 : checks 65536 385024 393216 cert16_47 := by decide +kernel
private def Hb := C [(15,6,0,0)]
private def Vs := F B Ha P Hb Ia B P
private def DQ := F B P B Ha P Hb Ia
private def Iw := F Y DQ Bc Y Qa Ma Qa
private def Jw := F Ma Qa Y DQ Bc Y Qa
private def Lw := F Ia B P B Ha P Hb
private def Mw := F Ee Y Qa Ma Qa Y Vs
private def cert17_35 : Cert := ⟨5,88237,(F (F (F (F Vs Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X Iw Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y (F Hb Ia B P B Ha P) Bc) Eg X Oa X Aa X) (F X Oa X Aa Jw X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X (F Lw Ee Y Qa Ma Qa Y) Yj X Oa) (F Mw X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y Lw Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok17_35 : checks 131072 573440 589824 cert17_35 := by decide +kernel
private def cert17_36 : Cert := ⟨5,88237,(F (F (F (F Vs Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X Iw Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa Jw Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F Mw Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok17_36 : checks 131072 589824 606208 cert17_36 := by decide +kernel
private def cert17_40 : Cert := ⟨5,88237,(F (F (F (F Yp Ua Y Qa Ma Zp Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Yv Y (F B P B Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma Zv Y (F B Ha Yd Hb Ia B P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa DF)⟩
private theorem ok17_40 : checks 131072 655360 671744 cert17_40 := by decide +kernel
private def cert17_41 : Cert := ⟨5,88237,(F (F (F (F Yp Ua Zb Qa Ma Zp Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa EF),GF⟩
private theorem ok17_41 : checks 131072 671744 688128 cert17_41 := by decide +kernel
private def TW := C [(6,5,0,0),(2,1,0,0),(15,6,0,0)]
private def cert17_46 : Cert := ⟨5,88237,(F (F (F (F Aw Ua Og Uk Ma (F B Ha B P Jd Ia P) Y) Pd Gg X Oa (F (F B P B Ha Mc P Ia) Y Wg Ma Y (F Ia Mc B Ha B P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Hn Y Bw Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F TW Ia B P B Ha Tb) Ua Zb Hd Ma Hn)) Tf Z Ta Z La (F (F Ua Xg Y Ma Dw Y (F B Ha Sc P Ia B P)) Pd Hg X Oa (F Y Jh Ma Y Ew Ua (F B P B Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma Gw Y Hw Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok17_46 : checks 131072 753664 770048 cert17_46 := by decide +kernel
private def cert17_47 : Cert := ⟨5,88237,(F (F (F (F Aw Ua Og Y Ma (F B Ha B P Jd Ia Mc) Y) Pd Gg X Oa (F (F B P B Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha B P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Hn Y Bw Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P B Ha B P Sb Ia) Y Yp) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia B P B Ha Tb) Ua Zb Hd Ma Hn)) Tf Z Ta Z La (F (F Ua Xg Y Ma Dw Y (F B Ha Sc P Wc B P)) Pd Hg Bi Oa (F Y Jh Ma Y Ew Ua (F Ia P B Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma Gw Y Hw Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok17_47 : checks 131072 770048 786432 cert17_47 := by decide +kernel
private def cert18_35 : Cert := ⟨5,88237,(F (F (F (F Vs Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X Iw Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y (F Hb Ia B P B Ha P) Bc) Eg X Oa X Aa X) (F X Oa X Aa Jw X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X (F Lw Ee Y Qa Ma Qa Y) Yj X Oa) (F Mw X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y Lw Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok18_35 : checks 262144 1146880 1179648 cert18_35 := by decide +kernel
private def cert18_36 : Cert := ⟨5,88237,(F (F (F (F Vs Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X Iw Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa Jw Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F Mw Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok18_36 : checks 262144 1179648 1212416 cert18_36 := by decide +kernel
private def cert18_40 : Cert := ⟨5,88237,(F (F (F (F (F B Ha Tb Hb Ia B P) Ua Y Qa Ma Zp Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Yv Y (F B P B Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma Zv Y (F B Ha Yd Hb Ia B P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa DF)⟩
private theorem ok18_40 : checks 262144 1310720 1343488 cert18_40 := by decide +kernel
private def cert18_41 : Cert := ⟨5,88237,(F (F (F (F (F B Ha Tb Hb Ia B P) Ua Zb Qa Ma Zp Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa EF),GF⟩
private theorem ok18_41 : checks 262144 1343488 1376256 cert18_41 := by decide +kernel
private def W := C [(15,7,0,0)]
private def Rb := C [(16,7,0,0),(6,3,0,1)]
private def S := C [(16,7,0,0)]
private def Aq := F S B B W B B Rb
private def Gb := C [(16,7,0,0),(9,4,0,1)]
private def Nw := F W B B Gb S B B
private def Ow := F S B B B W B B
private def Bq := F B W B B Gb S B
private def Pw := F B S B B B W B
private def Ig := C [(6,5,0,0),(15,6,0,0)]
private def Ic := C [(16,7,0,0),(6,3,0,0)]
private def Dq := F B B W B B Ic S
private def HF := F B B S B B B W
private def Wh := C [(2,5,0,0),(15,6,0,0)]
private def cert18_46 : Cert := ⟨6,205886,(F (F (F (F (F (F B W B B Rb S B) Ha Mc P Ia Aq P) Ua Og Uk Ma (F Aq Ha (F W B B Rb S B B) P Jd Ia P) Y) Pd Gg X Oa (F (F (F B B Rb S B B W) P Aq Ha Mc P Ia) Y Wg Ma Y (F Ia Mc (F B Rb S B B W B) Ha (F B B W B B Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P Nw Ha Ow) Y (F Ia Bq P Pw Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia Nw P Ow Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F B B Gb S B B W) Ha (F B B B W B B S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc Dq Ha (F B B Ic S B B W) P Wc Ia) Y (F (F W B B Ic S B B) Ha Sc P Ia Dq P)) Pd Hg X Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F B W B B Ic S B) P) Ua (F (F B Ic S B B W B) P Dq Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P Bq Ha Pw P Sb) Y (F P HF Ha Tb Wh Ia Bq) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok18_46 : checks 262144 1507328 1540096 cert18_46 := by decide +kernel
private def Vk := C [(3,5,0,0),(15,6,0,0)]
private def cert18_47 : Cert := ⟨6,205886,(F (F (F (F (F (F B W B B Rb S B) Ha Mc P Ia Aq P) Ua Og Y Ma (F Aq Ha (F W B B Rb S B B) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F B B Rb S B B W) P Aq Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F B B W B B Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P Nw Ha Ow) Y (F Ia Bq P Pw Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F B B W B B Gb S) Ha HF P Sb Ia) Y (F (F W B B S B B B) Ha Tb Vk Ia (F B B W B B Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia Nw P Ow Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F B B Gb S B B W) Ha (F B B B W B B S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc Dq Ha (F B B Ic S B B W) P Wc Ia) Y (F (F W B B Ic S B B) Ha Sc P Wc Dq P)) Pd Hg Bi Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F B W B B Ic S B) P) Ua (F Ia P Dq Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P Bq Ha Pw P Sb) Y (F P HF Ha Tb Wh Ia Bq) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b18_47_0 : batch 262144 1540096 1572864 cert18_47 0 57 := by decide +kernel
private theorem b18_47_57 : batch 262144 1540096 1572864 cert18_47 57 57 := by decide +kernel
private theorem ok18_47 : checks 262144 1540096 1572864 cert18_47 := finishBatch (joinBatch b18_47_0 b18_47_57) (by decide +kernel) (by decide +kernel)
private def G := C [(17,7,0,0)]
private def IF := F B W G B S B G
private def Ws := F S G B W B G S
private def Qw := F S S G B W B G
private def Gq := F G B W B G S S
private def EQ := F G G S B G B W
private def VW := F Hb Ia Gq P EQ Ha P
private def UW := F Y Qa Ma Qa Y VW Bc
private def JF := F UW Eg X Oa X Aa X
private def GQ := F W G G S B G B
private def ZW := F Ia Ws P GQ Ha P Hb
private def YW := F ZW Ee Y Qa Ma Qa Y
private def XW := F X Aa X YW Yj X Oa
private def BX := F GQ Ha P Hb Ia Gq P
private def HQ := F Ee Y Qa Ma Qa Y BX
private def AX := F HQ X Aa X Oa X Aa
private def WW := F Z La Z Ta Z XW AX
private def IX := F B W B G S S G
private def JX := F G S B G B W G
private def HX := F Ia IX P JX Ha P Hb
private def GX := F Qa Y HX Ee Y Qa Ma
private def EX := F Aa X Oa X Aa GX Wb
private def DX := F EX La Z Ta Z La Z
private def LF := F WW Xa Pa Bb Pa Xa DX
private def cert19_35 : Cert := ⟨6,205886,(F (F (F (F (F IF Ha P Hb Ia Ws P) Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F Qw P IF Ha P Hb Ia) Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F JF (F X Oa X Aa (F Ma Qa Y (F Gq P (F G B S B G B W) Ha P Hb Ia) Bc Y Qa) X Aa) La Z Ta Z La)),LF⟩
private theorem ok19_35 : checks 524288 2293760 2359296 cert19_35 := by decide +kernel
private def IQ := F B W G G S B G
private def OX := F IQ Ha P Hb Ia Ws P
private def NX := F OX Bc Y Qa Ma Qa Y
private def MX := F NX X Aa X Oa X Aa
private def RX := F Qw P IQ Ha P Hb Ia
private def QX := F Y RX Bc Y Qa Ma Qa
private def PX := F Aa X QX Eg X Oa X
private def LX := F MX Z La Z Ta Z PX
private def VX := F Gq P EQ Ha P Hb Ia
private def UX := F Ma Qa Y VX Bc Y Qa
private def TX := F X Oa X Aa UX Dc Aa
private def SX := F Z TX La Z Ta Z La
private def MF := F LX Pa Xa Pa Bb Pa SX
private def XX := F HQ Wb Aa X Oa X Aa
private def WX := F Z La Z Ta Z La XX
private def NF := F WX Xa Pa Bb Pa Xa Yh
private def cert19_36 : Cert := ⟨6,205886,MF,NF⟩
private theorem ok19_36 : checks 524288 2359296 2424832 cert19_36 := by decide +kernel
private def Eb := C [(17,7,0,0),(9,4,0,1)]
private def BY := F B W Eb G S B G
private def LQ := F S G B W B G Gb
private def JQ := F BY Ha Tb Hb Ia LQ P
private def Rw := F W Eb G S B G B
private def DY := F LQ Ha Rw P Sb Ia P
private def AY := F JQ Ua Y Qa Ma DY Y
private def ZX := F AY Dc Aa X Oa X Aa
private def YX := F ZX Ng La Z Ta Z La
private def Zd := C [(16,7,0,0),(9,4,0,0)]
private def MQ := F B W B G Zd S G
private def Nc := C [(17,7,0,0),(9,4,0,0)]
private def PF := F G S B G B W Nc
private def IY := F Oe Ia P MQ Ha PF P
private def Sw := F G B W B G Zd S
private def QF := F Nc G S B G B W
private def JY := F Sw P QF Ha Yd Hb Ia
private def HY := F Ma IY Y JY Ua Sd Qa
private def GY := F X Oa X Aa HY Dc Aa
private def EY := F Z GY Tg Z Ta Z La
private def OF := F YX Ef Xa Pa Bb Pa EY
private def NQ := F G G W B G Zd S
private def OY := F P NQ Ha QF P Oe Ia
private def OQ := F W Nc G S B G B
private def PY := F OQ Ha Yd Hb Ia Sw P
private def NY := F Ua Sd Qa Ma OY Y PY
private def MY := F NY Uf Aa X Oa X Aa
private def LY := F Ug La Z Ta Z La MY
private def UY := F W B G Zd S G G
private def VY := F S B G B W Nc G
private def TY := F P Oe Ia P UY Ha VY
private def WY := F Ia MQ P PF Ha Yd P
private def SY := F TY Y WY Ua Sd Qa Ma
private def RY := F Ie X Oa X Aa SY Uf
private def QY := F RY Om Z Ta Z La Z
private def RF := F LY Vg Pa Bb Pa Xa QY
private def cert19_40 : Cert := ⟨6,205886,OF,RF⟩
private theorem ok19_40 : checks 524288 2621440 2686976 cert19_40 := by decide +kernel
private def BZ := F S G G W B G Gb
private def AZ := F BZ Ha Rw P Sb Ia P
private def ZY := F JQ Ua Zb Qa Ma AZ Y
private def YY := F ZY Dc Aa X Oa X Aa
private def XY := F YY Ng La Z Ta Z La
private def IZ := F G W B G Zd S G
private def HZ := F Oe Ia P IZ Ha PF P
private def JZ := F Sw P QF Ha Yd P Ia
private def GZ := F Ma HZ Y JZ Ua Sd Qa
private def EZ := F X Oa X Aa GZ Li Mi
private def DZ := F Z EZ Tg Z Ta Z La
private def SF := F XY Ef Xa Pa Bb Pa DZ
private def PZ := F Nc G S S G B W
private def OZ := F P NQ Ha PZ P Oe Ia
private def QZ := F OQ Ha Yd P Ia Sw P
private def NZ := F Ua Sd Qa Ma OZ Y QZ
private def MZ := F NZ Uf Ie X Oa X Aa
private def LZ := F Ug La Z Ta Z La MZ
private def TF := F LZ Vg Pa Bb Pa Xa Pa
private def cert19_41 : Cert := ⟨6,205886,SF,TF⟩
private theorem ok19_41 : checks 524288 2686976 2752512 cert19_41 := by decide +kernel
private def Ub := C [(17,7,0,0),(6,3,0,1)]
private def RZ := F B W Ub G Rb S G
private def Xs := F S Ub G W B G Rb
private def Tw := F RZ Ha Mc P Ia Xs P
private def Uw := F W Ub G Rb S G B
private def Vw := F B G Rb S Ub G W
private def Ww := F S G B W Ub G Rb
private def Xw := F G B W Ub G Rb S
private def Ys := F W B G Gb S G B
private def Zs := F S B G B W Eb G
private def Yw := F P Sb Ia P Ys Ha Zs
private def Ax := F B W B G Gb S G
private def At := F G S B G B W Eb
private def Zw := F Ia Ax P At Ha Tb Ig
private def Bx := F B G B W Eb G S
private def Vc := C [(17,7,0,0),(6,3,0,0)]
private def Bt := F Vc G W B G Ic S
private def SZ := F Vc G Ic S G B W
private def Dx := F Sc Bt Ha SZ P Wc Ia
private def Ex := F W Vc G Ic S G B
private def Gx := F G B W Vc G Ic S
private def UF := F Eb G S B G B W
private def Hx := F P UF Ha Tb Wh Ia Ax
private def cert19_46 : Cert := ⟨6,205886,(F (F (F (F Tw Ua Og Uk Ma (F Xs Ha Uw P Jd Ia P) Y) Pd Gg X Oa (F (F Vw P Ww Ha Mc P Ia) Y Wg Ma Y (F Ia Mc (F G Rb S Ub G W B) Ha Xw P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Yw Y Zw Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia Ys P Zs Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F B G Gb S G B W) Ha Bx))) Tf Z Ta Z La (F (F Ua Xg Y Ma Dx Y (F Ex Ha Sc P Ia Bt P)) Pd Hg X Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F B W Vc G Ic S G) P) Ua (F (F G Ic S Vc G W B) P Gx Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P Ax Ha At P Sb) Y Hx Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok19_46 : checks 524288 3014656 3080192 cert19_46 := by decide +kernel
private def Ix := F G B W B G Gb S
private def TZ := F G W Vc G Ic S G
private def Uj := F Wc Ia Sc P Ha TZ P
private def cert19_47 : Cert := ⟨6,205886,(F (F (F (F Tw Ua Og Y Ma (F Xs Ha Uw P Jd Ia Mc) Y) Pd Gg X Oa (F (F Vw P Ww Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha Xw P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Yw Y Zw Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P Ix Ha UF P Sb Ia) Y (F Rw Ha Tb Vk Ia Ix P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia Ys P Zs Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F B G Gb S G G W) Ha Bx))) Tf Z Ta Z La (F (F Ua Xg Y Ma Dx Y (F Ex Ha Sc P Wc Bt P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P Gx Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W B G Gb S G) Ha At P Sb) Y Hx Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok19_47 : checks 524288 3080192 3145728 cert19_47 := by decide +kernel
private def Yi := C [(18,7,0,0)]
private def VF := F B W G Yi S B G
private def cert20_35 : Cert := ⟨6,205886,(F (F (F (F (F IF Ha P Hb Ia Ws P) Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F Qw P VF Ha P Hb Ia) Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F JF (F X Oa X Aa (F Ma Qa Y (F Gq P (F G Yi S B G B W) Ha P Hb Ia) Bc Y Qa) X Aa) La Z Ta Z La)),LF⟩
private theorem ok20_35 : checks 1048576 4587520 4718592 cert20_35 := by decide +kernel
private def cert20_36 : Cert := ⟨6,205886,MF,NF⟩
private theorem ok20_36 : checks 1048576 4718592 4849664 cert20_36 := by decide +kernel
private def cert20_40 : Cert := ⟨6,205886,OF,RF⟩
private theorem ok20_40 : checks 1048576 5242880 5373952 cert20_40 := by decide +kernel
private def cert20_41 : Cert := ⟨6,205886,SF,TF⟩
private theorem ok20_41 : checks 1048576 5373952 5505024 cert20_41 := by decide +kernel
private def cert20_46 : Cert := ⟨6,205886,(F (F (F (F Tw Ua Og Uk Ma (F Xs Ha Uw P Jd Ia P) Y) Pd Gg X Oa (F (F Vw P Ww Ha Mc P Ia) Y Wg Ma Y (F Ia Mc (F G Rb S Ub G W B) Ha Xw P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Yw Y Zw Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia Ys P Zs Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F B G Gb S G B W) Ha Bx))) Tf Z Ta Z La (F (F Ua Xg Y Ma Dx Y (F Ex Ha Sc P Ia Bt P)) Pd Hg X Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F B W Vc G Ic S G) P) Ua (F (F G Ic S Vc G W B) P Gx Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P Ax Ha At P Sb) Y Hx Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok20_46 : checks 1048576 6029312 6160384 cert20_46 := by decide +kernel
private def cert20_47 : Cert := ⟨6,205886,(F (F (F (F Tw Ua Og Y Ma (F Xs Ha Uw P Jd Ia Mc) Y) Pd Gg X Oa (F (F Vw P Ww Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha Xw P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F Yw Y Zw Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P Ix Ha UF P Sb Ia) Y (F Rw Ha Tb Vk Ia Ix P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia Ys P Zs Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F B G Gb S G G W) Ha Bx))) Tf Z Ta Z La (F (F Ua Xg Y Ma Dx Y (F Ex Ha Sc P Wc Bt P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P Gx Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W B G Gb S G) Ha At P Sb) Y Hx Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok20_47 : checks 1048576 6160384 6291456 cert20_47 := by decide +kernel
private def cert21_35 : Cert := ⟨6,205886,(F (F (F (F (F VF Ha P Hb Ia Ws P) Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F Qw P VF Ha P Hb Ia) Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F JF (F X Oa X Aa (F Ma Qa Y (F Gq P (F G Yi S B G B W) Ha P Hb Ia) Bc Y Qa) X Aa) La Z Ta Z La)),LF⟩
private theorem ok21_35 : checks 2097152 9175040 9437184 cert21_35 := by decide +kernel
private def cert21_36 : Cert := ⟨6,205886,MF,NF⟩
private theorem ok21_36 : checks 2097152 9437184 9699328 cert21_36 := by decide +kernel
private def cert21_40 : Cert := ⟨6,205886,OF,RF⟩
private theorem ok21_40 : checks 2097152 10485760 10747904 cert21_40 := by decide +kernel
private def cert21_41 : Cert := ⟨6,205886,SF,TF⟩
private theorem ok21_41 : checks 2097152 10747904 11010048 cert21_41 := by decide +kernel
private def N := C [(18,8,0,0)]
private def Hc := C [(19,8,0,0),(6,3,0,1)]
private def H := C [(19,8,0,0)]
private def Jx := F B N B B Hc H B
private def Lx := F B B N B B Hc H
private def WF := F H B B N B B Hc
private def Mx := F N B B H H B B
private def Ya := C [(19,8,0,0),(9,4,0,1)]
private def Dt := F Ya H B B N B B
private def Nx := F H B B N B B Ya
private def Hq := F B H H B B N B
private def Px := F B B N B B Ya H
private def PQ := F H H B B N B B
private def Ox := F Px W PQ G Gb S G
private def Qx := F N B B Ya H B B
private def Rx := F B B N B B H H
private def Sx := F B N B B Ya H B
private def XF := F H B B N B B H
private def YF := F B B H H B B N
private def Rd := C [(19,8,0,0),(6,3,0,0)]
private def ZF := F B N B B Rd H B
private def AG := F H B B N B B Rd
private def cert21_46 : Cert := ⟨7,4323601,(F (F (F (F (F (F Jx W Ub G Rb S G) Ha Mc P Ia (F S Ub G W Lx G Rb) P) Ua Og Uk Ma (F (F S Ub G W (F B Hc H B B N B) G Rb) Ha (F W Ub G Rb S G WF) P Jd Ia P) Y) Pd Gg X Oa (F (F (F Jx G Rb S Ub G W) P (F S G (F B B Hc H B B N) W Ub G Rb) Ha Mc P Ia) Y Wg Ma Y (F Ia Mc (F G Rb S Ub G W WF) Ha (F G Lx W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W Mx G Gb S G Dt) Ha (F S Nx G Hq W Eb G)) Y (F Ia Ox P (F G S Qx G Rx W Eb) Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia (F W Hq G Gb S G Px) P (F S Sx G XF W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F B N B B H H B) G Gb S G (F B Ya H B B N B) W) Ha (F Dt G YF W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F B B Rd H B B N) G Ic S) Ha (F Vc G Ic S G (F Rd H B B N B B) W) P Wc Ia) Y (F (F W Vc G Ic S G ZF) Ha Sc P Ia (F Vc G W AG G Ic S) P)) Pd Hg X Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F AG W Vc G Ic S G) P) Ua (F (F G Ic S Vc G W ZF) P (F G (F N B B Rd H B B) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P (F (F B Ya H B B N B) W Mx G Gb S G) Ha (F G S Nx G Hq W Eb) P Sb) Y (F P (F Eb G S Qx G Rx W) Ha Tb Wh Ia Ox) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b21_46_0 : batch 2097152 12058624 12320768 cert21_46 0 48 := by decide +kernel
private theorem b21_46_48 : batch 2097152 12058624 12320768 cert21_46 48 48 := by decide +kernel
private theorem ok21_46 : checks 2097152 12058624 12320768 cert21_46 := finishBatch (joinBatch b21_46_0 b21_46_48) (by decide +kernel) (by decide +kernel)
private def cert21_47 : Cert := ⟨7,4323601,(F (F (F (F (F (F Jx W Ub G Rb S G) Ha Mc P Ia (F S Ub G W Lx G Rb) P) Ua Og Y Ma (F (F S Ub G W (F B Hc H B B N B) G Rb) Ha (F W Ub G Rb S G WF) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F Jx G Rb S Ub G W) P (F S G (F B B Hc H B B N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F G Lx W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W Mx G Gb S G Dt) Ha (F S Nx G Hq W Eb G)) Y (F Ia Ox P (F G S Qx G Rx W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F G Dt W YF G Gb S) Ha (F Eb G S Px G PQ W) P Sb Ia) Y (F (F W Eb G S (F B B Ya H B B N) G (F B N B B H H B)) Ha Tb Vk Ia (F G Sx W XF G Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W Hq G Gb S G Px) P (F S Sx G XF W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F Sx G Gb S G G W) Ha (F Dt G YF W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F B B Rd H B B N) G Ic S) Ha (F Vc G Ic S G (F Rd H B B N B B) W) P Wc Ia) Y (F (F W Vc G Ic S G ZF) Ha Sc P Wc (F Vc G W AG G Ic S) P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N B B Rd H B B) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W Mx G Gb S G) Ha (F G S Nx G Hq W Eb) P Sb) Y (F P (F Eb G S Qx G Rx W) Ha Tb Wh Ia Ox) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok21_47 : checks 2097152 12320768 12582912 cert21_47 := by decide +kernel
private def A := C [(20,8,0,0)]
private def Pm := F B N A A H B A
private def DG := F A H H A B N B
private def YZ := F Pm W G Yi S DG G
private def A10 := F N B A H H A B
private def Tx := F A B N A A H B
private def ZZ := F S G A10 W Tx G S
private def XZ := F YZ Ha P Hb Ia ZZ P
private def WZ := F XZ Qa Y Qa Ma Qa Y
private def VZ := F WZ X Aa X Oa X Aa
private def Tc := C [(19,8,0,0),(12,5,0,0)]
private def H10 := F A Tc H A B N B
private def I10 := F N A A H B A B
private def G10 := F S S G H10 W I10 G
private def Et := F A A H B A B N
private def L10 := F H A B N B A H
private def J10 := F Et W G Yi S L10 G
private def E10 := F G10 P J10 Ha P Hb Ia
private def D10 := F Y E10 Bc Y Qa Ma Qa
private def B10 := F Aa X D10 Aa X Oa X
private def UZ := F VZ Z La Z Ta Z B10
private def Yo := F B A Tc H A A N
private def Xd := C [(20,8,0,0),(12,5,0,0)]
private def R10 := F B N Xd A H B A
private def Q10 := F G Yo W R10 G S S
private def QQ := F Tc H A B N B A
private def S10 := F G G S QQ G Et W
private def P10 := F Hb Ia Q10 P S10 Ha P
private def O10 := F Y Qa Ma Qa Y P10 Bc
private def N10 := F O10 Eg X Oa X Aa X
private def SQ := F A N B A Tc H A
private def W10 := F B A B N A A H
private def RQ := F G SQ W W10 G S S
private def TQ := F B A H H A B N
private def X10 := F G Yi S TQ G Pm W
private def V10 := F RQ P X10 Ha P Hb Ia
private def U10 := F Ma Qa Y V10 Bc Y Qa
private def T10 := F X Oa X Aa U10 X Aa
private def M10 := F N10 T10 La Z Ta Z La
private def BG := F UZ Pa Xa Pa Bb Pa M10
private def EG := F B N Xd A H H A
private def GG := F W G G S QQ G Et
private def A11 := F W G G S TQ G Pm
private def Z10 := F A11 Ha P Hb Ia RQ P
private def Y10 := F Ee Y Qa Ma Qa Y Z10
private def HG := F Y10 X Aa X Oa X Aa
private def IG := F H H A B N Xd A
private def B11 := F N B A Tc H A A
private def JG := F G S B11 G Tx W G
private def cert22_35 : Cert := ⟨7,4323601,BG,(F (F Z La Z Ta Z (F X Aa X (F (F Ia (F S G Yo W EG G S) P GG Ha P Hb) Ee Y Qa Ma Qa Y) Yj X Oa) HG) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia (F (F A A N B A Tc H) W IG G S S G) P JG Ha P Hb) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok22_35 : checks 4194304 18350080 18874368 cert22_35 := by decide +kernel
private def Ti := C [(19,8,0,0),(12,5,0,1)]
private def D11 := F H A B N Xd A H
private def Ux := F G SQ W D11 G S S
private def cert22_36 : Cert := ⟨7,4323601,(F (F (F (F (F (F Pm W G G S DG G) Ha P Hb Ia (F S G (F N B A Ti H A A) W Tx G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G (F A Tc H A A N B) W (F N Xd A H H A B) G) P (F Et W G G S (F H A B N B A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F Ux P (F G G S Yo G Pm W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S Yo G Pm) Ha P Hb Ia Ux P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok22_36 : checks 4194304 18874368 19398656 cert22_36 := by decide +kernel
private def Va := C [(20,8,0,0),(9,4,0,1)]
private def UQ := F B N Va A H H A
private def G11 := F A Ya H A A N B
private def E11 := F UQ W Eb G S G11 G
private def I11 := F N B A Ya H A A
private def J11 := F A B N Va A H H
private def H11 := F S G I11 W J11 G Gb
private def Vx := F E11 Ha Tb Hb Ia H11 P
private def Zo := F A H H A B N Va
private def L11 := F A N B A Ya H A
private def VQ := F H A B N Va A H
private def Wx := F W Eb G S L11 G VQ
private def Rc := C [(19,8,0,0),(9,4,0,0)]
private def Nb := C [(20,8,0,0),(9,4,0,0)]
private def Xx := F Nb A H H A B N
private def Yx := F A A N B A Rc H
private def Sl := F H H A B N Nb A
private def M11 := F A N B A Rc H A
private def WQ := F H A B N Nb A H
private def Zx := F G M11 W WQ G Zd S
private def XQ := F B A Rc H A A N
private def YQ := F B N Nb A H H A
private def Ay := F Nc G S XQ G YQ W
private def By := F W Nc G S XQ G YQ
private def N11 := F N Nb A Rc H A A
private def Gt := F W N11 G Zd S G G
private def Dy := F Nb A N B A Rc H
private def cert22_40 : Cert := ⟨7,4323601,(F (F (F (F Vx Ua Y Qa Ma (F (F S G (F H A A N B A Ya) W Zo G Gb) Ha Wx P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P (F (F Rc H Nb A N B A) W Xx G Zd S G) Ha (F G S Yx G Sl W Nc) P) Y (F Zx P Ay Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P (F G G W Xx G Zd S) Ha (F Nc G S Yx G Sl W) P Oe Ia) Y (F By Ha Yd Hb Ia Zx P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F (F P Oe Ia P Gt Ha (F S (F H Nb A N B A Rc) G (F A H H A B N Nb) W Nc G)) Y (F Ia (F Dy W Sl G Zd S G) P (F G S (F N B A Rc H A A) G (F A B N Nb A H H) W Nc) Ha Yd P) Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok22_40 : checks 4194304 20971520 21495808 cert22_40 := by decide +kernel
private def ZQ := F Nb A Rc H A A N
private def Gj := F G W ZQ G Zd S G
private def O11 := F A N B A Rc H Nb
private def Ey := F G O11 W WQ G Zd S
private def Zj := F G G W ZQ G Zd S
private def cert22_41 : Cert := ⟨7,4323601,(F (F (F (F Vx Ua Zb Qa Ma (F (F S G G W Zo G Gb) Ha Wx P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Dy G Sl W Nc) P) Y (F Ey P Ay Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G Sl W) P Oe Ia) Y (F By Ha Yd P Ia Ey P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok22_41 : checks 4194304 21495808 22020096 cert22_41 := by decide +kernel
private def Uc := C [(20,8,0,0),(6,3,0,1)]
private def AR := F B N Uc A Hc H A
private def P11 := F AR W Ub G Rb S G
private def BR := F A B N Uc A Hc H
private def Q11 := F S Ub G W BR G Rb
private def LG := F P11 Ha Mc P Ia Q11 P
private def R11 := F A Hc H A B N Uc
private def Gy := F S Ub G W R11 G Rb
private def NG := F H A B N Uc A Hc
private def MG := F W Ub G Rb S G NG
private def Hy := F AR G Rb S Ub G W
private def S11 := F Uc A Hc H A B N
private def OG := F S G S11 W Ub G Rb
private def Iy := F G BR W Ub G Rb S
private def Xh := C [(6,4,0,0),(20,8,0,0)]
private def PG := F N Va Xh H H A B
private def Jy := F Ya H A Xh N B A
private def DR := F H A Xh N B A Ya
private def T11 := F Xh H H A B N Va
private def QG := F S DR G T11 W Eb G
private def Ui := C [(6,5,0,0),(20,8,0,0)]
private def Ly := F A Ui N B A Ya H
private def U11 := F H H A B N Va Ui
private def RG := F Ly W U11 G Gb S G
private def Rg := C [(6,6,0,0),(20,8,0,0)]
private def V11 := F N B A Ya H A Rg
private def TG := C [(6,7,0,0),(20,8,0,0)]
private def ER := F A B N Va TG H H
private def SG := F G S V11 G ER W Eb
private def UG := F Ui H H A B N Va
private def GR := F Rg N B A Ya H A
private def W11 := F H A B N Va TG H
private def VG := F S GR G W11 W Eb G
private def WG := F Va Xh H H A B N
private def Td := C [(20,8,0,0),(6,3,0,0)]
private def X11 := F Rd H A B N Td A
private def My := F Vc G Ic S G X11 W
private def YG := F B N Td A Rd H A
private def XG := F W Vc G Ic S G YG
private def ZG := F H A B N Td A Rd
private def Ny := F Vc G W ZG G Ic S
private def Y11 := F N Td A Rd H A B
private def Oy := F G Y11 W Vc G Ic S
private def Qi := C [(2,4,0,0),(20,8,0,0)]
private def AH := F N Va Qi H H A B
private def HR := F H A Qi N B A Ya
private def Z11 := F Qi H H A B N Va
private def BH := F G S HR G Z11 W Eb
private def Vi := C [(2,6,0,0),(20,8,0,0)]
private def A12 := F N B A Ya H A Vi
private def JR := C [(2,7,0,0),(20,8,0,0)]
private def IR := F A B N Va JR H H
private def DH := F Eb G S A12 G IR W
private def Ak := C [(2,5,0,0),(20,8,0,0)]
private def LR := F A Ak N B A Ya H
private def B12 := F H H A B N Va Ak
private def EH := F LR W B12 G Gb S G
private def cert22_46 : Cert := ⟨7,4323601,(F (F (F (F LG Ua Og Uk Ma (F Gy Ha MG P Jd Ia P) Y) Pd Gg X Oa (F (F Hy P OG Ha Mc P Ia) Y Wg Ma Y (F Ia Mc (F G Rb S Ub G W NG) Ha Iy P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W PG G Gb S G Jy) Ha QG) Y (F Ia RG P SG Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia (F W UG G Gb S G Ly) P VG Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F B N Va Xh H H A) G Gb S G (F A Ya H Va Xh N B) W) Ha (F Jy G WG W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H A B N) G Ic S) Ha My P Wc Ia) Y (F XG Ha Sc P Ia Ny P)) Pd Hg X Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F ZG W Vc G Ic S G) P) Ua (F (F G Ic S Vc G W YG) P Oy Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P (F (F A Ya H A Qi N B) W AH G Gb S G) Ha BH P Sb) Y (F P DH Ha Tb Wh Ia EH) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok22_46 : checks 4194304 24117248 24641536 cert22_46 := by decide +kernel
private def Py := F Ya H Va Xh N B A
private def Zi := C [(3,4,0,0),(20,8,0,0)]
private def Ap := C [(3,6,0,0),(20,8,0,0)]
private def GH := C [(3,7,0,0),(20,8,0,0)]
private def Tl := C [(3,5,0,0),(20,8,0,0)]
private def HH := C [(6,4,0,0),(20,8,0,1)]
private def cert22_47 : Cert := ⟨7,4323601,(F (F (F (F (F (F (F B N Uc B Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A B N Uc B Hc H) G Rb) P) Ua Og Y Ma (F Gy Ha (F W Ub G Rb S G (F H A B N Uc B Hc)) P Jd Ia Mc) Y) Pd Gg X Oa (F (F Hy P (F S G (F Uc B Hc H A B N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha Iy P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W PG G Gb S G Py) Ha QG) Y (F Ia RG P (F G S (F N B Rg Ya H A Rg) G ER W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F G (F Ya H A Zi N B A) W (F Va Zi H H A B N) G Gb S) Ha (F Eb G S (F A Zi N B Zi Ya H) G (F H H A B N Va Zi) W) P Sb Ia) Y (F (F W Eb G S (F B Ap Ya H A Ap N) G (F B N Va GH H H A)) Ha Tb Vk Ia (F G (F Tl N B Tl Ya H A) W (F H A B N Va Tl H) G Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W UG G Gb S G (F Va Ui N B A Ya H)) P VG Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F HH N Va Xh Ya H A) G Gb S G G W) Ha (F Py G WG W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H Td B N) G Ic S) Ha My P Wc Ia) Y (F (F W Vc G Ic S G (F B N Td B Rd H A)) Ha Sc P Wc Ny P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P Oy Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W AH G Gb S G) Ha BH P Sb) Y (F P (F Eb G S (F N B Vi Ya H A Vi) G IR W) Ha Tb Wh Ia EH) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok22_47 : checks 4194304 24641536 25165824 cert22_47 := by decide +kernel
private def Il := C [(19,7,0,0),(12,5,0,0)]
private def cert23_35 : Cert := ⟨7,4323601,BG,(F (F Z La Z Ta Z (F X Aa X (F (F Ia (F S G Yo W EG G S) P GG Ha P Hb) Ee Y Qa Ma Qa Y) Yj X Oa) HG) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia (F Il W IG G S S G) P JG Ha P Hb) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok23_35 : checks 8388608 36700160 37748736 cert23_35 := by decide +kernel
private def cert23_36 : Cert := ⟨7,4323601,(F (F (F (F (F (F Pm W G G S DG G) Ha P Hb Ia (F S G (F N B A Ti H A A) W Tx G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G (F A Tc H A A N B) W (F N Xd A H H A B) G) P (F Et W G G S (F H A B N B A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F Ux P (F G G S Yo G Pm W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S Yo G Pm) Ha P Hb Ia Ux P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok23_36 : checks 8388608 37748736 38797312 cert23_36 := by decide +kernel
private def cert23_40 : Cert := ⟨7,4323601,(F (F (F (F Vx Ua Y Qa Ma (F (F S G (F H A A N B A Ya) W Zo G Gb) Ha Wx P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P (F (F Rc H Nb A N B A) W Xx G Zd S G) Ha (F G S Yx G Sl W Nc) P) Y (F Zx P Ay Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P (F G G W Xx G Zd S) Ha (F Nc G S Yx G Sl W) P Oe Ia) Y (F By Ha Yd Hb Ia Zx P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F (F P Oe Ia P Gt Ha (F S (F H Nb A N B A Rc) G (F A H H A B N Nb) W Nc G)) Y (F Ia (F Dy W Sl G Zd S G) P (F G S (F N B A Rc H A A) G (F A B N Nb A H H) W Nc) Ha Yd P) Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok23_40 : checks 8388608 41943040 42991616 cert23_40 := by decide +kernel
private def cert23_41 : Cert := ⟨7,4323601,(F (F (F (F Vx Ua Zb Qa Ma (F (F S G G W Zo G Gb) Ha Wx P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Dy G Sl W Nc) P) Y (F Ey P Ay Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G Sl W) P Oe Ia) Y (F By Ha Yd P Ia Ey P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok23_41 : checks 8388608 42991616 44040192 cert23_41 := by decide +kernel
private def cert23_46 : Cert := ⟨7,4323601,(F (F (F (F LG Ua Og Uk Ma (F Gy Ha MG P Jd Ia P) Y) Pd Gg X Oa (F (F Hy P OG Ha Mc P Ia) Y Wg Ma Y (F Ia Mc (F G Rb S Ub G W NG) Ha Iy P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A B) G Gb S G Jy) Ha (F S DR G Zo W Eb G)) Y (F Ia (F Ly W (F H H A B N Va A) G Gb S G) P SG Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia (F W Zo G Gb S G Ly) P (F S GR G VQ W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F UQ G Gb S G (F A Ya H Va Xh N B) W) Ha (F Jy G (F Va A H H A B N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H A B N) G Ic S) Ha My P Wc Ia) Y (F XG Ha Sc P Ia Ny P)) Pd Hg X Oa (F Y Jh Ma Y (F Wc Ia Sc P Ha (F ZG W Vc G Ic S G) P) Ua (F (F G Ic S Vc G W YG) P Oy Ha Sc P Wc)) Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P (F (F A Ya H A Qi N B) W (F N Va A H H A B) G Gb S G) Ha (F G S HR G Zo W Eb) P Sb) Y (F P DH Ha Tb Wh Ia (F LR W (F H H A B N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok23_46 : checks 8388608 48234496 49283072 cert23_46 := by decide +kernel
private def cert23_47 : Cert := ⟨7,4323601,(F (F (F (F LG Ua Og Y Ma (F Gy Ha MG P Jd Ia Mc) Y) Pd Gg X Oa (F (F Hy P OG Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha Iy P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W PG G Gb S G Py) Ha QG) Y (F Ia RG P SG Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F G (F Ya H A Zi N B A) W (F Va Zi H H A B N) G Gb S) Ha (F Eb G S (F A Zi N B A Ya H) G (F H H A B N Va Zi) W) P Sb Ia) Y (F (F W Eb G S (F B A Ya H A Ap N) G (F B N Va GH H H A)) Ha Tb Vk Ia (F G (F Tl N B A Ya H A) W (F H A B N Va Tl H) G Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W UG G Gb S G (F Va Ui N B A Ya H)) P VG Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F HH N Va Xh Ya H A) G Gb S G G W) Ha (F Py G WG W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H Td B N) G Ic S) Ha My P Wc Ia) Y (F XG Ha Sc P Wc Ny P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P Oy Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W AH G Gb S G) Ha BH P Sb) Y (F P DH Ha Tb Wh Ia EH) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok23_47 : checks 8388608 49283072 50331648 cert23_47 := by decide +kernel
private def cert24_35 : Cert := ⟨7,4323601,BG,(F (F Z La Z Ta Z (F X Aa X (F (F Ia (F S G Il W EG G S) P GG Ha P Hb) Ee Y Qa Ma Qa Y) Yj X Oa) HG) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia (F Il W IG G S S G) P JG Ha P Hb) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem b24_35_0 : batch 16777216 73400320 75497472 cert24_35 0 18 := by decide +kernel
private theorem b24_35_18 : batch 16777216 73400320 75497472 cert24_35 18 18 := by decide +kernel
private theorem ok24_35 : checks 16777216 73400320 75497472 cert24_35 := finishBatch (joinBatch b24_35_0 b24_35_18) (by decide +kernel) (by decide +kernel)
private def V := C [(21,9,0,0)]
private def M := C [(22,9,0,0)]
private def Ik := F B V B B M M B
private def Se := C [(22,9,0,0),(12,5,0,1)]
private def Bk := F B B V B B M M
private def Ht := F M M B B V B B
private def It := F B B M M B B V
private def Jc := C [(22,9,0,0),(12,5,0,0)]
private def Bp := F M B B V B B M
private def Jn := F V B B M M B B
private def cert24_36 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F Ik N A A H (F V B B Se M B B) A) W G G S (F A H H A (F B B V B B Se M) N Bk) G) Ha P Hb Ia (F S G (F N Ht A Ti H A A) W (F A Bk N A A H (F B V B B Se M B)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G (F A Tc H A A N It) W (F N Xd A H H A Ht) G) P (F (F A A H (F M B B V B B Jc) A Bp N) W G G S (F H A (F B Jc M B B V B) N (F B M M B B V B) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G (F A N Ht A Tc H A) W (F H A Bk N Xd A H) G S S) P (F G G S (F Bp A Tc H A A N) G (F Ik N A A H (F V B B Jc M B B) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F Bk A Tc H A A N) G (F Jn N A A H (F B B Jc M B B V) A)) Ha P Hb Ia (F G (F A N Bp A Tc H A) W (F H A Ik N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok24_36 : checks 16777216 75497472 77594624 cert24_36 := by decide +kernel
private def Ab := C [(22,9,0,0),(9,4,0,1)]
private def Dp := F Ab M B B V B B
private def Jt := F B Ab M B B V B
private def Gc := C [(22,9,0,0),(9,4,0,0)]
private def Lt := F Gc M B B V B B
private def Ep := F M B B V B B Gc
private def Iq := F B B V B B Gc M
private def IH := F B V B B Gc M B
private def cert24_40 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F Ik N Va A H H A) W Eb G S (F A Ya H A A N Bk) G) Ha Tb Hb Ia (F S G (F N Ht A Ya H A A) W (F A Bk N Va A H H) G Gb) P) Ua Y Qa Ma (F (F S G (F H A A N (F B B Ab M B B V) A Ya) W (F A H H A Dp N Va) G Gb) Ha (F W Eb G S (F A N Jt A Ya H A) G (F H A Bp N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P (F (F Rc H Nb A N (F B B Gc M B B V) A) W (F Nb A H H A Lt N) G Zd S G) Ha (F G S (F A A N (F B Gc M B B V B) A Rc H) G (F H H A Ep N Nb A) W Nc) P) Y (F (F G (F A N Lt A Rc H A) W (F H A Bk N Nb A H) G Zd S) P (F Nc G S (F Bp A Rc H A A N) G (F Ik N Nb A H H A) W) Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P (F G G W (F Nb A H H A Ep N) G Zd S) Ha (F Nc G S (F A A N Lt A Rc H) G (F H H A Iq N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F Bk A Rc H A A N) G (F Jn N Nb A H H A)) Ha Yd Hb Ia (F G (F A N Ep A Rc H A) W (F H A IH N Nb A H) G Zd S) P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F (F P Oe Ia P Gt Ha (F S (F H Nb A N Lt A Rc) G (F A H H A Iq N Nb) W Nc G)) Y (F Ia (F (F Nb A N Ep A Rc H) W (F H H A IH N Nb A) G Zd S G) P (F G S (F N Iq A Rc H A A) G (F A Jn N Nb A H H) W Nc) Ha Yd P) Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok24_40 : checks 16777216 83886080 85983232 cert24_40 := by decide +kernel
private def Gp := F B B V B B Ab M
private def Ul := F M B B V B B Ab
private def cert24_41 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F Ik N Va A H H A) W Eb G S (F A Ya H A A N Bk) G) Ha Tb Hb Ia (F S G (F N Dp A Ya H A A) W (F A Gp N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A Dp N Va) G Gb) Ha (F W Eb G S (F A N Jt A Ya H A) G (F H A Ul N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N (F B Gc M B B V B) A Rc H) G (F H H A Ep N Nb A) W Nc) P) Y (F (F G (F A N Lt A Rc H Nb) W (F H A Iq N Nb A H) G Zd S) P (F Nc G S (F Ep A Rc H A A N) G (F Ik N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A Iq N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F Iq A Rc H A A N) G (F (F V B B Gc M B B) N Nb A H H A)) Ha Yd P Ia (F G (F A N Ep A Rc H Nb) W (F H A IH N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok24_41 : checks 16777216 85983232 88080384 cert24_41 := by decide +kernel
private def Yb := C [(20,9,0,0)]
private def Wk := C [(22,9,0,0),(20,8,0,1)]
private def Sg := C [(22,9,0,0),(20,8,0,0)]
private def D12 := F A Hc H A A N Uc
private def JH := F S Ub G W D12 G Rb
private def Pf := C [(22,9,0,0),(6,3,0,1)]
private def E12 := F A N Uc A Hc H A
private def LH := F E12 G Rb S Ub G W
private def NH := F H A A N Uc A Hc
private def G12 := F G Rb S Ub G W NH
private def OH := F A A N Uc A Hc H
private def H12 := F G OH W Ub G Rb S
private def MH := F Ia Mc G12 Ha H12 P Jd
private def Qy := F B V B B Ab M B
private def J12 := F Td A Rd H A A N
private def I12 := F Vc G W J12 G Ic S
private def M12 := F Rd H A A N Td A
private def L12 := F Vc G Ic S G M12 W
private def PH := F Sc I12 Ha L12 P Wc Ia
private def MR := F H A A N Td A Rd
private def QH := F Vc G W MR G Ic S
private def O12 := F MR W Vc G Ic S G
private def N12 := F Wc Ia Sc P Ha O12 P
private def SH := F A N Td A Rd H A
private def Q12 := F G Ic S Vc G W SH
private def S12 := F N Td A Rd H A A
private def R12 := F G S12 W Vc G Ic S
private def P12 := F Q12 P R12 Ha Sc P Wc
private def RH := F Y Jh Ma Y N12 Ua P12
private def cert24_46 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F (F B V Yb B Wk M B) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F B B V Yb B Sg M) N Uc A Hc H) G Rb) P) Ua Og Uk Ma (F JH Ha (F W Ub G Rb S G (F H A (F M B B V Yb B Pf) N Uc A Hc)) P Jd Ia P) Y) Pd Gg X Oa (F (F LH P (F S G (F Uc A Hc H A (F B Pf M B B V Yb) N) W Ub G Rb) Ha Mc P Ia) Y Wg Ma Y MH Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A Ul) G Gb S G (F Ya H A A N Jt A)) Ha (F S (F H A A N Ht A Ya) G (F A H H A Bk N Va) W Eb G)) Y (F Ia (F (F A A N Bp A Ya H) W (F H H A Ik N Va A) G Gb S G) P (F G S (F N Bk A Ya H A Rg) G (F A Jn N Va A H H) W Eb) Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia (F W (F A H H A Jn N Va) G Gb S G (F A A N Gp A Ya H)) P (F S (F A N Ik A Ya H A) G (F H A It N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F Ul N Va A H H A) G Gb S G (F A Ya H Va A N Dp) W) Ha (F (F Ya H A A N Ul A) G (F Va A H H A Qy N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma PH Y (F (F W Vc G Ic S G (F (F V Yb B Sg M B B) N Td A Rd H A)) Ha Sc P Ia QH P)) Pd Hg X Oa RH Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P (F (F A Ya H A A N Dp) W (F N Va A H H A Gp) G Gb S G) Ha (F G S (F H A A N Ul A Ya) G (F A H H A Ik N Va) W Eb) P Sb) Y (F P (F Eb G S (F N Ik A Ya H A Vi) G (F A It N Va A H H) W) Ha Tb Wh Ia (F (F A A N Bk A Ya H) W (F H H A Jn N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok24_46 : checks 16777216 96468992 98566144 cert24_46 := by decide +kernel
private def T12 := F HH N Va A Ya H A
private def Hj := F T12 G Gb S G G W
private def Ei := C [(22,9,0,0),(6,3,0,0)]
private def cert24_47 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F (F B V Yb B Wk M B) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F B B V Yb B Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma (F (F S Ub G W (F A Hc H A (F Pf M B B V Yb B) N Uc) G Rb) Ha (F W Ub G Rb S G (F H A (F M B B V Yb B Pf) N Uc A Hc)) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F (F (F V Yb B Pf M B B) N Uc A Hc H A) G Rb S Ub G W) P (F S G (F Uc A Hc H A (F B Pf M B B V Yb) N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F G (F A (F B V Yb B Pf M B) N Uc A Hc H) W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A Ul) G Gb S G (F Ya H Va Xh N Jt A)) Ha (F S (F H A Xh N Dp A Ya) G (F A H H A Gp N Va) W Eb G)) Y (F Ia (F (F A Ui N Ul A Ya H) W (F H H A Ik N Va A) G Gb S G) P (F G S (F N Bk A Ya H A Rg) G (F A Jn N Va TG H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F G (F Ya H A Zi N Jt A) W (F Va A H H A Ul N) G Gb S) Ha (F Eb G S (F A Zi N Dp A Ya H) G (F H H A Bk N Va Zi) W) P Sb Ia) Y (F (F W Eb G S (F Bk A Ya H A Ap N) G (F Jn N Va GH H H A)) Ha Tb Vk Ia (F G (F Tl N Bp A Ya H A) W (F H A Ik N Va Tl H) G Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V B B Ab M B B) N Va) G Gb S G (F Va Ui N Gp A Ya H)) P (F S (F Rg N Qy A Ya H A) G (F H A It N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va Xh N Ul A) G (F Va A H H A Qy N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H Td (F M B B V Yb B Ei) N) G Ic S) Ha (F Vc G Ic S G (F Rd H A (F B B V Yb B Ei M) N Td A) W) P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb B Sg M B B) N Td A Rd H A)) Ha Sc P Wc (F Vc G W (F H A (F B V Yb B Sg M B) N Td A Rd) G Ic S) P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M B B V Yb B)) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A Gp) G Gb S G) Ha (F G S (F H A Qi N Ul A Ya) G (F A H H A Qy N Va) W Eb) P Sb) Y (F P (F Eb G S (F N Ik A Ya H A Vi) G (F A It N Va JR H H) W) Ha Tb Wh Ia (F (F A Ak N Gp A Ya H) W (F H H A (F V B B Ab M B B) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b24_47_0 : batch 16777216 98566144 100663296 cert24_47 0 54 := by decide +kernel
private theorem b24_47_54 : batch 16777216 98566144 100663296 cert24_47 54 54 := by decide +kernel
private theorem ok24_47 : checks 16777216 98566144 100663296 cert24_47 := finishBatch (joinBatch b24_47_0 b24_47_54) (by decide +kernel) (by decide +kernel)
private def I := C [(23,9,0,0)]
private def UH := F B V I I M M I
private def A13 := F V B I M M I I
private def Z12 := F UH N A A H A13 A
private def NR := F I I V B I Se M
private def OR := F I B V I I M M
private def B13 := F A H H A NR N OR
private def Y12 := F Z12 W G Yi S B13 G
private def Lf := C [(23,9,0,0),(12,5,0,1)]
private def PR := F M M I B V Lf I
private def G13 := F M I I V B I Se
private def E13 := F N PR A H H A G13
private def QR := F I V B I Se M I
private def H13 := F A OR N A A H QR
private def D13 := F S G E13 W H13 G S
private def X12 := F Y12 Ha P Hb Ia D13 P
private def W12 := F X12 Qa Y Qa Ma Qa Y
private def V12 := F W12 X Aa X Oa X Aa
private def Ry := F B I Jc M I I V
private def Lb := C [(23,9,0,0),(12,5,0,0)]
private def O13 := F Lb I M M I B V
private def N13 := F A Tc H A Ry N O13
private def VH := F Jc M I I V B I
private def Mt := F M M I B V Lb I
private def P13 := F N A A H VH A Mt
private def M13 := F S S G N13 W P13 G
private def RR := F M I I V B I Jc
private def S13 := F M I B V I I M
private def R13 := F A A H RR A S13 N
private def WH := F I Jc M I I V B
private def Sy := F I M M I B V Lb
private def T13 := F H A WH N Sy A H
private def Q13 := F R13 W G Yi S T13 G
private def L13 := F M13 P Q13 Ha P Hb Ia
private def J13 := F Y L13 Bc Y Qa Ma Qa
private def I13 := F Aa X J13 Aa X Oa X
private def U12 := F V12 Z La Z Ta Z I13
private def Z13 := F V Lb I M M I I
private def Ty := F Z13 A Tc H A A N
private def A14 := F Sy N Xd A H VH A
private def Y13 := F G Ty W A14 G S S
private def D14 := F Tc H A WH N Sy A
private def Uy := F M I B V Lb I M
private def SR := F A A H RR A Uy N
private def B14 := F G G S D14 G SR W
private def X13 := F Hb Ia Y13 P B14 Ha P
private def W13 := F Y Qa Ma Qa Y X13 Bc
private def V13 := F W13 Eg X Oa X Aa X
private def J14 := F A N Mt A Tc H A
private def XH := F I I V B I Jc M
private def Jq := F I B V Lb I M M
private def L14 := F XH A Jq N A A H
private def I14 := F G J14 W L14 G S S
private def N14 := F Uy A H H A XH N
private def TR := F V B I Jc M I I
private def O14 := F UH N A A H TR A
private def M14 := F G Yi S N14 G O14 W
private def H14 := F I14 P M14 Ha P Hb Ia
private def G14 := F Ma Qa Y H14 Bc Y Qa
private def E14 := F X Oa X Aa G14 X Aa
private def U13 := F V13 E14 La Z Ta Z La
private def TH := F U12 Pa Xa Pa Bb Pa U13
private def U14 := F Mt N Xd A H H A
private def T14 := F S G Il W U14 G S
private def W14 := F Tc H A VH N Mt A
private def X14 := F A A H XH A Jq N
private def V14 := F W G G S W14 G X14
private def S14 := F Ia T14 P V14 Ha P Hb
private def R14 := F S14 Ee Y Qa Ma Qa Y
private def Q14 := F X Aa X R14 Yj X Oa
private def UR := F I V B I Jc M I
private def D15 := F Jq A H H A UR N
private def G15 := F V I I M M I B
private def E15 := F G15 N A A H Ry A
private def B15 := F W G G S D15 G E15
private def I15 := F A N Uy A Tc H A
private def Vy := F B V Lb I M M I
private def J15 := F UR A Vy N A A H
private def H15 := F G I15 W J15 G S S
private def A15 := F B15 Ha P Hb Ia H15 P
private def Z14 := F Ee Y Qa Ma Qa Y A15
private def Y14 := F Z14 X Aa X Oa X Aa
private def P14 := F Z La Z Ta Z Q14 Y14
private def Q15 := F H H A Vy N Xd A
private def P15 := F Il W Q15 G S S G
private def S15 := F N Jq A Tc H A A
private def VR := F V Lb I M M I B
private def T15 := F A VR N A A H Ry
private def R15 := F G S S15 G T15 W G
private def O15 := F Ia P15 P R15 Ha P Hb
private def N15 := F Qa Y O15 Ee Y Qa Ma
private def M15 := F Aa X Oa X Aa N15 Wb
private def L15 := F M15 La Z Ta Z La Z
private def YH := F P14 Xa Pa Bb Pa Xa L15
private def cert25_35 : Cert := ⟨8,10088402,TH,YH⟩
private theorem ok25_35 : checks 33554432 146800640 150994944 cert25_35 := by decide +kernel
private def A16 := F V B I Se M I I
private def Z15 := F UH N A A H A16 A
private def WR := F I B V Lf I M M
private def B16 := F A H H A NR N WR
private def Y15 := F Z15 W G G S B16 G
private def E16 := F N PR A Ti H A A
private def G16 := F A WR N A A H QR
private def D16 := F S G E16 W G16 G S
private def X15 := F Y15 Ha P Hb Ia D16 P
private def W15 := F X15 Bc Y Qa Ma Qa Y
private def V15 := F W15 X Aa X Oa X Aa
private def M16 := F Lb I M M I I V
private def Jk := F A Tc H A A N M16
private def N16 := F N Xd A H H A Mt
private def L16 := F S S G Jk W N16 G
private def P16 := F H A WH N Sy A Tc
private def O16 := F SR W G G S P16 G
private def J16 := F L16 P O16 Ha P Hb Ia
private def I16 := F Y J16 Bc Y Qa Ma Qa
private def H16 := F Aa X I16 Eg X Oa X
private def U15 := F V15 Z La Z Ta Z H16
private def V16 := F M M I I V Lb I
private def Vj := F A N V16 A Tc H A
private def W16 := F H A Jq N Xd A H
private def U16 := F G Vj W W16 G S S
private def Y16 := F Uy A Tc H A A N
private def Z16 := F Vy N A A H TR A
private def X16 := F G G S Y16 G Z16 W
private def T16 := F U16 P X16 Ha P Hb Ia
private def S16 := F Ma Qa Y T16 Bc Y Qa
private def R16 := F X Oa X Aa S16 Dc Aa
private def Q16 := F Z R16 La Z Ta Z La
private def ZH := F U15 Pa Xa Pa Bb Pa Q16
private def H17 := F Jq A Tc H A A N
private def I17 := F VR N A A H Ry A
private def G17 := F W G G S H17 G I17
private def L17 := F M I I V Lb I M
private def Lk := F A N L17 A Tc H A
private def M17 := F H A Vy N Xd A H
private def J17 := F G Lk W M17 G S S
private def E17 := F G17 Ha P Hb Ia J17 P
private def D17 := F Ee Y Qa Ma Qa Y E17
private def B17 := F D17 Wb Aa X Oa X Aa
private def A17 := F Z La Z Ta Z La B17
private def AI := F A17 Xa Pa Bb Pa Xa Yh
private def cert25_36 : Cert := ⟨8,10088402,ZH,AI⟩
private theorem ok25_36 : checks 33554432 150994944 155189248 cert25_36 := by decide +kernel
private def Sa := C [(23,9,0,0),(9,4,0,1)]
private def O17 := F B V Sa I M M I
private def N17 := F O17 N Va A H H A
private def DI := F I B V Sa I M M
private def P17 := F A Ya H A A N DI
private def BI := F N17 W Eb G S P17 G
private def EI := F Ab M I B V Sa I
private def Wy := F A H H A EI N Va
private def Q17 := F I Ab M I B V Sa
private def Xy := F A N Q17 A Ya H A
private def Ac := C [(23,9,0,0),(9,4,0,0)]
private def Vl := F Gc M I B V Ac I
private def Yy := F I Gc M I B V Ac
private def Jl := F M I B V Ac I Gc
private def Zy := F H H A Jl N Nb A
private def Az := F I B V Ac I M M
private def R17 := F B V Ac I M M I
private def GI := F R17 N Nb A H H A
private def Qm := F I B V Ac I Gc M
private def Bz := F H H A Qm N Nb A
private def Dz := F V Ac I M M I B
private def HI := F B V Ac I Gc M I
private def Ez := F H A HI N Nb A H
private def cert25_40 : Cert := ⟨8,10088402,(F (F (F (F (F BI Ha Tb Hb Ia (F S G (F N (F M M I B V Sa I) A Ya H A A) W (F A DI N Va A H H) G Gb) P) Ua Y Qa Ma (F (F S G (F H A A N (F Sa I Ab M I B V) A Ya) W Wy G Gb) Ha (F W Eb G S Xy G (F H A (F M I B V Sa I M) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P (F (F Rc H Nb A N (F Ac I Gc M I B V) A) W (F Nb A H H A Vl N) G Zd S G) Ha (F G S (F A A N Yy A Rc H) G Zy W Nc) P) Y (F (F G (F A N Vl A Rc H A) W (F H A Az N Nb A H) G Zd S) P (F Nc G S (F (F M I B V Ac I M) A Rc H A A N) G GI W) Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P (F G G W (F Nb A H H A Jl N) G Zd S) Ha (F Nc G S (F A A N Vl A Rc H) G Bz W) P Oe Ia) Y (F (F W Nc G S (F Az A Rc H A A N) G (F Dz N Nb A H H A)) Ha Yd Hb Ia (F G (F A N Jl A Rc H A) W Ez G Zd S) P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F (F P Oe Ia P Gt Ha (F S (F H Nb A N Vl A Rc) G (F A H H A Qm N Nb) W Nc G)) Y (F Ia (F (F Nb A N Jl A Rc H) W (F H H A HI N Nb A) G Zd S G) P (F G S (F N Qm A Rc H A A) G (F A Dz N Nb A H H) W Nc) Ha Yd P) Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok25_40 : checks 33554432 167772160 171966464 cert25_40 := by decide +kernel
private def cert25_41 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F (F B V Sa B M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I B V Sa B M M)) G) Ha Tb Hb Ia (F S G (F N EI A Ya H A A) W (F A (F I B V Sa B Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W Wy G Gb) Ha (F W Eb G S Xy G (F H A (F M I B V Sa B Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N Yy A Rc H) G Zy W Nc) P) Y (F (F G (F A N Vl A Rc H Nb) W (F H A Qm N Nb A H) G Zd S) P (F Nc G S (F Jl A Rc H A A N) G (F (F B V Ac B M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G Bz W) P Oe Ia) Y (F (F W Nc G S (F Qm A Rc H A A N) G (F (F V Ac B Gc M I B) N Nb A H H A)) Ha Yd P Ia (F G (F A N Jl A Rc H Nb) W Ez G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok25_41 : checks 33554432 171966464 176160768 cert25_41 := by decide +kernel
private def XR := C [(20,8,0,1)]
private def De := C [(6,4,0,0),(23,9,0,0)]
private def Lq := F M I B V Sa De Ab
private def II := F N Va A H H A Lq
private def Gz := F De Ab M I B V Sa
private def Af := C [(6,5,0,0),(23,9,0,0)]
private def Dh := C [(6,6,0,0),(23,9,0,0)]
private def Pg := C [(6,8,0,0),(23,9,0,0)]
private def JI := C [(6,5,0,0),(2,1,0,0),(23,9,0,0)]
private def LI := F I B V Sa Af Ab M
private def YR := C [(6,6,0,0),(2,1,0,0),(23,9,0,0)]
private def S17 := C [(6,8,0,0),(2,1,0,0),(23,9,0,0)]
private def MI := F Ab M I B V Sa De
private def T17 := F B V Sa De Ab M I
private def NI := F Va A H H A T17 N
private def Jf := C [(2,4,0,0),(23,9,0,0)]
private def U17 := F I B V Sa Jf Ab M
private def OI := F N Va A H H A U17
private def PI := F M I B V Sa Jf Ab
private def Ij := C [(2,6,0,0),(23,9,0,0)]
private def Aj := C [(2,8,0,0),(23,9,0,0)]
private def Zg := C [(2,5,0,0),(23,9,0,0)]
private def cert25_46 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F XR N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W OH G Rb) P) Ua Og Uk Ma (F JH Ha (F W Ub G Rb S G NH) P Jd Ia P) Y) Pd Gg X Oa (F (F LH P (F S G (F Uc A Hc H A A N) W Ub G Rb) Ha Mc P Ia) Y Wg Ma Y MH Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W II G Gb S G (F Ya H A A N Gz A)) Ha (F S (F H A A N (F M M I B V Sa De) A Ya) G (F A H H A (F De B V Sa De M M) N Va) W Eb G)) Y (F Ia (F (F A A N (F M Af B V Sa Af M) A Ya H) W (F H H A (F B V Sa Af M M Af) N Va A) G Gb S G) P (F G S (F N (F Dh B V Sa Dh M M) A Ya H A A) G (F A (F V Sa Pg M M Pg B) N Va A H H) W Eb) Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia (F W (F A H H A (F V Sa JI M M I B) N Va) G Gb S G (F A A N LI A Ya H)) P (F S (F A N (F B V Sa YR M M Dh) A Ya H A) G (F H A (F Sa S17 M M Pg B V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F Lq N Va A H H A) G Gb S G (F A Ya H Va A N MI) W) Ha (F (F Ya H A A N Lq A) G NI W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma PH Y (F (F W Vc G Ic S G SH) Ha Sc P Ia QH P)) Pd Hg X Oa RH Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P (F (F A Ya H A A N (F Ab M I B V Sa Jf)) W OI G Gb S G) Ha (F G S (F H A A N PI A Ya) G (F A H H A (F B V Sa Jf M M Jf) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F B V Sa Ij M M Ij) A Ya H A A) G (F A (F Sa Aj M M Aj B V) N Va A H H) W) Ha Tb Wh Ia (F (F A A N (F I B V Sa Zg M M) A Ya H) W (F H H A (F V Sa Zg M M Zg B) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok25_46 : checks 33554432 192937984 197132288 cert25_46 := by decide +kernel
private def Qh := C [(23,9,0,0),(20,8,0,0)]
private def Qf := C [(23,9,0,0),(6,3,0,1)]
private def Jj := C [(3,4,0,0),(23,9,0,0)]
private def Nt := C [(3,6,0,0),(23,9,0,0)]
private def Rm := C [(3,8,0,0),(23,9,0,0)]
private def Sm := C [(3,5,0,0),(23,9,0,0)]
private def ZR := C [(6,4,0,0),(2,1,0,0),(23,9,0,0)]
private def Ni := C [(23,9,0,0),(6,3,0,0)]
private def cert25_47 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F (F B V Yb B Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh B V Yb B Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma (F (F S Ub G W (F A Hc H A (F Pf M Qf B V Yb B) N Uc) G Rb) Ha (F W Ub G Rb S G (F H A (F M Qf B V Yb B Pf) N Uc A Hc)) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F (F (F V Yb B Pf M Qf B) N Uc A Hc H A) G Rb S Ub G W) P (F S G (F Uc A Hc H A (F B Pf M Qf B V Yb) N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F G (F A (F B V Yb B Pf M Qf) N Uc A Hc H) W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A (F M De B V Sa De Ab)) G Gb S G (F Ya H Va Xh N Gz A)) Ha (F S (F H A Xh N (F Ab M De B V Sa De) A Ya) G (F A H H A (F De B V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M Af B V Sa Af Ab) A Ya H) W (F H H A (F B V Sa B M M Af) N Va A) G Gb S G) P (F G S (F N (F Dh B V Sa B M M) A Ya H A Rg) G (F A (F V Sa B M M Pg B) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F G (F Ya H A Zi N (F Jj Ab M Jj B V Sa) A) W (F Va A H H A (F M Jj B V Sa Jj Ab) N) G Gb S) Ha (F Eb G S (F A Zi N (F Ab M Jj B V Sa Jj) A Ya H) G (F H H A (F Jj B V Sa Jj M M) N Va A) W) P Sb Ia) Y (F (F W Eb G S (F (F Nt B V Sa Nt M M) A Ya H A Ap N) G (F (F V Sa Rm M M Rm B) N Va A H H A)) Ha Tb Vk Ia (F G (F Tl N (F M Sm B V Sa Sm M) A Ya H A) W (F H A (F B V Sa Sm M M Sm) N Va A H) G Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa JI Ab M Af B) N Va) G Gb S G (F Va Ui N (F I B V Sa JI Ab M) A Ya H)) P (F S (F Rg N (F B V Sa YR Ab M Dh) A Ya H A) G (F H A (F Sa B M M Pg B V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va Xh N (F M I B V Sa ZR Ab) A) G (F Va A H H A (F B V Sa ZR Ab M De) N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H Td (F M Ni B V Yb B Ei) N) G Ic S) Ha (F Vc G Ic S G (F Rd H A (F Ni B V Yb B Ei M) N Td A) W) P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb B Sg M Qh B) N Td A Rd H A)) Ha Sc P Wc (F Vc G W (F H A (F B V Yb B Sg M Qh) N Td A Rd) G Ic S) P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni B V Yb B)) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F Jf B V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M Jf B V Sa Jf Ab) A Ya) G (F A H H A (F B V Sa B Ab M Jf) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F B V Sa B M M Ij) A Ya H A Vi) G (F A (F Sa B M M Aj B V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F Zg B V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa B Ab M Zg B) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok25_47 : checks 33554432 197132288 201326592 cert25_47 := by decide +kernel
private def cert26_35 : Cert := ⟨8,10088402,TH,YH⟩
private theorem ok26_35 : checks 67108864 293601280 301989888 cert26_35 := by decide +kernel
private def cert26_36 : Cert := ⟨8,10088402,ZH,AI⟩
private theorem ok26_36 : checks 67108864 301989888 310378496 cert26_36 := by decide +kernel
private def cert26_40 : Cert := ⟨8,10088402,(F (F (F (F (F BI Ha Tb Hb Ia (F S G (F N (F M M I B V Sa I) A Ya H A A) W (F A DI N Va A H H) G Gb) P) Ua Y Qa Ma (F (F S G (F H A A N (F Sa I Ab M I B V) A Ya) W Wy G Gb) Ha (F W Eb G S Xy G (F H A (F M I B V Sa I M) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P (F (F Rc H Nb A N (F Ac I Gc M I B V) A) W (F Nb A H H A Vl N) G Zd S G) Ha (F G S (F A A N Yy A Rc H) G Zy W Nc) P) Y (F (F G (F A N Vl A Rc H A) W (F H A Az N Nb A H) G Zd S) P (F Nc G S (F (F M I B V Ac I M) A Rc H A A N) G GI W) Ha Yd Hb Ia) Ua Sd Qa) Dc Aa) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P (F G G W (F Nb A H H A Jl N) G Zd S) Ha (F Nc G S (F A A N Vl A Rc H) G Bz W) P Oe Ia) Y (F (F W Nc G S (F Az A Rc H A A N) G (F Dz N Nb A H H A)) Ha Yd Hb Ia (F G (F A N Jl A Rc H A) W Ez G Zd S) P)) Uf Aa X Oa X Aa)) Vg Pa Bb Pa Xa (F (F Ie X Oa X Aa (F (F P Oe Ia P Gt Ha (F S (F H Nb A N Vl A Rc) G (F A H H A Qm N Nb) W Nc G)) Y (F Ia (F (F Nb A N Jl A Rc H) W (F H H A HI N Nb A) G Zd S G) P (F G S (F N Qm A Rc H A A) G (F A Dz N Nb A H H) W Nc) Ha Yd P) Ua Sd Qa Ma) Uf) Om Z Ta Z La Z))⟩
private theorem ok26_40 : checks 67108864 335544320 343932928 cert26_40 := by decide +kernel
private def cert26_41 : Cert := ⟨8,10088402,(F (F (F (F (F BI Ha Tb Hb Ia (F S G (F N EI A Ya H A A) W (F A (F I B V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W Wy G Gb) Ha (F W Eb G S Xy G (F H A (F M I B V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N Yy A Rc H) G Zy W Nc) P) Y (F (F G (F A N Vl A Rc H Nb) W (F H A Qm N Nb A H) G Zd S) P (F Nc G S (F Jl A Rc H A A N) G GI W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G Bz W) P Oe Ia) Y (F (F W Nc G S (F Qm A Rc H A A N) G (F (F V Ac I Gc M I B) N Nb A H H A)) Ha Yd P Ia (F G (F A N Jl A Rc H Nb) W Ez G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok26_41 : checks 67108864 343932928 352321536 cert26_41 := by decide +kernel
private def cert26_46 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F XR N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W OH G Rb) P) Ua Og Uk Ma (F JH Ha (F W Ub G Rb S G NH) P Jd Ia P) Y) Pd Gg X Oa (F (F LH P (F S G (F Uc A Hc H A A N) W Ub G Rb) Ha Mc P Ia) Y Wg Ma Y MH Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W II G Gb S G (F Ya H A A N Gz A)) Ha (F S (F H A A N (F M M I B V Sa De) A Ya) G (F A H H A (F I B V Sa De M M) N Va) W Eb G)) Y (F Ia (F (F A A N (F M I B V Sa Af M) A Ya H) W (F H H A (F B V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I B V Sa Dh M M) A Ya H A A) G (F A (F V Sa Pg M M I B) N Va A H H) W Eb) Ha Tb Ig) Ua Y Hd Ma) Dc) Zf Z Ta Z La) Ef Ag Pa Bb Pa Xa),(F (F (F Wb Aa X Oa Ad Aa (F Y (F Ig Ia (F W (F A H H A (F V Sa Af M M I B) N Va) G Gb S G (F A A N LI A Ya H)) P (F S (F A N (F B V Sa Dh M M I) A Ya H A) G (F H A (F Sa Pg M M I B V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P (F (F Lq N Va A H H A) G Gb S G (F A Ya H Va A N MI) W) Ha (F (F Ya H A A N Lq A) G NI W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma PH Y (F (F W Vc G Ic S G SH) Ha Sc P Ia QH P)) Pd Hg X Oa RH Aa)) (F La Z Ta Z La (F Aa (F Y Vf Ma (F Ia P (F (F A Ya H A A N (F Ab M I B V Sa Jf)) W OI G Gb S G) Ha (F G S (F H A A N PI A Ya) G (F A H H A (F B V Sa Jf M M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F B V Sa Ij M M I) A Ya H A A) G (F A (F Sa Aj M M I B V) N Va A H H) W) Ha Tb Wh Ia (F (F A A N (F I B V Sa Zg M M) A Ya H) W (F H H A (F V Sa Zg M M I B) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok26_46 : checks 67108864 385875968 394264576 cert26_46 := by decide +kernel
private def Tm := C [(22,9,0,0),(23,9,0,1)]
private def cert26_47 : Cert := ⟨8,10088402,(F (F (F (F (F (F (F (F B V Yb B Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh B V Yb B Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma (F (F S Ub G W (F A Hc H A (F Pf M Qf B V Yb B) N Uc) G Rb) Ha (F W Ub G Rb S G (F H A (F M Qf B V Yb B Pf) N Uc A Hc)) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F (F (F V Yb B Pf M Qf B) N Uc A Hc H A) G Rb S Ub G W) P (F S G (F Uc A Hc H A (F B Pf M Qf B V Yb) N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F G (F A (F B V Yb B Tm M Qf) N Uc A Hc H) W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W II G Gb S G (F Ya H Va Xh N Gz A)) Ha (F S (F H A Xh N MI A Ya) G (F A H H A (F I B V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M I B V Sa Af Ab) A Ya H) W (F H H A (F B V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I B V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M Pg B) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma (F P (F G (F Ya H A Zi N (F Jj Ab M I B V Sa) A) W (F Va A H H A (F M I B V Sa Jj Ab) N) G Gb S) Ha (F Eb G S (F A Zi N (F Ab M I B V Sa Jj) A Ya H) G (F H H A (F Jj B V Sa Jj M M) N Va A) W) P Sb Ia) Y (F (F W Eb G S (F (F Nt B V Sa Nt M M) A Ya H A Ap N) G (F (F V Sa Rm M M Rm B) N Va A H H A)) Ha Tb Vk Ia (F G (F Tl N (F M I B V Sa Sm M) A Ya H A) W (F H A (F B V Sa Sm M M Sm) N Va A H) G Gb S) P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I B) N Va) G Gb S G (F Va Ui N LI A Ya H)) P (F S (F Rg N (F B V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I B V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va Xh N Lq A) G NI W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H Td (F M Ni B V Yb B Tm) N) G Ic S) Ha (F Vc G Ic S G (F Rd H A (F Ni B V Yb B Ei M) N Td A) W) P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb B Sg M Qh B) N Td A Rd H A)) Ha Sc P Wc (F Vc G W (F H A (F B V Yb B Sg M Qh) N Td A Rd) G Ic S) P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni B V Yb B)) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W OI G Gb S G) Ha (F G S (F H A Qi N PI A Ya) G (F A H H A (F B V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F B V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M Aj B V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I B V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I B) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok26_47 : checks 67108864 394264576 402653184 cert26_47 := by decide +kernel
private def cert27_35 : Cert := ⟨8,10088402,TH,YH⟩
private theorem ok27_35 : checks 134217728 587202560 603979776 cert27_35 := by decide +kernel
private def cert27_36 : Cert := ⟨8,10088402,ZH,AI⟩
private theorem ok27_36 : checks 134217728 603979776 620756992 cert27_36 := by decide +kernel
private def Ea := C [(24,10,0,0)]
private def Ra := C [(23,10,0,0)]
private def Bd := C [(25,10,0,0),(23,9,0,1)]
private def U := C [(25,10,0,0)]
private def QI := F B Ea Ra B Bd U B
private def Gf := C [(25,10,0,0),(23,9,0,0)]
private def Ob := C [(25,10,0,0),(9,4,0,1)]
private def Mq := F B B Ea Ra B Ob U
private def Hz := F Ob U B B Ea Ra B
private def Nq := F U B B Ea Ra B Ob
private def Rf := C [(25,10,0,0),(9,4,0,0)]
private def cert27_41 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F QI V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra B Gf U B B) V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F B Ea Ra B Ob U B) V Sa I) A Ya H A A) W (F A (F I Mq V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I Hz V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I Mq V Sa) A Ya H A) G (F H A (F M I Nq V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N (F I Gc M I (F B Ea Ra B Rf U B) V Ac) A Rc H) G (F H H A (F M I (F B B Ea Ra B Rf U) V Ac I Gc) N Nb A) W Nc) P) Y (F (F G (F A N (F Gc M I (F Ea Ra B Rf U B B) V Ac I) A Rc H Nb) W (F H A (F I (F B Ea Ra B Rf U B) V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra B Gf U B B Ea) V Ac I Gc) A Rc H A A N) G (F (F (F Ea Ra B Gf U B B) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U B B Ea Ra B) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I (F B Ea Ra B Gf U B) V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I (F B Ea Ra B Gf U B)) N Nb A H H A)) Ha Yd P Ia (F G (F A N (F M I (F B B Ea Ra B Rf U) V Ac I Gc) A Rc H Nb) W (F H A (F (F U B B Ea Ra B Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok27_41 : checks 134217728 687865856 704643072 cert27_41 := by decide +kernel
private def Ln := C [(25,10,0,0),(20,8,0,1)]
private def Oq := C [(24,10,0,0),(20,8,0,1)]
private def RI := F B U U B Oq Ra Ea
private def Rh := C [(25,10,0,0),(20,8,0,0)]
private def Lj := C [(24,10,0,0),(20,8,0,0)]
private def Pq := F Ea B U U B Lj Ra
private def Bf := C [(25,10,0,0),(6,3,0,1)]
private def AS := F Bf U U B Ea Ra B
private def Eh := C [(24,10,0,0),(6,3,0,1)]
private def BS := F Eh Ra Ea B Bf U B
private def X17 := F Pf M Qf AS V Yb BS
private def W17 := F A Hc H A X17 N Uc
private def V17 := F S Ub G W W17 G Rb
private def B18 := F U U B Ea Ra B Bf
private def D18 := F Ra Ea B U U B Eh
private def A18 := F M Qf B18 V Yb D18 Pf
private def Z17 := F H A A18 N Uc A Hc
private def Y17 := F W Ub G Rb S G Z17
private def SI := F V17 Ha Y17 P Jd Ia Mc
private def J18 := F Ra Ea B Bf U B Eh
private def L18 := F U B Ea Ra B Bf U
private def I18 := F V Yb J18 Pf M Qf L18
private def H18 := F I18 N Uc A Hc H A
private def G18 := F H18 G Rb S Ub G W
private def P18 := F Ea B U U B Eh Ra
private def Q18 := F B Ea Ra B Bf U U
private def O18 := F P18 Pf M Qf Q18 V Yb
private def N18 := F Uc A Hc H A O18 N
private def M18 := F S G N18 W Ub G Rb
private def E18 := F G18 P M18 Ha Mc P Jd
private def U18 := F AS V Yb BS Tm M Qf
private def T18 := F A U18 N Uc A Hc H
private def S18 := F G T18 W Ub G Rb S
private def R18 := F Ia Mc P Ha S18 P Jd
private def TI := F E18 Y Wg Ma Y R18 Ua
private def Iz := C [(3,4,0,0),(23,9,0,1)]
private def X18 := F Jj Ab M I Iz V Sa
private def W18 := F Ya H A Zi N X18 A
private def Z18 := F M I Iz V Sa Jj Ab
private def Y18 := F Va A H H A Z18 N
private def V18 := F G W18 W Y18 G Gb S
private def D19 := F Ab M I Iz V Sa Jj
private def B19 := F A Zi N D19 A Ya H
private def G19 := F I Iz V Sa Jj M M
private def E19 := F H H A G19 N Va A
private def A19 := F Eb G S B19 G E19 W
private def UI := F P V18 Ha A19 P Sb Ia
private def I19 := C [(3,6,0,0),(23,9,0,1)]
private def H19 := F I I19 V Sa Nt M M
private def VI := F H19 A Ya H A Ap N
private def DS := C [(3,5,0,0),(23,9,0,1)]
private def L19 := F M I DS V Sa Sm M
private def J19 := F Tl N L19 A Ya H A
private def N19 := F DS V Sa Sm M M I
private def M19 := F H A N19 N Va A H
private def WI := F G J19 W M19 G Gb S
private def Sh := C [(25,10,0,0),(6,3,0,0)]
private def Dk := C [(24,10,0,0),(6,3,0,0)]
private def Q19 := F Sh U U B Ea Ra B
private def R19 := F Dk Ra Ea B Sh U B
private def P19 := F Ni Q19 V Yb R19 Ei M
private def O19 := F Rd H A P19 N Td A
private def XI := F Vc G Ic S G O19 W
private def U19 := F U U B Ea Ra B Rh
private def V19 := F Ra Ea B Rh U B Lj
private def T19 := F U19 V Yb V19 Sg M Qh
private def S19 := F H A T19 N Td A Rd
private def YI := F Vc G W S19 G Ic S
private def A20 := F U B Ea Ra B Sh U
private def B20 := F Ea B Sh U B Dk Ra
private def Z19 := F Ei M Ni A20 V Yb B20
private def Y19 := F N Td A Rd H A Z19
private def X19 := F G Y19 W Vc G Ic S
private def W19 := F Ia P X19 Ha Sc P Wc
private def ZI := F Y Jh Ma Y Uj Ua W19
private def cert27_47 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F (F B Ea Ra B Ln U B) V Yb RI Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh (F B B Ea Ra B Rh U) V Yb Pq Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma SI Y) Pd Gg X Oa TI Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A (F M I Hz V Sa De Ab)) G Gb S G (F Ya H Va Xh N (F De Ab M I Nq V Sa) A)) Ha (F S (F H A Xh N (F Ab M I Mq V Sa De) A Ya) G (F A H H A (F I Nq V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M I (F B Ea Ra B Ob U B) V Sa Af Ab) A Ya H) W (F H H A (F Mq V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra B Bd U B B) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra B Bd U B B)) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma UI Y (F (F W Eb G S VI G (F (F V Sa Rm M M Rm (F B Ea Ra B U U B)) N Va A H H A)) Ha Tb Vk Ia WI P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I Mq) N Va) G Gb S G (F Va Ui N (F I Mq V Sa Af Ab M) A Ya H)) P (F S (F Rg N (F QI V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I QI V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va Xh N (F M I Nq V Sa De Ab) A) G (F Va A H H A (F Hz V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc (F Vc G W (F Td A Rd H Td (F M Ni (F B Sh U U B Ea Ra) V Yb (F B Dk Ra Ea B Sh U) Tm) N) G Ic S) Ha XI P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb Pq Sg M Qh (F B Ea Ra B Rh U B)) N Td A Rd H A)) Ha Sc P Wc YI P)) Pd Hg Bi Oa ZI Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra B Ob U B B Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I Hz V Sa Jf Ab) A Ya) G (F A H H A (F (F B Ob U B B Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F B B Ea Ra B Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F B B Ea Ra B Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I Nq V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I Nq) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b27_47_0 : batch 134217728 788529152 805306368 cert27_47 0 56 := by decide +kernel
private theorem b27_47_56 : batch 134217728 788529152 805306368 cert27_47 56 56 := by decide +kernel
private theorem ok27_47 : checks 134217728 788529152 805306368 cert27_47 := finishBatch (joinBatch b27_47_0 b27_47_56) (by decide +kernel) (by decide +kernel)
private def Ja := C [(26,10,0,0)]
private def ES := F B Ea Ja Ja U U Ja
private def D20 := F ES V I I M M I
private def E20 := F V ES I M M I I
private def AJ := F D20 N A A H E20 A
private def Lc := C [(26,10,0,0),(12,5,0,1)]
private def BJ := F Ea Lc Ja U U Ja B
private def Jz := F I I V BJ I Se M
private def DJ := F I BJ V I I M M
private def Ot := F B Ea Lc Ja U U Ja
private def Lz := F M M I Ot V Lf I
private def GJ := F Ja B Ea Lc Ja U U
private def EJ := F I GJ V I I M M
private def Mz := F I V GJ I Se M I
private def Ib := C [(26,10,0,0),(12,5,0,0)]
private def Um := F Ib Ja U U Ja B Ea
private def Vm := F Ja U U Ja B Ea Ib
private def Nz := F M M I Um V Lb I
private def HJ := F M I I V Vm I Jc
private def G20 := F Ja U U Ja B Ea Ja
private def IJ := F M I G20 V I I M
private def Qq := F U U Ja B Ea Ib Ja
private def Oz := F I Jc M I I V Qq
private def Pz := F I M M I Qq V Lb
private def Qz := F Jc M I I V Vm I
private def Hp := F U Ja B Ea Ib Ja U
private def Mn := F Ea Ib Ja U U Ja B
private def Rz := F M M I Mn V Lb I
private def Wm := F B Ea Ib Ja U U Ja
private def Nn := F I Wm V Lb I M M
private def Sz := F M I Um V Lb I M
private def Tz := F I I V Um I Jc M
private def JJ := F Mn V I I M M I
private def Uz := F V Mn I Jc M I I
private def LJ := F V I I M M I Wm
private def Pt := F Ja B Ea Ib Ja U U
private def Vz := F Pt I Jc M I I V
private def Wz := F Hp V Lb I M M I
private def cert28_35 : Cert := ⟨9,211856437,(F (F (F (F (F (F AJ W G Yi S (F A H H A Jz N DJ) G) Ha P Hb Ia (F S G (F N Lz A H H A (F M I I V Ot I Se)) W (F A EJ N A A H Mz) G S) P) Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G (F A Tc H A (F Um I Jc M I I V) N (F Lb I M M I Vm V)) W (F N A A H (F Jc M I I V Um I) A Nz) G) P (F (F A A H HJ A IJ N) W G Yi S (F H A Oz N Pz A H) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y (F Hb Ia (F G Ty W (F (F I M M I Vm V Lb) N Xd A H Qz A) G S S) P (F G G S (F Tc H A (F I Jc M I I V Hp) N (F I M M I Hp V Lb) A) G (F A A H (F M I I V Qq I Jc) A (F M I Qq V Lb I M) N) W) Ha P) Bc) Eg X Oa X Aa X) (F X Oa X Aa (F Ma Qa Y (F (F G (F A N Rz A Tc H A) W (F (F I I V Wm I Jc M) A Nn N A A H) G S S) P (F G Yi S (F Sz A H H A Tz N) G (F JJ N A A H Uz A) W) Ha P Hb Ia) Bc Y Qa) X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X (F (F Ia (F S G Il W (F Rz N Xd A H H A) G S) P (F W G G S (F Tc H A Qz N (F M M I Vm V Lb I) A) G (F A A H Tz A (F I Um V Lb I M M) N)) Ha P Hb) Ee Y Qa Ma Qa Y) Yj X Oa) (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F Nn A H H A (F I V Wm I Jc M I) N) G (F LJ N A A H Vz A)) Ha P Hb Ia (F G (F A N (F M I Pt V Lb I M) A Tc H A) W (F (F I V Hp I Jc M I) A Wz N A A H) G S S) P)) X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia (F Il W (F H H A (F Pt V Lb I M M I) N Xd A) G S S G) P (F G S (F N (F I Mn V Lb I M M) A Tc H A A) G (F A (F V Lb I M M I Mn) N A A H (F Wm I Jc M I I V)) W G) Ha P Hb) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok28_35 : checks 268435456 1174405120 1207959552 cert28_35 := by decide +kernel
private def cert28_36 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F (F B Ea Lc B U U Ja) V I I M M I) N A A H (F V (F B Ea Lc B U U Ja) I Se M I I) A) W G G S (F A H H A Jz N (F I (F Ea Lc B U U Ja B) V Lf I M M)) G) Ha P Hb Ia (F S G (F N Lz A Ti H A A) W (F A (F I (F Ja B Ea Lc B U U) V Lf I M M) N A A H Mz) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A Nz) G) P (F (F A A H (F M I I V (F B U U Ja B Ea Ib) I Jc) A (F M I (F B U U Ja B Ea Ib) V Lb I M) N) W G G S (F H A Oz N Pz A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A Nn N Xd A H) G S S) P (F G G S (F Sz A Tc H A A N) G (F (F (F Ea Ib B U U Ja B) V Lb I M M I) N A A H Uz A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F Nn A Tc H A A N) G (F (F V Lb I M M I (F B Ea Ib B U U Ja)) N A A H Vz A)) Ha P Hb Ia (F G Lk W (F H A Wz N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok28_36 : checks 268435456 1207959552 1241513984 cert28_36 := by decide +kernel
private def Xz := F Ea Ra B Gf U Ja B
private def Yz := F Ja B Ea Ra B Ob U
private def Zz := F B Ea Ra B Rf U Ja
private def H20 := F Ja B Ea Ra B Rf U
private def AA := F M I H20 V Ac I Gc
private def BA := F B Ea Ra B Gf U Ja
private def cert28_41 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F (F B Ea Ra B Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I Xz V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F B Ea Ra B Ob U Ja) V Sa I) A Ya H A A) W (F A (F I Yz V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja B Ea Ra B) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I Yz V Sa) A Ya H A) G (F H A (F M I (F U Ja B Ea Ra B Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N (F I Gc M I Zz V Ac) A Rc H) G (F H H A AA N Nb A) W Nc) P) Y (F (F G (F A N (F Gc M I (F Ea Ra B Rf U Ja B) V Ac I) A Rc H Nb) W (F H A (F I Zz V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra B Gf U Ja B Ea) V Ac I Gc) A Rc H A A N) G (F (F Xz V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja B Ea Ra B) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I BA V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I BA) N Nb A H H A)) Ha Yd P Ia (F G (F A N AA A Rc H Nb) W (F H A (F (F U Ja B Ea Ra B Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok28_41 : checks 268435456 1375731712 1409286144 cert28_41 := by decide +kernel
private def Mk := C [(26,10,0,0),(20,8,0,0)]
private def Zh := C [(6,4,0,0),(26,10,0,0)]
private def DA := F Ob U Zh B Ea Ra B
private def Qt := F U Zh B Ea Ra B Ob
private def Di := C [(6,5,0,0),(26,10,0,0)]
private def Rt := F Di B Ea Ra B Ob U
private def Ri := C [(6,6,0,0),(26,10,0,0)]
private def Gi := C [(6,9,0,0),(26,10,0,0)]
private def GS := C [(3,9,0,0),(23,9,0,1)]
private def I20 := F Td A Rd H Td A N
private def Ip := F Vc G W I20 G Ic S
private def Mh := C [(2,4,0,0),(26,10,0,0)]
private def Ll := C [(2,6,0,0),(26,10,0,0)]
private def Ml := C [(2,9,0,0),(26,10,0,0)]
private def Mj := C [(2,5,0,0),(26,10,0,0)]
private def EA := F U Mj B Ea Ra B Ob
private def cert28_47 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F (F B Ea Ra B Ln U B) V Yb RI Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh (F Mk B Ea Ra B Rh U) V Yb Pq Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma SI Y) Pd Gg X Oa TI Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A (F M I DA V Sa De Ab)) G Gb S G (F Ya H Va A N (F De Ab M I Qt V Sa) A)) Ha (F S (F H A Xh N (F Ab M I (F Zh B Ea Ra B Ob U) V Sa De) A Ya) G (F A H H A (F I Qt V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M I (F B Ea Ra B Ob U Di) V Sa Af Ab) A Ya H) W (F H H A (F Rt V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra B Bd U Ri B) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra B Bd U Gi B)) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) (F Qj La Z Ta Rj La (F (F Ua Y Sj Ma UI Y (F (F W Eb G S VI G (F (F V Sa Rm M M Rm GS) N Va A H H A)) Ha Tb Vk Ia WI P)) Tj Aa Yg Oa Yg Aa)) Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I Rt) N Va) G Gb S G (F Va Ui N (F I Rt V Sa Af Ab M) A Ya H)) P (F S (F Rg N (F (F B Ea Ra B Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F B Ea Ra B Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va A N (F M I Qt V Sa De Ab) A) G (F Va A H H A (F DA V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc Ip Ha XI P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb Pq Sg M Qh (F B Ea Ra B Rh U Mk)) N Td A Rd H A)) Ha Sc P Wc YI P)) Pd Hg Bi Oa ZI Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra B Ob U Mh B Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh B Ea Ra B) V Sa Jf Ab) A Ya) G (F A H H A (F (F B Ob U Mh B Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll B Ea Ra B Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml B Ea Ra B Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I EA V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I EA) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b28_47_0 : batch 268435456 1577058304 1610612736 cert28_47 0 37 := by decide +kernel
private theorem b28_47_37 : batch 268435456 1577058304 1610612736 cert28_47 37 37 := by decide +kernel
private theorem ok28_47 : checks 268435456 1577058304 1610612736 cert28_47 := finishBatch (joinBatch b28_47_0 b28_47_37) (by decide +kernel) (by decide +kernel)
private def cert29_35 : Cert := ⟨9,211856437,(F (F (F (F (F (F AJ W G Yi S (F A H H A Jz N DJ) G) Ha P Hb Ia (F S G (F N Lz A H H A (F M I I V Ot I Se)) W (F A EJ N A A H Mz) G S) P) Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G (F A Tc H A (F Um I Jc M I I V) N (F Lb I M M I Vm V)) W (F N A A H (F Jc M I I V Um I) A Nz) G) P (F (F A A H HJ A IJ N) W G Yi S (F H A Oz N Pz A H) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y (F Hb Ia (F G Ty W (F (F I M M I Vm V Lb) N Xd A H Qz A) G S S) P (F G G S (F Tc H A (F I Jc M I I V Hp) N (F I M M I Hp V Lb) A) G (F A A H (F M I I V Qq I Jc) A (F M I Qq V Lb I M) N) W) Ha P) Bc) Eg X Oa X Aa X) (F X Oa X Aa (F Ma Qa Y (F (F G (F A N Rz A Tc H A) W (F (F I I V Wm I Jc M) A Nn N A A H) G S S) P (F G Yi S (F Sz A H H A Tz N) G (F JJ N A A H Uz A) W) Ha P Hb Ia) Bc Y Qa) X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X (F (F Ia (F S G Il W (F Rz N Xd A H H A) G S) P (F W G G S (F Tc H A Qz N (F M M I Vm V Lb I) A) G (F A A H Tz A (F I Um V Lb I M M) N)) Ha P Hb) Ee Y Qa Ma Qa Y) Yj X Oa) (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F Nn A H H A (F I V Wm I Jc M I) N) G (F LJ N A A H Vz A)) Ha P Hb Ia (F G (F A N (F M I Pt V Lb I M) A Tc H A) W (F (F I V Hp I Jc M I) A Wz N A A H) G S S) P)) X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia (F Il W (F H H A (F Pt V Lb I M M I) N Xd A) G S S G) P (F G S (F N (F I Mn V Lb I M M) A Tc H A A) G (F A (F V Lb I M M I Mn) N A A H (F Wm I Jc M I I V)) W G) Ha P Hb) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok29_35 : checks 536870912 2348810240 2415919104 cert29_35 := by decide +kernel
private def cert29_36 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F Ot V I I M M I) N A A H (F V Ot I Se M I I) A) W G G S (F A H H A Jz N (F I BJ V Lf I M M)) G) Ha P Hb Ia (F S G (F N Lz A Ti H A A) W (F A (F I GJ V Lf I M M) N A A H Mz) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A Nz) G) P (F (F A A H HJ A (F M I Vm V Lb I M) N) W G G S (F H A Oz N Pz A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A Nn N Xd A H) G S S) P (F G G S (F Sz A Tc H A A N) G (F (F Mn V Lb I M M I) N A A H Uz A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F Nn A Tc H A A N) G (F (F V Lb I M M I Wm) N A A H Vz A)) Ha P Hb Ia (F G Lk W (F H A Wz N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok29_36 : checks 536870912 2415919104 2483027968 cert29_36 := by decide +kernel
private def Jp := C [(25,10,0,0),(26,10,0,1)]
private def cert29_41 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F (F B Ea Ra B Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I Xz V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F B Ea Ra B Ob U Ja) V Sa I) A Ya H A A) W (F A (F I Yz V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja B Ea Ra B) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I Yz V Sa) A Ya H A) G (F H A (F M I (F U Ja B Ea Ra B Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N (F I Gc M I Zz V Ac) A Rc H) G (F H H A AA N Nb A) W Nc) P) Y (F (F G (F A N (F Gc M I (F Ea Ra B Jp U Ja B) V Ac I) A Rc H Nb) W (F H A (F I Zz V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra B Gf U Ja B Ea) V Ac I Gc) A Rc H A A N) G (F (F Xz V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja B Ea Ra B) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I BA V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I BA) N Nb A H H A)) Ha Yd P Ia (F G (F A N AA A Rc H Nb) W (F H A (F (F U Ja B Ea Ra B Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok29_41 : checks 536870912 2751463424 2818572288 cert29_41 := by decide +kernel
private def Rq := C [(26,10,0,0),(20,8,0,1)]
private def NJ := C [(6,4,0,0),(23,9,0,1)]
private def J20 := F De Ab M I NJ V Sa
private def MJ := F Ya H Va A N J20 A
private def Q20 := F V Sa Rm M M I GS
private def P20 := F Q20 N Va A H H A
private def O20 := F W Eb G S VI G P20
private def N20 := F O20 Ha Tb Vk Ia WI P
private def M20 := F Ua Y Sj Ma UI Y N20
private def L20 := F M20 Tj Aa Yg Oa Yg Aa
private def Wl := F Qj La Z Ta Rj La L20
private def cert29_47 : Cert := ⟨9,211856437,(F (F (F (F (F (F (F (F (F B Ea Ra B Ln U Rq) V Yb RI Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh (F Mk B Ea Ra B Rh U) V Yb Pq Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma SI Y) Pd Gg X Oa TI Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A (F M I DA V Sa De Ab)) G Gb S G MJ) Ha (F S (F H A Xh N (F Ab M I (F Zh B Ea Ra B Ob U) V Sa De) A Ya) G (F A H H A (F I Qt V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M I (F B Ea Ra B Ob U Di) V Sa Af Ab) A Ya H) W (F H H A (F Rt V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra B Bd U Ri B) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra B Bd U Gi B)) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I Rt) N Va) G Gb S G (F Va A N (F I (F Di B Ea Ra B Jp U) V Sa Af Ab M) A Ya H)) P (F S (F Rg N (F (F B Ea Ra B Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F B Ea Ra B Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va A N (F M I Qt V Sa De Ab) A) G (F Va A H H A (F DA V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc Ip Ha XI P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb Pq Sg M Qh (F B Ea Ra B Rh U Mk)) N Td A Rd H A)) Ha Sc P Wc YI P)) Pd Hg Bi Oa ZI Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra B Ob U Mh B Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh B Ea Ra B) V Sa Jf Ab) A Ya) G (F A H H A (F (F B Ob U Mh B Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll B Ea Ra B Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml B Ea Ra B Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I EA V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I EA) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b29_47_0 : batch 536870912 3154116608 3221225472 cert29_47 0 18 := by decide +kernel
private theorem b29_47_18 : batch 536870912 3154116608 3221225472 cert29_47 18 18 := by decide +kernel
private theorem b29_47_36 : batch 536870912 3154116608 3221225472 cert29_47 36 18 := by decide +kernel
private theorem ok29_47 : checks 536870912 3154116608 3221225472 cert29_47 := finishBatch (joinBatch (joinBatch b29_47_0 b29_47_18) b29_47_36) (by decide +kernel) (by decide +kernel)
private def Lp := F Ib Ja U U Ja Ja Ea
private def Sq := F Ja U U Ja Ja Ea Ib
private def GA := F U U Ja Ja Ea Ib Ja
private def HA := F U Ja Ja Ea Ib Ja U
private def St := F Ea Ib Ja U U Ja Ja
private def Tt := F Ja Ea Ib Ja U U Ja
private def OJ := F Ja Ja Ea Ib Ja U U
private def cert30_35 : Cert := ⟨9,211856437,(F (F (F (F (F (F AJ W G Yi S (F A H H A (F I I V (F Ea Lc Ja U U Ja Ja) I Se M) N DJ) G) Ha P Hb Ia (F S G (F N (F M M I (F Ja Ea Lc Ja U U Ja) V Lf I) A H H A (F M I I V (F Ja Ea Lc Ja U U Ja) I Se)) W (F A EJ N A A H (F I V (F Ja Ja Ea Lc Ja U U) I Se M I)) G S) P) Qa Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G (F A Tc H A (F Lp I Jc M I I V) N (F Lb I M M I Sq V)) W (F N A A H (F Jc M I I V Lp I) A (F M M I Lp V Lb I)) G) P (F (F A A H (F M I I V Sq I Jc) A IJ N) W G Yi S (F H A (F I Jc M I I V GA) N (F I M M I GA V Lb) A H) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Aa X Oa X)) Pa Xa Pa Bb Pa (F (F (F Y Qa Ma Qa Y (F Hb Ia (F G Ty W (F (F I M M I Sq V Lb) N Xd A H (F Jc M I I V Sq I) A) G S S) P (F G G S (F Tc H A (F I Jc M I I V HA) N (F I M M I HA V Lb) A) G (F A A H (F M I I V GA I Jc) A (F M I GA V Lb I M) N) W) Ha P) Bc) Eg X Oa X Aa X) (F X Oa X Aa (F Ma Qa Y (F (F G (F A N (F M M I St V Lb I) A Tc H A) W (F (F I I V Tt I Jc M) A (F I Tt V Lb I M M) N A A H) G S S) P (F G Yi S (F (F M I Lp V Lb I M) A H H A (F I I V Lp I Jc M) N) G (F JJ N A A H (F V St I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) X Aa) La Z Ta Z La)),(F (F Z La Z Ta Z (F X Aa X (F (F Ia (F S G Il W (F (F M M I St V Lb I) N Xd A H H A) G S) P (F W G G S (F Tc H A (F Jc M I I V Sq I) N (F M M I Sq V Lb I) A) G (F A A H (F I I V Lp I Jc M) A (F I Lp V Lb I M M) N)) Ha P Hb) Ee Y Qa Ma Qa Y) Yj X Oa) (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I Tt V Lb I M M) A H H A (F I V Tt I Jc M I) N) G (F LJ N A A H (F OJ I Jc M I I V) A)) Ha P Hb Ia (F G (F A N (F M I OJ V Lb I M) A Tc H A) W (F (F I V HA I Jc M I) A (F HA V Lb I M M I) N A A H) G S S) P)) X Aa X Oa X Aa)) Xa Pa Bb Pa Xa (F (F Aa X Oa X Aa (F Qa Y (F Ia (F Il W (F H H A (F OJ V Lb I M M I) N Xd A) G S S G) P (F G S (F N (F I St V Lb I M M) A Tc H A A) G (F A (F V Lb I M M I St) N A A H (F Tt I Jc M I I V)) W G) Ha P Hb) Ee Y Qa Ma) Wb) La Z Ta Z La Z))⟩
private theorem ok30_35 : checks 1073741824 4697620480 4831838208 cert30_35 := by decide +kernel
private def Ga := C [(27,11,0,0)]
private def Da := C [(26,11,0,0)]
private def L := C [(28,11,0,0)]
private def Tq := F B Ga Da B L L B
private def Ut := F B B Ga Da B L L
private def IA := F L L B B Ga Da B
private def cert30_36 : Cert := ⟨10,494331686,(F (F (F (F (F (F (F (F (F Tq Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da B L L B B) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja Tq) I Se M) N (F I (F Ea Lc Ja U U Ja Ut) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F IA Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja Ut Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja Tq Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L B B Ga Da B L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja Tq Ea Ib) I Jc) A (F M I (F Ja U U Ja Ut Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L B B Ga Da B L) Ea Ib Ja)) N (F I M M I (F U U Ja IA Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F IA Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja IA Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja Ut) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja Tq) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F Ut Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da B L L B B) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da B L L B B Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja Tq Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok30_36 : checks 1073741824 4831838208 4966055936 cert30_36 := by decide +kernel
private def Le := C [(28,11,0,0),(23,9,0,1)]
private def Uq := F B Ga Da B Le L B
private def Xe := C [(27,11,0,0),(23,9,0,1)]
private def Xm := F B Xe Da Ga B L L
private def Qg := C [(27,11,0,0),(23,9,0,0)]
private def PJ := F L L B Qg Da Ga B
private def Bg := C [(28,11,0,0),(23,9,0,0)]
private def Ec := C [(28,11,0,0),(9,4,0,1)]
private def RJ := F Ec L L B Ga Da B
private def Oc := C [(27,11,0,0),(9,4,0,1)]
private def HS := F B L L B Oc Da Ga
private def S20 := F RJ Ea Ra HS Ob U Ja
private def R20 := F Ab M I S20 V Sa I
private def QJ := F N R20 A Ya H A A
private def Vq := F L B Oc Da Ga B L
private def X20 := F Ga Da B Ec L L B
private def Mp := F Oc Da Ga B L L B
private def W20 := F Ob U Ja X20 Ea Ra Mp
private def V20 := F Ab M I W20 V Sa I
private def U20 := F A H H A V20 N Va
private def T20 := F S G G W U20 G Gb
private def TJ := F B Ga Da B Ec L L
private def UJ := F B Oc Da Ga B L L
private def B21 := F Ja TJ Ea Ra UJ Ob U
private def A21 := F I Ab M I B21 V Sa
private def Z20 := F A N A21 A Ya H A
private def VJ := F Da B Ec L L B Ga
private def JA := F Da Ga B L L B Oc
private def G21 := F U Ja VJ Ea Ra JA Ob
private def E21 := F M I G21 V Sa I Ab
private def D21 := F H A E21 N Va A H
private def Y20 := F W Eb G S Z20 G D21
private def SJ := F T20 Ha Y20 P Sb Ia P
private def Nh := C [(28,11,0,0),(9,4,0,0)]
private def Lh := C [(27,11,0,0),(9,4,0,0)]
private def IS := F B Ga Da B Nh L L
private def JS := F B Lh Da Ga B L L
private def I21 := F Ja IS Ea Ra JS Rf U
private def H21 := F M I I21 V Ac I Gc
private def WJ := F H H A H21 N Nb A
private def LS := F B Nh L L B Ga Da
private def M21 := F Nh L L B Ga Da B
private def N21 := F B L L B Lh Da Ga
private def L21 := F M21 Ea Ra N21 Rf U Ja
private def J21 := F I L21 V Ac I Gc M
private def XJ := F H A J21 N Nb A H
private def Q21 := F Ga B L L B Qg Da
private def R21 := F Bg L L B Ga Da B
private def P21 := F Ra Q21 Gf U Ja R21 Ea
private def O21 := F M I P21 V Ac I Gc
private def YJ := F O21 A Rc H A A N
private def W21 := F Ga B L L B Lh Da
private def V21 := F Rf U Ja LS Ea Ra W21
private def U21 := F I V21 V Ac I Gc M
private def T21 := F H H A U21 N Nb A
private def S21 := F Nc G S S G T21 W
private def ZJ := F P Zj Ha S21 P Oe Ia
private def Z21 := F L B Ga Da B Bg L
private def A22 := F L B Qg Da Ga B L
private def Y21 := F Z21 Ea Ra A22 Gf U Ja
private def X21 := F I Y21 V Ac I Gc M
private def AK := F X21 A Rc H A A N
private def BK := F Qg Da Ga B L L B
private def D22 := F U Ja IS Ea Ra JS Rf
private def B22 := F D22 V Ac I Gc M I
private def DK := F H A B22 N Nb A H
private def cert30_41 : Cert := ⟨10,494331686,(F (F (F (F (F (F (F (F (F Uq Ea Ra Xm Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra PJ Gf U Ja (F B B Ga Da B Bg L)) V Sa I M M)) G) Ha Tb Hb Ia (F S G QJ W (F A (F I (F Ja (F B B Ga Da B Ec L) Ea Ra Vq Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma SJ Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S (F Nb A N (F I Gc M I (F (F L L B Ga Da B Nh) Ea Ra (F L L B Lh Da Ga B) Jp U Ja) V Ac) A Rc H) G WJ W Nc) P) Y (F (F G (F A N (F Gc M I (F Ea Ra (F Da Ga B L L B Lh) Jp U Ja LS) V Ac I) A Rc H Nb) W XJ G Zd S) P (F Nc G S YJ G (F (F (F Ea Ra PJ Gf U Ja (F B B Ga Da B Bg L)) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma ZJ Y (F (F W Nc G S AK G (F (F V Ac I Gc M I (F (F Ga Da B Bg L B B) Ea Ra BK Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G (F A N (F M I (F Ja (F L L B Ga Da B Nh) Ea Ra (F L L B Lh Da Ga B) Jp U) V Ac I Gc) A Rc H Nb) W DK G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok30_41 : checks 1073741824 5502926848 5637144576 cert30_41 := by decide +kernel
private def Wi := C [(28,11,0,0),(20,8,0,1)]
private def L22 := F B Ga Da B Wi L L
private def Nk := C [(27,11,0,0),(20,8,0,1)]
private def MS := F B Nk Da Ga B Wi L
private def J22 := F L22 Ea Ra MS Ln U Rq
private def N22 := F B Nk Da B Wi L L
private def M22 := F N22 U U MS Oq Ra Ea
private def I22 := F J22 V Yb M22 Wk M I
private def H22 := F I22 N Uc A Hc H A
private def G22 := F H22 W Ub G Rb S G
private def Pe := C [(27,11,0,0),(20,8,0,0)]
private def Qe := C [(28,11,0,0),(20,8,0,0)]
private def NS := F L B Pe Da B Qe L
private def S22 := F L B Pe Da Ga B Qe
private def R22 := F Mk NS Ea Ra S22 Rh U
private def U22 := F L L Pe Da Ga B Qe
private def T22 := F Ea NS U U U22 Lj Ra
private def Q22 := F Qh R22 V Yb T22 Sg M
private def P22 := F A Q22 N Uc A Hc H
private def O22 := F S Ub G W P22 G Rb
private def E22 := F G22 Ha Mc P Ia O22 P
private def Yc := C [(27,11,0,0),(6,3,0,1)]
private def Zc := C [(28,11,0,0),(6,3,0,1)]
private def OS := F Yc Da B Zc L L B
private def A23 := F Yc Da Ga B Zc L B
private def Z22 := F Bf U U OS Ea Ra A23
private def PS := F Yc Da Ga Zc L L B
private def QS := F Yc Da Ga B Zc L L
private def B23 := F Eh Ra Ea PS Bf U QS
private def Y22 := F Pf M Qf Z22 V Yb B23
private def X22 := F A Hc H A Y22 N Uc
private def W22 := F S Ub G W X22 G Rb
private def RS := F Da B Zc L L B Yc
private def I23 := F Da Ga B Zc L B Yc
private def H23 := F U U RS Ea Ra I23 Bf
private def L23 := F Da Ga B Zc L L Yc
private def J23 := F Ra Ea RS U U L23 Eh
private def G23 := F M Qf H23 V Yb J23 Pf
private def E23 := F H A G23 N Uc A Hc
private def D23 := F W Ub G Rb S G E23
private def V22 := F W22 Ha D23 P Jd Ia Mc
private def EK := F E22 Ua Og Y Ma V22 Y
private def GK := F L L B Yc Da Ga Zc
private def HK := F Zc L L Yc Da Ga B
private def M23 := F L L B Yc Da B Zc
private def IK := F U M23 Ea Ra HK Bf U
private def SS := F L B Yc Da B Zc L
private def Q23 := F L L Yc Da Ga B Zc
private def P23 := F Ea SS U U Q23 Eh Ra
private def S23 := F L B Yc Da Ga B Zc
private def R23 := F SS Ea Ra S23 Bf U U
private def O23 := F P23 Pf M Qf R23 V Yb
private def N23 := F Uc A Hc H A O23 N
private def JK := F S G N23 W Ub G Rb
private def W23 := F Bf U U OS Ea Ra QS
private def Xl := C [(27,10,0,0),(6,3,0,1)]
private def X23 := F Eh Ra Ea PS Bf U Xl
private def V23 := F W23 V Yb X23 Tm M Qf
private def U23 := F A V23 N Uc A Hc H
private def T23 := F G U23 W Ub G Rb S
private def LK := F Ia Mc P Ha T23 P Jd
private def MK := F L B Ga Da B Ec L
private def NK := F B Ec L L B Ga Da
private def OK := F Ga B L L B Oc Da
private def PK := F L L B Oc Da Ga B
private def QK := F B L L B Xe Da Ga
private def Z23 := F Di MK Ea Ra Vq Ob U
private def Y23 := F V Sa Af Ab M I Z23
private def RK := F A H H A Y23 N Va
private def D24 := F L L B Ga Da B Le
private def E24 := F L L B Xe Da Ga B
private def B24 := F D24 Ea Ra E24 Bd U Ri
private def A24 := F B24 V Sa Dh Ab M I
private def SK := F Rg N A24 A Ya H A
private def H24 := F Ob U Zh VJ Ea Ra JA
private def G24 := F H24 V Sa De Ab M I
private def TK := F Va A H H A G24 N
private def Ah := C [(28,11,0,0),(6,3,0,0)]
private def Bh := C [(27,11,0,0),(6,3,0,0)]
private def O24 := F B Ah L L B Bh Da
private def P24 := F Ga B Ah L B Bh Da
private def N24 := F Sh U U O24 Ea Ra P24
private def R24 := F Ga Ah L L B Bh Da
private def S24 := F Ga B Ah L L Bh Da
private def Q24 := F Dk Ra Ea R24 Sh U S24
private def M24 := F Ni N24 V Yb Q24 Ei M
private def L24 := F Rd H A M24 N Td A
private def J24 := F Vc G Ic S G L24 W
private def I24 := F Sc Ip Ha J24 P Wc Ia
private def TS := F Pe Da B Qe L L B
private def Y24 := F Pe Da Ga B Qe L L
private def X24 := F Ea TS U U Y24 Lj Ra
private def A25 := F Pe Da Ga B Qe L B
private def Z24 := F TS Ea Ra A25 Rh U Mk
private def W24 := F V Yb X24 Sg M Qh Z24
private def V24 := F W24 N Td A Rd H A
private def U24 := F W Vc G Ic S G V24
private def US := F B Pe Da B Qe L L
private def H25 := F B Pe Da Ga B Qe L
private def G25 := F U U US Ea Ra H25 Rh
private def J25 := F L Pe Da Ga B Qe L
private def I25 := F Ra Ea US Rh U J25 Lj
private def E25 := F G25 V Yb I25 Sg M Qh
private def D25 := F H A E25 N Td A Rd
private def B25 := F Vc G W D25 G Ic S
private def T24 := F U24 Ha Sc P Wc B25 P
private def UK := F Ua Xg Y Ma I24 Y T24
private def L25 := F B Bh Da B Ah L L
private def WK := F L Bh Da Ga B Ah L
private def VK := F U L25 Ea Ra WK Sh U
private def XK := F B Bh Da Ga Ah L L
private def P25 := F Ra JA Ob U Mh NK Ea
private def O25 := F I P25 V Sa Jf Ab M
private def N25 := F N Va A H H A O25
private def M25 := F G W N25 G Gb S G
private def T25 := F Ob U Mh VJ Ea Ra JA
private def S25 := F M I T25 V Sa Jf Ab
private def R25 := F H A Qi N S25 A Ya
private def W25 := F OK Ob U Mh RJ Ea Ra
private def V25 := F W25 V Sa Jf Ab M I
private def U25 := F A H H A V25 N Va
private def Q25 := F G S R25 G U25 W Eb
private def YK := F Ia P M25 Ha Q25 P Sb
private def ZK := F Da Ga B L L B Xe
private def Y25 := F U Mj MK Ea Ra Vq Ob
private def X25 := F I Y25 V Sa Zg Ab M
private def AL := F A Ak N X25 A Ya H
private def cert30_47 : Cert := ⟨10,494331686,(F (F (F EK Pd Gg X Oa (F (F (F (F (F V Yb (F Ra Ea GK Bf U HK Eh) Pf M Qf IK) N Uc A Hc H A) G Rb S Ub G W) P JK Ha Mc P Jd) Y Wg Ma Y LK Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P (F W (F N Va A H H A (F M I (F Ob U Zh TJ Ea Ra UJ) V Sa De Ab)) G Gb S G MJ) Ha (F S (F H A Xh N (F Ab M I (F Zh MK Ea Ra Vq Ob U) V Sa De) A Ya) G (F A H H A (F I (F U Zh (F Ga Da B Ec L B B) Ea Ra Mp Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M I (F NK Ea Ra OK Ob U Di) V Sa Af Ab) A Ya H) W (F H H A (F (F Di (F L B B Ga Da B Ec) Ea Ra PK Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra QK Bd U Ri (F L B B Ga Da B Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L B Xe Da B B L) Bd U Gi Uq)) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W RK G Gb S G (F Va A N (F I (F Di RJ Ea Ra HS Jp U) V Sa Af Ab M) A Ya H)) P (F S SK G (F H A (F Sa Pg M M I (F Uq Ea Ra Xm Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F (F Ya H Va A N (F M I (F U Zh TJ Ea Ra UJ Jp) V Sa De Ab) A) G TK W Eb G S)))) Tf Z Ta Z La (F UK Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni VK V Yb (F Ea XK Sh U WK Dk Ra))) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma YK Y (F P (F Eb G S (F N (F (F Ll Uq Ea Ra Xm Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da B Le L B B Ga) Ea Ra ZK Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F AL W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da B Ec L B B) Ea Ra Mp Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b30_47_0 : batch 1073741824 6308233216 6442450944 cert30_47 0 27 := by decide +kernel
private theorem b30_47_27 : batch 1073741824 6308233216 6442450944 cert30_47 27 27 := by decide +kernel
private theorem b30_47_54 : batch 1073741824 6308233216 6442450944 cert30_47 54 27 := by decide +kernel
private theorem ok30_47 : checks 1073741824 6308233216 6442450944 cert30_47 := finishBatch (joinBatch (joinBatch b30_47_0 b30_47_27) b30_47_54) (by decide +kernel) (by decide +kernel)
private def Db := C [(29,11,0,0)]
private def Xk := F B Ga Da B L L Db
private def LA := F Ga Da B L L Db B
private def Yl := F Db B Ga Da B L L
private def On := F L L Db B Ga Da B
private def MA := F L Db B Ga Da B L
private def cert31_36 : Cert := ⟨10,494331686,(F (F (F (F (F (F (F (F (F Xk Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F LA Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja Xk) I Se M) N (F I (F Ea Lc Ja U U Ja Yl) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F On Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja Yl Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja Xk Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja MA Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja Xk Ea Ib) I Jc) A (F M I (F Ja U U Ja Yl Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja MA Ea Ib Ja)) N (F I M M I (F U U Ja On Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F On Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja On Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja Yl) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja Xk) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F Yl Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F LA Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da B L L Db B Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja Xk Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok31_36 : checks 2147483648 9663676416 9932111872 cert31_36 := by decide +kernel
private def Z25 := F Db B Ga Da B Bg L
private def NA := F Ea Ra PJ Gf U Ja Z25
private def A26 := F I Gc M I I V Ac
private def Pn := F Nb A N A26 A Rc H
private def B26 := F Gc M I I V Ac I
private def Qn := F A N B26 A Rc H Nb
private def D26 := F M I I V Ac I Gc
private def Rn := F A N D26 A Rc H Nb
private def cert31_41 : Cert := ⟨10,494331686,(F (F (F (F (F (F (F (F (F Uq Ea Ra Xm Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I NA V Sa I M M)) G) Ha Tb Hb Ia (F S G QJ W (F A (F I (F Ja (F Db B Ga Da B Ec L) Ea Ra Vq Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma SJ Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G WJ W Nc) P) Y (F (F G Qn W XJ G Zd S) P (F Nc G S YJ G (F (F NA V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma ZJ Y (F (F W Nc G S AK G (F (F V Ac I Gc M I (F (F Ga Da B Bg L Db B) Ea Ra BK Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W DK G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok31_41 : checks 2147483648 11005853696 11274289152 cert31_41 := by decide +kernel
private def G26 := F M I NJ V Sa De Ab
private def E26 := F N Va A H H A G26
private def Sn := F W E26 G Gb S G MJ
private def H26 := F Ab M I NJ V Sa De
private def Tn := F H A Xh N H26 A Ya
private def Un := C [(6,4,0,0),(29,11,0,0)]
private def Vn := C [(6,5,0,0),(29,11,0,0)]
private def Wn := C [(6,6,0,0),(29,11,0,0)]
private def Xn := C [(6,9,0,0),(29,11,0,0)]
private def J26 := C [(6,5,0,0),(2,1,0,0),(23,9,0,1)]
private def I26 := F I J26 V Sa Af Ab M
private def Yn := F Va A N I26 A Ya H
private def L26 := C [(6,10,0,0),(2,1,0,0),(29,11,0,0)]
private def N26 := C [(6,4,0,0),(2,1,0,0),(23,9,0,1)]
private def M26 := F M I N26 V Sa De Ab
private def Zl := F Ya H Va A N M26 A
private def Zn := C [(2,6,0,0),(29,11,0,0)]
private def Ao := C [(2,5,0,0),(29,11,0,0)]
private def cert31_47 : Cert := ⟨10,494331686,(F (F (F EK Pd Gg X Oa (F (F (F (F (F V Yb (F Ra Ea GK Bf U HK Eh) Pf M Qf IK) N Uc A Hc H A) G Rb S Ub G W) P JK Ha Mc P Jd) Y Wg Ma Y LK Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da B Ec L Un B) Ea Ra Mp Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F (F A Ui N (F M I (F NK Ea Ra OK Ob U Di) V Sa Af Ab) A Ya H) W (F H H A (F (F Di (F L Vn B Ga Da B Ec) Ea Ra PK Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra QK Bd U Ri (F L Wn B Ga Da B Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L B Xe Da Xn B L) Bd U Gi Uq)) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W RK G Gb S G Yn) P (F S SK G (F H A (F Sa Pg M M I (F (F B Ga Da B Le L L26) Ea Ra Xm Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G TK W Eb G S)))) Tf Z Ta Z La (F UK Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni VK V Yb (F Ea XK Sh U WK Dk Ra))) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma YK Y (F P (F Eb G S (F N (F (F Ll (F B Ga Da B Le L Zn) Ea Ra Xm Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da B Le L B B Ga) Ea Ra ZK Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F AL W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da B Ec L Ao B) Ea Ra Mp Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b31_47_0 : batch 2147483648 12616466432 12884901888 cert31_47 0 25 := by decide +kernel
private theorem b31_47_25 : batch 2147483648 12616466432 12884901888 cert31_47 25 25 := by decide +kernel
private theorem b31_47_50 : batch 2147483648 12616466432 12884901888 cert31_47 50 25 := by decide +kernel
private theorem ok31_47 : checks 2147483648 12616466432 12884901888 cert31_47 := finishBatch (joinBatch (joinBatch b31_47_0 b31_47_25) b31_47_50) (by decide +kernel) (by decide +kernel)
private def cert32_36 : Cert := ⟨10,494331686,(F (F (F (F (F (F (F (F (F Xk Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F LA Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja Xk) I Se M) N (F I (F Ea Lc Ja U U Ja Yl) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F On Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja Yl Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja Xk Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja MA Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja Xk Ea Ib) I Jc) A (F M I (F Ja U U Ja Yl Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja MA Ea Ib Ja)) N (F I M M I (F U U Ja On Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F On Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja On Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja Yl) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja Xk) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F Yl Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F LA Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da B L L Db B Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja Xk Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok32_36 : checks 4294967296 19327352832 19864223744 cert32_36 := by decide +kernel
private def cert32_41 : Cert := ⟨10,494331686,(F (F (F (F (F (F (F (F (F (F B Ga Da B Le L Db) Ea Ra Xm Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I NA V Sa I M M)) G) Ha Tb Hb Ia (F S G QJ W (F A (F I (F Ja (F Db B Ga Da B Ec L) Ea Ra Vq Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma SJ Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G WJ W Nc) P) Y (F (F G Qn W XJ G Zd S) P (F Nc G S YJ G (F (F NA V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma ZJ Y (F (F W Nc G S AK G (F (F V Ac I Gc M I (F (F Ga Da B Bg L Db B) Ea Ra BK Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W DK G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem b32_41_0 : batch 4294967296 22011707392 22548578304 cert32_41 0 25 := by decide +kernel
private theorem b32_41_25 : batch 4294967296 22011707392 22548578304 cert32_41 25 25 := by decide +kernel
private theorem ok32_41 : checks 4294967296 22011707392 22548578304 cert32_41 := finishBatch (joinBatch b32_41_0 b32_41_25) (by decide +kernel) (by decide +kernel)
private def P26 := C [(6,5,0,0),(23,9,0,1)]
private def O26 := F M I P26 V Sa Af Ab
private def Np := F A Ui N O26 A Ya H
private def Ok := C [(6,10,0,0),(29,11,0,0)]
private def Vt := C [(27,10,0,0),(6,3,0,0)]
private def Op := C [(2,10,0,0),(29,11,0,0)]
private def cert32_47 : Cert := ⟨10,494331686,(F (F (F EK Pd Gg X Oa (F (F (F (F (F V Yb (F Ra Ea GK Bf U Xl Eh) Pf M Qf IK) N Uc A Hc H A) G Rb S Ub G W) P JK Ha Mc P Jd) Y Wg Ma Y LK Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da B Ec L Un B) Ea Ra Mp Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F Np W (F H H A (F (F Di (F L Vn B Ga Da B Ec) Ea Ra PK Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra QK Bd U Ri (F L Wn B Ga Da B Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L B Xe Da Xn B L) Bd U Gi (F B Ga Da B Le L Ok))) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W RK G Gb S G Yn) P (F S SK G (F H A (F Sa Pg M M I (F (F B Ga Da B Le L Ok) Ea Ra Xm Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G TK W Eb G S)))) Tf Z Ta Z La (F UK Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni VK V Yb (F Ea XK Sh U Vt Dk Ra))) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma YK Y (F P (F Eb G S (F N (F (F Ll (F B Ga Da B Le L Zn) Ea Ra Xm Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da B Le L Op B Ga) Ea Ra ZK Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F AL W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da B Ec L Ao B) Ea Ra Mp Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b32_47_0 : batch 4294967296 25232932864 25769803776 cert32_47 0 12 := by decide +kernel
private theorem b32_47_12 : batch 4294967296 25232932864 25769803776 cert32_47 12 12 := by decide +kernel
private theorem b32_47_24 : batch 4294967296 25232932864 25769803776 cert32_47 24 12 := by decide +kernel
private theorem b32_47_36 : batch 4294967296 25232932864 25769803776 cert32_47 36 12 := by decide +kernel
private theorem b32_47_48 : batch 4294967296 25232932864 25769803776 cert32_47 48 12 := by decide +kernel
private theorem ok32_47 : checks 4294967296 25232932864 25769803776 cert32_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch b32_47_0 b32_47_12) b32_47_24) b32_47_36) b32_47_48) (by decide +kernel) (by decide +kernel)
private def Q := C [(30,12,0,0)]
private def R := C [(29,12,0,0)]
private def E := C [(31,12,0,0)]
private def BL := F B Q R B E E B
private def Wq := F Q B E E B Q R
private def DL := F B Q R Q B E E
private def T26 := F E E B Q R B E
private def Th := C [(30,12,0,0),(12,5,0,1)]
private def U26 := F Th R Q B E E B
private def S26 := F T26 Ga Da U26 L L Db
private def R26 := F Ea Lc Ja U U Ja S26
private def Q26 := F I I V R26 I Se M
private def VS := F Q R B E E E B
private def Y26 := F B E E B Q R Q
private def X26 := F Db VS Ga Da Y26 L L
private def W26 := F Ea Lc Ja U U Ja X26
private def V26 := F I W26 V Lf I M M
private def EL := F A H H A Q26 N V26
private def OA := F E E E B Q R B
private def E27 := F B Th R Q B E E
private def D27 := F L L Db OA Ga Da E27
private def B27 := F D27 Ea Lc Ja U U Ja
private def A27 := F M M I B27 V Lf I
private def Z26 := F N A27 A Ti H A A
private def XS := F B E E E B Q R
private def J27 := F E B Q R Q B E
private def WS := F Db XS Ga Da J27 L L
private def I27 := F Ja WS Ea Lc Ja U U
private def H27 := F I I27 V Lf I M M
private def PA := F B Q R B E E E
private def O27 := F Q B E E B Th R
private def N27 := F PA Ga Da O27 L L Db
private def M27 := F Ja N27 Ea Lc Ja U U
private def L27 := F I V M27 I Se M I
private def G27 := F A H27 N A A H L27
private def GLtree := F S G Z26 W G27 G S
private def Je := C [(30,12,0,0),(12,5,0,0)]
private def T27 := F E B Je R Q B E
private def S27 := F L Db XS Ga Da T27 L
private def R27 := F Ib Ja U U Ja S27 Ea
private def Q27 := F M M I R27 V Lb I
private def P27 := F N Xd A H H A Q27
private def HL := F S S G Jk W P27 G
private def Ai := C [(30,12,0,0),(26,10,0,0)]
private def W27 := F B Ai R Q B E E
private def V27 := F OA Ga Da W27 L L Db
private def U27 := F Ja U U Ja V27 Ea Ib
private def IL := F M I I V U27 I Jc
private def Bo := C [(31,12,0,0),(12,5,0,0)]
private def JL := F E E B Q R B Bo
private def Z27 := F B E E B Je R Q
private def Y27 := F L L Db VS Ga Da Z27
private def X27 := F U U Ja Y27 Ea Ib Ja
private def LL := F I M M I X27 V Lb
private def L28 := F E B Q R B E E
private def M28 := F R Q B E E B Je
private def J28 := F L L Db L28 Ga Da M28
private def I28 := F J28 Ea Ib Ja U U Ja
private def H28 := F I I28 V Lb I M M
private def G28 := F H A H28 N Xd A H
private def E28 := F G Vj W G28 G S S
private def S28 := F B Je R Q B E E
private def R28 := F L L Db OA Ga Da S28
private def Q28 := F Ib Ja U U Ja R28 Ea
private def P28 := F M I Q28 V Lb I M
private def O28 := F P28 A Tc H A A N
private def V28 := F Ea Ib Ja U U Ja WS
private def U28 := F V28 V Lb I M M I
private def Z28 := F Q B E E B Ai R
private def Y28 := F PA Ga Da Z28 L L Db
private def X28 := F Ea Ib Ja U U Ja Y28
private def W28 := F V X28 I Jc M I I
private def T28 := F U28 N A A H W28 A
private def N28 := F G G S O28 G T28 W
private def D28 := F E28 P N28 Ha P Hb Ia
private def B28 := F Ma Qa Y D28 Bc Y Qa
private def A28 := F X Oa X Aa B28 Dc Aa
private def ML := F Z A28 La Z Ta Z La
private def M29 := F Q B E E B Je R
private def L29 := F Db PA Ga Da M29 L L
private def J29 := F L29 Ea Ib Ja U U Ja
private def I29 := F I J29 V Lb I M M
private def H29 := F I29 A Tc H A A N
private def R29 := F R Q B E E B Q
private def Q29 := F Ga Da R29 L L Db PA
private def P29 := F Q29 Ea Ib Ja U U Ja
private def O29 := F V Lb I M M I P29
private def V29 := F E B Ai R Q B E
private def U29 := F Da V29 L L Db OA Ga
private def T29 := F Ja U29 Ea Ib Ja U U
private def S29 := F T29 I Jc M I I V
private def N29 := F O29 N A A H S29 A
private def G29 := F W G G S H29 G N29
private def B30 := F R B E E E B Q
private def D30 := F E E B Je R Q B
private def A30 := F B30 Ga Da D30 L L Db
private def Z29 := F U Ja A30 Ea Ib Ja U
private def Y29 := F Z29 V Lb I M M I
private def X29 := F H A Y29 N Xd A H
private def W29 := F G Lk W X29 G S S
private def E29 := F G29 Ha P Hb Ia W29 P
private def D29 := F Ee Y Qa Ma Qa Y E29
private def B29 := F D29 Wb Aa X Oa X Aa
private def A29 := F Z La Z Ta Z La B29
private def NL := F A29 Xa Pa Bb Pa Xa Yh
private def cert33_36 : Cert := ⟨11,10380965401,(F (F (F (F (F (F (F (F (F (F BL Ga Da Wq L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da DL L L Db (F E B B Q R B E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S EL G) Ha P Hb Ia GLtree P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F HL P (F (F A A H IL A (F M I (F Ja U U Ja (F Db BL Ga Da Wq L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db JL Ga Da (F Je R Q B E E B) L) Ea Ib Ja)) N LL A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa ML),NL⟩
private theorem ok33_36 : checks 8589934592 38654705664 39728447488 cert33_36 := by decide +kernel
private def Ld := C [(31,12,0,0),(23,9,0,1)]
private def Wt := F B Q R B Ld E E
private def Ed := C [(30,12,0,0),(23,9,0,1)]
private def OL := F Q B E E B Ed R
private def Te := C [(30,12,0,0),(23,9,0,0)]
private def Ye := C [(31,12,0,0),(23,9,0,0)]
private def Xq := F Q R B Ye E E B
private def Pb := C [(31,12,0,0),(9,4,0,1)]
private def Xt := F Pb E E B Q R B
private def Xb := C [(30,12,0,0),(9,4,0,1)]
private def Yt := F B Xb R Q B E E
private def Yq := F Q R B Pb E E B
private def Zt := F B E E E Xb R Q
private def QA := F B Pb E E B Q R
private def RA := F E B Xb R Q B E
private def Au := F Q B E E E Xb R
private def Am := C [(30,11,0,0),(9,4,0,1)]
private def Bu := F E E B Q R B Pb
private def SA := F Xb R Q B E E B
private def TA := F E E E Xb R Q B
private def Zq := F Q Pb E E B Q R
private def Du := F R B Pb E E B Q
private def Df := C [(31,12,0,0),(9,4,0,0)]
private def Gh := C [(30,12,0,0),(9,4,0,0)]
private def UA := F E E Gh R Q B E
private def VA := F Ye E E B Q R B
private def WA := F Q B E E B Te R
private def XA := F B Q R B Ye E E
private def YA := F E Te R Q B E E
private def cert33_41 : Cert := ⟨11,10380965401,(F (F (F (F (F (F (F (F (F (F Wt Ga Da OL Le L Db) Ea Ra (F (F B Ed R Q B E E) Xe Da Ga (F E E B Q R B Ld) L L) Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra (F L L (F Te R Q B E E B) Qg Da Ga (F E B Q R B Ye E)) Gf U Ja (F Db Xq Ga Da (F B E E B Te R Q) Bg L)) V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F (F Ec L L Xt Ga Da Yt) Ea Ra (F Yq L L Zt Oc Da Ga) Ob U Ja) V Sa I) A Ya H A A) W (F A (F I (F Ja (F Db QA Ga Da RA Ec L) Ea Ra (F L Au Oc Da Ga Yq L) Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja (F Ga Da Au Ec L L Yq) Ea Ra (F Oc Da Ga (F E E B Q R Q Pb) L L Am)) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I (F Ja (F Bu Ga Da SA Ec L L) Ea Ra (F TA Oc Da Ga Zq L L) Ob U) V Sa) A Ya H A) G (F H A (F M I (F U Ja (F Da Yt Ec L L Bu Ga) Ea Ra (F Da Ga Du L L TA Oc) Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G (F H H A (F M I (F Ja (F (F B Q R B Df E E) Ga Da (F Q B E E B Gh R) Nh L L) Ea Ra (F (F E Gh R Q B E E) Lh Da Ga (F E E B Q R Q Df) L L) Rf U) V Ac I Gc) N Nb A) W Nc) P) Y (F (F G Qn W (F H A (F I (F (F Nh L L (F E B Q R B Df E) Ga Da (F R Q B E E B Gh)) Ea Ra (F (F B Df E E B Q R) L L UA Lh Da Ga) Rf U Ja) V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra (F Ga Xq L L (F B E E E Te R Q) Qg Da) Gf U Ja (F Bg L L VA Ga Da (F B Te R Q B E E)) Ea) V Ac I Gc) A Rc H A A N) G (F (F (F Ea Ra (F L L WA Qg Da Ga Xq) Gf U Ja (F Db (F B Ye E E B Q R) Ga Da (F E B Te R Q B E) Bg L)) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja (F UA Nh L L (F Df E E B Q R B) Ga Da) Ea Ra (F Ga (F Q R Q Df E E B) L L (F B E E E Gh R Q) Lh Da)) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I (F (F L XA Ga Da WA Bg L) Ea Ra (F L YA Qg Da Ga (F E E B Q R B Ye) L) Gf U Ja) V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I (F (F Ga Da (F R Q B E E B Te) Bg L Db XA) Ea Ra (F Qg Da Ga VA L L YA) Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W (F H A (F (F U Ja (F (F R B Df E E B Q) Ga Da (F E E B Gh R Q B) Nh L L) Ea Ra (F (F R Q B E E E Gh) Lh Da Ga (F B Q R Q Df E E) L L) Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem b33_41_0 : batch 8589934592 44023414784 45097156608 cert33_41 0 71 := by decide +kernel
private theorem b33_41_71 : batch 8589934592 44023414784 45097156608 cert33_41 71 71 := by decide +kernel
private theorem ok33_41 : checks 8589934592 44023414784 45097156608 cert33_41 := finishBatch (joinBatch b33_41_0 b33_41_71) (by decide +kernel) (by decide +kernel)
private def Hh := C [(30,12,0,0),(20,8,0,1)]
private def Ih := C [(31,12,0,0),(20,8,0,1)]
private def YS := F B Hh R Q Ih E E
private def P30 := F Q B Ih E E Hh R
private def O30 := F YS Ga Da P30 Wi L L
private def R30 := F E Hh R Q B Ih E
private def S30 := F E E B Hh R Q Ih
private def Q30 := F R30 Nk Da Ga S30 Wi L
private def N30 := F O30 Ea Ra Q30 Ln U Rq
private def V30 := F R Q Ih E E B Hh
private def W30 := F Ih E E Hh R Q B
private def U30 := F V30 Nk Da W30 Wi L L
private def Y30 := F R Q B Ih E E Hh
private def X30 := F Y30 Nk Da Ga YS Wi L
private def T30 := F U30 U U X30 Oq Ra Ea
private def M30 := F N30 V Yb T30 Wk M I
private def L30 := F M30 N Uc A Hc H A
private def J30 := F L30 W Ub G Rb S G
private def Md := C [(31,12,0,0),(20,8,0,0)]
private def Nd := C [(30,12,0,0),(20,8,0,0)]
private def ZS := F Q Md E E B Nd R
private def G31 := F E E Nd R Q B Md
private def E31 := F L ZS Pe Da G31 Qe L
private def I31 := F Q B Md E E Nd R
private def J31 := F Nd R Q Md E E B
private def H31 := F L I31 Pe Da Ga J31 Qe
private def D31 := F Mk E31 Ea Ra H31 Rh U
private def N31 := F E E B Nd R Q Md
private def O31 := F Nd R Q B Md E E
private def M31 := F L N31 Pe Da O31 Qe L
private def P31 := F L L Pe Da Ga ZS Qe
private def L31 := F Ea M31 U U P31 Lj Ra
private def B31 := F Qh D31 V Yb L31 Sg M
private def A31 := F A B31 N Uc A Hc H
private def Z30 := F S Ub G W A31 G Rb
private def I30 := F J30 Ha Mc P Ia Z30 P
private def Pc := C [(31,12,0,0),(6,3,0,1)]
private def Qc := C [(30,12,0,0),(6,3,0,1)]
private def AT := F Q B Pc E E Qc R
private def BT := F Qc R Q Pc E E B
private def V31 := F Yc Da AT Zc L L BT
private def Eu := F E E B Qc R Q Pc
private def DT := F Qc R Q B Pc E E
private def W31 := F Yc Da Ga Eu Zc L DT
private def U31 := F Bf U U V31 Ea Ra W31
private def ZA := F Q Pc E E B Qc R
private def Y31 := F Yc Da Ga Zc L L ZA
private def Z31 := F E Qc R Q Pc E E
private def AB := F Yc Da Ga Z31 Zc L L
private def X31 := F Eh Ra Ea Y31 Bf U AB
private def T31 := F Pf M Qf U31 V Yb X31
private def S31 := F A Hc H A T31 N Uc
private def R31 := F S Ub G W S31 G Rb
private def H32 := F E Qc R Q B Pc E
private def G32 := F Da H32 Zc L L Eu Yc
private def J32 := F R Q Pc E E B Qc
private def QL := F Pc E E Qc R Q B
private def I32 := F Da Ga J32 Zc L QL Yc
private def E32 := F U U G32 Ea Ra I32 Bf
private def N32 := F R Q B Pc E E Qc
private def RL := F B Qc R Q Pc E E
private def M32 := F Da N32 Zc L L RL Yc
private def P32 := F Pc E E B Qc R Q
private def O32 := F Da Ga P32 Zc L L Yc
private def L32 := F Ra Ea M32 U U O32 Eh
private def D32 := F M Qf E32 V Yb L32 Pf
private def B32 := F H A D32 N Uc A Hc
private def A32 := F W Ub G Rb S G B32
private def Q31 := F R31 Ha A32 P Jd Ia Mc
private def H30 := F I30 Ua Og Y Ma Q31 Y
private def W32 := F L L ZA Yc Da Ga Zc
private def V32 := F Ra Ea W32 Bf U Xl Eh
private def Z32 := F B Pc E E Qc R Q
private def Y32 := F L L BT Yc Da Z32 Zc
private def B33 := F E B Qc R Q Pc E
private def A33 := F Zc L L Yc Da Ga B33
private def X32 := F U Y32 Ea Ra A33 Bf U
private def U32 := F V Yb V32 Pf M Qf X32
private def T32 := F U32 N Uc A Hc H A
private def S32 := F T32 G Rb S Ub G W
private def I33 := F L RL Yc Da AT Zc L
private def J33 := F L L Yc Da Ga Eu Zc
private def H33 := F Ea I33 U U J33 Eh Ra
private def M33 := F L Eu Yc Da DT Zc L
private def N33 := F L QL Yc Da Ga ZA Zc
private def L33 := F M33 Ea Ra N33 Bf U U
private def G33 := F H33 Pf M Qf L33 V Yb
private def E33 := F Uc A Hc H A G33 N
private def D33 := F S G E33 W Ub G Rb
private def R32 := F S32 P D33 Ha Mc P Jd
private def T33 := F Yc Da QL Zc L L ZA
private def U33 := F Yc Da Ga RL Zc L L
private def S33 := F Bf U U T33 Ea Ra U33
private def W33 := F Yc Da Ga Zc L L Eu
private def V33 := F Eh Ra Ea W33 Bf U Xl
private def R33 := F S33 V Yb V33 Tm M Qf
private def Q33 := F A R33 N Uc A Hc H
private def P33 := F G Q33 W Ub G Rb S
private def O33 := F Ia Mc P Ha P33 P Jd
private def Q32 := F R32 Y Wg Ma Y O33 Ua
private def G30 := F H30 Pd Gg X Oa Q32 Aa
private def H34 := F R Q B E E B Xb
private def SL := F B Q R B Pb E E
private def G34 := F Ga Da H34 Ec L Un SL
private def J34 := F E Xb R Q B E E
private def I34 := F Oc Da Ga Xt L L J34
private def E34 := F U Zh G34 Ea Ra I34 Ob
private def D34 := F I E34 V Sa De Ab M
private def B34 := F A H H A D34 N Va
private def A34 := F S Tn G B34 W Eb G
private def Z33 := F P Sb Ia P Sn Ha A34
private def Q34 := F L Vn Bu Ga Da SA Ec
private def ET := F E E B Xb R Q B
private def R34 := F L L ET Oc Da Ga QA
private def P34 := F Di Q34 Ea Ra R34 Ob U
private def O34 := F P34 V Sa Af M M I
private def N34 := F H H A O34 N Va A
private def M34 := F Np W N34 G Gb S G
private def W34 := F Wt L L OL Xe Da Ga
private def HT := F B Ld E E B Q R
private def TL := F E B Ed R Q B E
private def X34 := F L Wn HT Ga Da TL Le
private def V34 := F Ea Ra W34 Bd U Ri X34
private def U34 := F I V34 V Sa Dh M M
private def T34 := F N U34 A Ya H A Rg
private def IT := F R Q B E E B Ed
private def B35 := F L IT Xe Da Xn Wt L
private def JT := F R B Ld E E B Q
private def MT := F E E B Ed R Q B
private def D35 := F JT Ga Da MT Le L Ok
private def A35 := F Ea Ra B35 Bd U Gi D35
private def Z34 := F V Sa Pg M M I A35
private def Y34 := F A Z34 N Va A H H
private def S34 := F G S T34 G Y34 W Eb
private def L34 := F Ia M34 P S34 Ha Tb Ig
private def Y33 := F Z33 Y L34 Ua Zb Hd Ma
private def X33 := F Aa X Oa Ad Aa Y33 Dc
private def E30 := F G30 X33 Zf Z Ta Z La
private def PL := F E30 Wl Ag Pa Bb Pa Xa
private def J35 := F L Xt Ga Da Yt Ec L
private def L35 := F L Zt Oc Da Ga Du L
private def I35 := F Di J35 Ea Ra L35 Ob U
private def H35 := F V Sa Af Ab M I I35
private def G35 := F A H H A H35 N Va
private def E35 := F W G35 G Gb S G Yn
private def Q35 := F L L JT Ga Da MT Le
private def S35 := F R Q B E E E Ed
private def R35 := F L L S35 Xe Da Ga Wt
private def P35 := F Q35 Ea Ra R35 Bd U Ri
private def O35 := F P35 V Sa Dh Ab M I
private def N35 := F Rg N O35 A Ya H A
private def X35 := F Q R B Ld E E B
private def Y35 := F B E E B Ed R Q
private def W35 := F X35 Ga Da Y35 Le L Ok
private def NT := F Ed R Q B E E B
private def VL := F E B Q R B Ld E
private def Z35 := F NT Xe Da Ga VL L L
private def V35 := F W35 Ea Ra Z35 Bd U Gi
private def U35 := F Sa Pg M M I V35 V
private def T35 := F H A U35 N Va A H
private def M35 := F S N35 G T35 W Eb G
private def UL := F P Ia E35 P M35 Ha Tb
private def XL := F E B Q R B Pb E
private def WL := F Da SA Ec L L XL Ga
private def Jg := C [(30,12,0,0),(6,3,0,0)]
private def Lg := C [(31,12,0,0),(6,3,0,0)]
private def J36 := F E E Jg R Q B Lg
private def OT := F Lg E E B Jg R Q
private def I36 := F J36 Ah L L OT Bh Da
private def M36 := F Jg R Q Lg E E B
private def N36 := F B Lg E E Jg R Q
private def L36 := F Ga M36 Ah L N36 Bh Da
private def H36 := F Sh U U I36 Ea Ra L36
private def PT := F E B Jg R Q Lg E
private def P36 := F Ga Ah L L PT Bh Da
private def Q36 := F Q Lg E E E Jg R
private def BB := F Ga Q36 Ah L L Bh Da
private def O36 := F Dk Ra Ea P36 Sh U BB
private def G36 := F Ni H36 V Yb O36 Ei M
private def E36 := F Rd H A G36 N Td A
private def D36 := F Vc G Ic S G E36 W
private def B36 := F Sc Ip Ha D36 P Wc Ia
private def X36 := F B Md E E Nd R Q
private def QT := F R Q Md E E B Nd
private def W36 := F Pe Da X36 Qe L L QT
private def Z36 := F E B Nd R Q Md E
private def Y36 := F Pe Da Ga Z36 Qe L L
private def V36 := F Ea W36 U U Y36 Lj Ra
private def RT := F R Q B Md E E Nd
private def ST := F B Nd R Q Md E E
private def B37 := F Pe Da RT Qe L L ST
private def TT := F Md E E B Nd R Q
private def UT := F E Nd R Q B Md E
private def D37 := F Pe Da Ga TT Qe L UT
private def A37 := F B37 Ea Ra D37 Rh U Mk
private def U36 := F V Yb V36 Sg M Qh A37
private def T36 := F U36 N Td A Rd H A
private def S36 := F W Vc G Ic S G T36
private def L37 := F Md E E Nd R Q B
private def J37 := F QT Pe Da L37 Qe L L
private def M37 := F RT Pe Da Ga ST Qe L
private def I37 := F U U J37 Ea Ra M37 Rh
private def O37 := F TT Pe Da UT Qe L L
private def P37 := F R Q Md E E E Nd
private def DB := F L Pe Da Ga P37 Qe L
private def N37 := F Ra Ea O37 Rh U DB Lj
private def H37 := F I37 V Yb N37 Sg M Qh
private def G37 := F H A H37 N Td A Rd
private def E37 := F Vc G W G37 G Ic S
private def R36 := F S36 Ha Sc P Wc E37 P
private def A36 := F Ua Xg Y Ma B36 Y R36
private def X37 := F E Jg R Q B Lg E
private def W37 := F OT Bh Da X37 Ah L L
private def Z37 := F R Q Lg E E B Jg
private def Y37 := F L Bh Da Ga Z37 Ah L
private def V37 := F U W37 Ea Ra Y37 Sh U
private def B38 := F PT Bh Da Ga Ah L L
private def A38 := F Ea B38 Sh U Vt Dk Ra
private def U37 := F Ei M Ni V37 V Yb A38
private def T37 := F N Td A Rd H A U37
private def S37 := F G T37 W Vc G Ic S
private def R37 := F Ia P S37 Ha Sc P Wc
private def Q37 := F Y Jh Ma Y Uj Ua R37
private def YL := F A36 Pd Hg Bi Oa Q37 Aa
private def Yk := C [(2,4,0,0),(30,11,0,0),(9,4,0,1)]
private def H38 := F Da Ga Zq L L Yk Oc
private def J38 := F Xb R Q B E E E
private def I38 := F J38 Ec L L XL Ga Da
private def G38 := F Ra H38 Ob U Mh I38 Ea
private def E38 := F I G38 V Sa Jf Ab M
private def D38 := F N Va A H H A E38
private def ZL := F G W D38 G Gb S G
private def AM := F Da RA Ec L L Xt Ga
private def BM := F Q R Q Pb E E B
private def N38 := F Ga SL L L Au Oc Da
private def O38 := F Ec L L QA Ga Da RA
private def M38 := F N38 Ob U Mh O38 Ea Ra
private def L38 := F M38 V Sa Jf Ab M I
private def DM := F A H H A L38 N Va
private def T38 := F VL Ga Da IT Le L Zn
private def V38 := F Ld E E B Q R B
private def U38 := F TL Xe Da Ga V38 L L
private def S38 := F Ll T38 Ea Ra U38 Bd U
private def R38 := F S38 V Sa Ij M M I
private def Q38 := F N R38 A Ya H A Vi
private def Z38 := F Da NT Le L Op VL Ga
private def A39 := F Da Ga HT L L TL Xe
private def Y38 := F Ml Z38 Ea Ra A39 Bd U
private def X38 := F Sa Aj M M I Y38 V
private def W38 := F A X38 N Va A H H
private def P38 := F Eb G S Q38 G W38 W
private def H39 := F L Du Ga Da ET Ec L
private def VT := F R Q B E E E Xb
private def I39 := F L VT Oc Da Ga SL L
private def G39 := F U Mj H39 Ea Ra I39 Ob
private def E39 := F I G39 V Sa Zg Ab M
private def D39 := F A Ak N E39 A Ya H
private def O39 := F B E E B Xb R Q
private def N39 := F Ga Da O39 Ec L Ao Du
private def P39 := F Oc Da Ga XL L L VT
private def M39 := F U Mj N39 Ea Ra P39 Ob
private def L39 := F V Sa Zg Ab M I M39
private def J39 := F H H A L39 N Va A
private def B39 := F D39 W J39 G Gb S G
private def EM := F P P38 Ha Tb Wh Ia B39
private def cert33_47 : Cert := ⟨11,10380965401,PL,(F (F (F Wb Ie X Oa Ad Aa (F Y UL Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh WL Ea Ra (F Da Ga Zq L L (F E E Xb R Q B E) Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La YL) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P ZL Ha (F G S (F H A Qi N (F M I (F Ob U Mh AM Ea Ra (F Da Ga BM L L Zt Oc)) V Sa Jf Ab) A Ya) G DM W Eb) P Sb) Y EM Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b33_47_0 : batch 8589934592 50465865728 51539607552 cert33_47 0 25 := by decide +kernel
private theorem b33_47_25 : batch 8589934592 50465865728 51539607552 cert33_47 25 25 := by decide +kernel
private theorem b33_47_50 : batch 8589934592 50465865728 51539607552 cert33_47 50 25 := by decide +kernel
private theorem ok33_47 : checks 8589934592 50465865728 51539607552 cert33_47 := finishBatch (joinBatch (joinBatch b33_47_0 b33_47_25) b33_47_50) (by decide +kernel) (by decide +kernel)
private def Hi := C [(32,12,0,0)]
private def GM := F B Q R B E E Hi
private def cert34_36 : Cert := ⟨11,10380965401,(F (F (F (F (F (F (F (F (F (F BL Ga Da Wq L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da DL L L Db (F E Hi B Q R B E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S EL G) Ha P Hb Ia GLtree P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F HL P (F (F A A H IL A (F M I (F Ja U U Ja (F Db GM Ga Da Wq L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db JL Ga Da (F Je R Q B E E B) L) Ea Ib Ja)) N LL A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa ML),NL⟩
private theorem ok34_36 : checks 17179869184 77309411328 79456894976 cert34_36 := by decide +kernel
private def Zk := C [(30,11,0,0),(9,4,0,0)]
private def cert34_41 : Cert := ⟨11,10380965401,(F (F (F (F (F (F (F (F (F (F Wt Ga Da OL Le L Db) Ea Ra (F (F B Ed R Q B E E) Xe Da Ga (F E E B Q R B Ld) L L) Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra (F L L (F Te R Q B E E B) Qg Da Ga (F E B Q R B Ye E)) Gf U Ja (F Db Xq Ga Da (F B E E B Te R Q) Bg L)) V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F (F Ec L L Xt Ga Da Yt) Ea Ra (F Yq L L Zt Oc Da Ga) Ob U Ja) V Sa I) A Ya H A A) W (F A (F I (F Ja (F Db QA Ga Da RA Ec L) Ea Ra (F L Au Oc Da Ga Yq L) Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja (F Ga Da Au Ec L L Yq) Ea Ra (F Oc Da Ga (F E E B Q R Q Pb) L L Am)) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I (F Ja (F Bu Ga Da SA Ec L L) Ea Ra (F TA Oc Da Ga Zq L L) Ob U) V Sa) A Ya H A) G (F H A (F M I (F U Ja (F Da Yt Ec L L Bu Ga) Ea Ra (F Da Ga Du L L TA Oc) Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G (F H H A (F M I (F Ja (F (F B Q R B Df E E) Ga Da (F Q B E E B Gh R) Nh L L) Ea Ra (F (F E Gh R Q B E E) Lh Da Ga (F E E B Q R Q Df) L L) Rf U) V Ac I Gc) N Nb A) W Nc) P) Y (F (F G Qn W (F H A (F I (F (F Nh L L (F E B Q R B Df E) Ga Da (F R Q B E E B Gh)) Ea Ra (F (F B Df E E B Q R) L L UA Lh Da Ga) Rf U Ja) V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra (F Ga Xq L L (F B E E E Te R Q) Qg Da) Gf U Ja (F Bg L L VA Ga Da (F B Te R Q B E E)) Ea) V Ac I Gc) A Rc H A A N) G (F (F (F Ea Ra (F L L WA Qg Da Ga Xq) Gf U Ja (F Db (F B Ye E E B Q R) Ga Da (F E B Te R Q B E) Bg L)) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja (F UA Nh L L (F Df E E B Q R B) Ga Da) Ea Ra (F Ga (F Q R Q Df E E B) L L Zk Lh Da)) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I (F (F L XA Ga Da WA Bg L) Ea Ra (F L YA Qg Da Ga (F E E B Q R B Ye) L) Gf U Ja) V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I (F (F Ga Da (F R Q B E E B Te) Bg L Db XA) Ea Ra (F Qg Da Ga VA L L YA) Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W (F H A (F (F U Ja (F (F R B Df E E B Q) Ga Da (F E E B Gh R Q B) Nh L L) Ea Ra (F (F R Q B E E E Gh) Lh Da Ga (F B Q R Q Df E E) L L) Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem b34_41_0 : batch 17179869184 88046829568 90194313216 cert34_41 0 55 := by decide +kernel
private theorem b34_41_55 : batch 17179869184 88046829568 90194313216 cert34_41 55 55 := by decide +kernel
private theorem ok34_41 : checks 17179869184 88046829568 90194313216 cert34_41 := finishBatch (joinBatch b34_41_0 b34_41_55) (by decide +kernel) (by decide +kernel)
private def cert34_47 : Cert := ⟨11,10380965401,PL,(F (F (F Wb Ie X Oa Ad Aa (F Y UL Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh WL Ea Ra (F Da Ga Zq L L (F E E Xb R Q B E) Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La YL) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P ZL Ha (F G S (F H A Qi N (F M I (F Ob U Mh AM Ea Ra (F Da Ga BM L L Zt Oc)) V Sa Jf Ab) A Ya) G DM W Eb) P Sb) Y EM Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b34_47_0 : batch 17179869184 100931731456 103079215104 cert34_47 0 6 := by decide +kernel
private theorem b34_47_6 : batch 17179869184 100931731456 103079215104 cert34_47 6 6 := by decide +kernel
private theorem b34_47_12 : batch 17179869184 100931731456 103079215104 cert34_47 12 6 := by decide +kernel
private theorem b34_47_18 : batch 17179869184 100931731456 103079215104 cert34_47 18 6 := by decide +kernel
private theorem b34_47_24 : batch 17179869184 100931731456 103079215104 cert34_47 24 6 := by decide +kernel
private theorem b34_47_30 : batch 17179869184 100931731456 103079215104 cert34_47 30 6 := by decide +kernel
private theorem b34_47_36 : batch 17179869184 100931731456 103079215104 cert34_47 36 6 := by decide +kernel
private theorem b34_47_42 : batch 17179869184 100931731456 103079215104 cert34_47 42 6 := by decide +kernel
private theorem b34_47_48 : batch 17179869184 100931731456 103079215104 cert34_47 48 6 := by decide +kernel
private theorem b34_47_54 : batch 17179869184 100931731456 103079215104 cert34_47 54 6 := by decide +kernel
private theorem b34_47_60 : batch 17179869184 100931731456 103079215104 cert34_47 60 6 := by decide +kernel
private theorem b34_47_66 : batch 17179869184 100931731456 103079215104 cert34_47 66 6 := by decide +kernel
private theorem b34_47_72 : batch 17179869184 100931731456 103079215104 cert34_47 72 6 := by decide +kernel
private theorem ok34_47 : checks 17179869184 100931731456 103079215104 cert34_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b34_47_0 b34_47_6) b34_47_12) b34_47_18) b34_47_24) b34_47_30) b34_47_36) b34_47_42) b34_47_48) b34_47_54) b34_47_60) b34_47_66) b34_47_72) (by decide +kernel) (by decide +kernel)
private def Dg := C [(33,12,0,0),(12,5,0,0)]
private def cert35_36 : Cert := ⟨11,10380965401,(F (F (F (F (F (F (F (F (F (F GM Ga Da Wq L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da DL L L Db (F E Hi B Q R B E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S EL G) Ha P Hb Ia GLtree P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F HL P (F (F A A H IL A (F M I (F Ja U U Ja (F Db GM Ga Da Wq L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db JL Ga Da (F Je R Q B E E Dg) L) Ea Ib Ja)) N LL A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa ML),NL⟩
private theorem ok35_36 : checks 34359738368 154618822656 158913789952 cert35_36 := by decide +kernel
private def J := C [(33,13,0,0)]
private def O := C [(32,13,0,0)]
private def Gu := F B J O J B B B
private def Mb := C [(33,13,0,0),(23,9,0,1)]
private def EB := F B B J O J B B
private def GB := F B B B B J O J
private def HM := F B B B J O J B
private def Wd := C [(33,13,0,0),(23,9,0,0)]
private def HB := F B B Wd O J B B
private def IB := F B B B Wd O J B
private def JB := F Wd O J B B B B
private def Ar := F J B B B B J O
private def LB := F J O J B B B B
private def Br := F B Wd O J B B B
private def Za := C [(33,13,0,0),(9,4,0,1)]
private def Hu := F Za O J B B B B
private def Iu := F B Za O J B B B
private def IM := F O J B B B B Za
private def JM := F O J B B B B J
private def MB := F B B B Za O J B
private def Hf := C [(33,13,0,0),(9,4,0,0)]
private def NB := F J B B B B Hf O
private def OB := F O J B B B B Hf
private def PB := F Hf O J B B B B
private def Ju := F O J B B B B Wd
private def LM := F B Hf O J B B B
private def cert35_41 : Cert := ⟨12,24222252602,(F (F (F (F (F (F (F (F (F (F (F Gu Q R (F B B Mb O J B B) Ld E E) Ga Da (F Q EB E E (F B B B Mb O J B) Ed R) Le L Db) Ea Ra (F (F (F O J B B B B Mb) Ed R Q GB E E) Xe Da Ga (F E E HM Q R (F B B B B Mb O J) Ld) L L) Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra (F L L (F Te R Q HB E E IB) Qg Da Ga (F E Gu Q R HB Ye E)) Gf U Ja (F Db (F Q R JB Ye E E Ar) Ga Da (F LB E E Br Te R Q) Bg L)) V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F (F Ec L L (F Pb E E GB Q R (F J B B B B Za O)) Ga Da (F Hu Xb R Q (F J B B B B Za O) E E)) Ea Ra (F (F Q R Iu Pb E E IM) L L (F Iu E E E Xb R Q) Oc Da Ga) Ob U Ja) V Sa I) A Ya H A A) W (F A (F I (F Ja (F Db (F Iu Pb E E JM Q R) Ga Da (F E (F B B Za O J B B) Xb R Q LB E) Ec L) Ea Ra (F L (F Q MB E E E Xb R) Oc Da Ga (F Q R MB Pb E E Gu) L) Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja (F Ga Da (F Q Hu E E E Xb R) Ec L L (F Q R Hu Pb E E Ar)) Ea Ra (F Oc Da Ga (F E E Iu Q R Q Pb) L L Am)) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I (F Ja (F (F E E Ar Q R IM Pb) Ga Da (F Xb R Q IM E E Hu) Ec L L) Ea Ra (F Am Oc Da Ga (F Q Pb E E Hu Q R) L L) Ob U) V Sa) A Ya H A) G (F H A (F M I (F U Ja (F Da (F MB Xb R Q Gu E E) Ec L L (F E E LB Q R Iu Pb) Ga) Ea Ra (F Da Ga (F R (F B B B B Za O J) Pb E E EB Q) L L (F E E E Xb R Q MB) Oc) Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G (F H H A (F M I (F Ja (F (F GB Q R NB Df E E) Ga Da (F Q NB E E OB Gh R) Nh L L) Ea Ra (F Zk Lh Da Ga (F E E OB Q R Q Df) L L) Rf U) V Ac I Gc) N Nb A) W Nc) P) Y (F (F G Qn W (F H A (F I (F (F Nh L L (F E HM Q R (F B B B B Hf O J) Df E) Ga Da (F R Q (F B B B B Hf O J) E E NB Gh)) Ea Ra (F (F PB Df E E NB Q R) L L (F E E Gh R Q OB E) Lh Da Ga) Rf U Ja) V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra (F Ga (F Q R Ju Ye E E (F B B B B Wd O J)) L L (F Ju E E E Te R Q) Qg Da) Gf U Ja (F Bg L L (F Ye E E EB Q R IB) Ga Da (F (F J B B B B Wd O) Te R Q HM E E)) Ea) V Ac I Gc) A Rc H A A N) G (F (F (F Ea Ra (F L L (F Q Br E E HB Te R) Qg Da Ga (F Q R Br Ye E E JM)) Gf U Ja (F Db (F Ju Ye E E GB Q R) Ga Da (F E JB Te R Q Ar E) Bg L)) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja (F (F E E Gh R Q PB E) Nh L L (F Df E E JM Q R PB) Ga Da) Ea Ra (F Ga (F Q R Q Df E E LM) L L Zk Lh Da)) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I (F (F L (F Ar Q R Ju Ye E E) Ga Da (F Q Ju E E JB Te R) Bg L) Ea Ra (F L (F E Te R Q Br E E) Qg Da Ga (F E E JB Q R Br Ye) L) Gf U Ja) V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I (F (F Ga Da (F R Q Gu E E HB Te) Bg L Db (F LB Q R Br Ye E E)) Ea Ra (F Qg Da Ga (F Ye E E EB Q R IB) L L (F E Te R Q IB E E)) Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W (F H A (F (F U Ja (F (F R PB Df E E Ar Q) Ga Da (F E E LM Gh R Q OB) Nh L L) Ea Ra (F (F R Q (F B B Hf O J B B) E E E Gh) Lh Da Ga (F LM Q R Q Df E E) L L) Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem b35_41_0 : batch 34359738368 176093659136 180388626432 cert35_41 0 40 := by decide +kernel
private theorem b35_41_40 : batch 34359738368 176093659136 180388626432 cert35_41 40 40 := by decide +kernel
private theorem b35_41_80 : batch 34359738368 176093659136 180388626432 cert35_41 80 40 := by decide +kernel
private theorem b35_41_120 : batch 34359738368 176093659136 180388626432 cert35_41 120 40 := by decide +kernel
private theorem b35_41_160 : batch 34359738368 176093659136 180388626432 cert35_41 160 40 := by decide +kernel
private theorem b35_41_200 : batch 34359738368 176093659136 180388626432 cert35_41 200 40 := by decide +kernel
private theorem b35_41_240 : batch 34359738368 176093659136 180388626432 cert35_41 240 40 := by decide +kernel
private theorem b35_41_280 : batch 34359738368 176093659136 180388626432 cert35_41 280 40 := by decide +kernel
private theorem ok35_41 : checks 34359738368 176093659136 180388626432 cert35_41 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b35_41_0 b35_41_40) b35_41_80) b35_41_120) b35_41_160) b35_41_200) b35_41_240) b35_41_280) (by decide +kernel) (by decide +kernel)
private def Dr := C [(6,4,0,0),(2,1,0,0),(30,11,0,0),(9,4,0,1)]
private def cert35_47 : Cert := ⟨11,10380965401,PL,(F (F (F Wb Ie X Oa Ad Aa (F Y UL Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh WL Ea Ra (F Da Ga Zq L L Dr Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La YL) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P ZL Ha (F G S (F H A Qi N (F M I (F Ob U Mh AM Ea Ra (F Da Ga BM L L Yk Oc)) V Sa Jf Ab) A Ya) G DM W Eb) P Sb) Y EM Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b35_47_0 : batch 34359738368 201863462912 206158430208 cert35_47 0 1 := by decide +kernel
private theorem b35_47_1 : batch 34359738368 201863462912 206158430208 cert35_47 1 1 := by decide +kernel
private theorem b35_47_2 : batch 34359738368 201863462912 206158430208 cert35_47 2 1 := by decide +kernel
private theorem b35_47_3 : batch 34359738368 201863462912 206158430208 cert35_47 3 1 := by decide +kernel
private theorem b35_47_4 : batch 34359738368 201863462912 206158430208 cert35_47 4 1 := by decide +kernel
private theorem b35_47_5 : batch 34359738368 201863462912 206158430208 cert35_47 5 1 := by decide +kernel
private theorem b35_47_6 : batch 34359738368 201863462912 206158430208 cert35_47 6 1 := by decide +kernel
private theorem b35_47_7 : batch 34359738368 201863462912 206158430208 cert35_47 7 1 := by decide +kernel
private theorem b35_47_8 : batch 34359738368 201863462912 206158430208 cert35_47 8 1 := by decide +kernel
private theorem b35_47_9 : batch 34359738368 201863462912 206158430208 cert35_47 9 1 := by decide +kernel
private theorem b35_47_10 : batch 34359738368 201863462912 206158430208 cert35_47 10 1 := by decide +kernel
private theorem b35_47_11 : batch 34359738368 201863462912 206158430208 cert35_47 11 1 := by decide +kernel
private theorem b35_47_12 : batch 34359738368 201863462912 206158430208 cert35_47 12 1 := by decide +kernel
private theorem b35_47_13 : batch 34359738368 201863462912 206158430208 cert35_47 13 1 := by decide +kernel
private theorem b35_47_14 : batch 34359738368 201863462912 206158430208 cert35_47 14 1 := by decide +kernel
private theorem b35_47_15 : batch 34359738368 201863462912 206158430208 cert35_47 15 1 := by decide +kernel
private theorem b35_47_16 : batch 34359738368 201863462912 206158430208 cert35_47 16 1 := by decide +kernel
private theorem b35_47_17 : batch 34359738368 201863462912 206158430208 cert35_47 17 1 := by decide +kernel
private theorem b35_47_18 : batch 34359738368 201863462912 206158430208 cert35_47 18 1 := by decide +kernel
private theorem b35_47_19 : batch 34359738368 201863462912 206158430208 cert35_47 19 1 := by decide +kernel
private theorem b35_47_20 : batch 34359738368 201863462912 206158430208 cert35_47 20 1 := by decide +kernel
private theorem b35_47_21 : batch 34359738368 201863462912 206158430208 cert35_47 21 1 := by decide +kernel
private theorem b35_47_22 : batch 34359738368 201863462912 206158430208 cert35_47 22 1 := by decide +kernel
private theorem b35_47_23 : batch 34359738368 201863462912 206158430208 cert35_47 23 1 := by decide +kernel
private theorem b35_47_24 : batch 34359738368 201863462912 206158430208 cert35_47 24 1 := by decide +kernel
private theorem b35_47_25 : batch 34359738368 201863462912 206158430208 cert35_47 25 1 := by decide +kernel
private theorem b35_47_26 : batch 34359738368 201863462912 206158430208 cert35_47 26 1 := by decide +kernel
private theorem b35_47_27 : batch 34359738368 201863462912 206158430208 cert35_47 27 1 := by decide +kernel
private theorem b35_47_28 : batch 34359738368 201863462912 206158430208 cert35_47 28 1 := by decide +kernel
private theorem b35_47_29 : batch 34359738368 201863462912 206158430208 cert35_47 29 1 := by decide +kernel
private theorem b35_47_30 : batch 34359738368 201863462912 206158430208 cert35_47 30 1 := by decide +kernel
private theorem b35_47_31 : batch 34359738368 201863462912 206158430208 cert35_47 31 1 := by decide +kernel
private theorem b35_47_32 : batch 34359738368 201863462912 206158430208 cert35_47 32 1 := by decide +kernel
private theorem b35_47_33 : batch 34359738368 201863462912 206158430208 cert35_47 33 1 := by decide +kernel
private theorem b35_47_34 : batch 34359738368 201863462912 206158430208 cert35_47 34 1 := by decide +kernel
private theorem b35_47_35 : batch 34359738368 201863462912 206158430208 cert35_47 35 1 := by decide +kernel
private theorem b35_47_36 : batch 34359738368 201863462912 206158430208 cert35_47 36 1 := by decide +kernel
private theorem b35_47_37 : batch 34359738368 201863462912 206158430208 cert35_47 37 1 := by decide +kernel
private theorem b35_47_38 : batch 34359738368 201863462912 206158430208 cert35_47 38 1 := by decide +kernel
private theorem b35_47_39 : batch 34359738368 201863462912 206158430208 cert35_47 39 1 := by decide +kernel
private theorem b35_47_40 : batch 34359738368 201863462912 206158430208 cert35_47 40 1 := by decide +kernel
private theorem b35_47_41 : batch 34359738368 201863462912 206158430208 cert35_47 41 1 := by decide +kernel
private theorem b35_47_42 : batch 34359738368 201863462912 206158430208 cert35_47 42 1 := by decide +kernel
private theorem b35_47_43 : batch 34359738368 201863462912 206158430208 cert35_47 43 1 := by decide +kernel
private theorem b35_47_44 : batch 34359738368 201863462912 206158430208 cert35_47 44 1 := by decide +kernel
private theorem b35_47_45 : batch 34359738368 201863462912 206158430208 cert35_47 45 1 := by decide +kernel
private theorem b35_47_46 : batch 34359738368 201863462912 206158430208 cert35_47 46 1 := by decide +kernel
private theorem b35_47_47 : batch 34359738368 201863462912 206158430208 cert35_47 47 1 := by decide +kernel
private theorem b35_47_48 : batch 34359738368 201863462912 206158430208 cert35_47 48 1 := by decide +kernel
private theorem b35_47_49 : batch 34359738368 201863462912 206158430208 cert35_47 49 1 := by decide +kernel
private theorem b35_47_50 : batch 34359738368 201863462912 206158430208 cert35_47 50 1 := by decide +kernel
private theorem b35_47_51 : batch 34359738368 201863462912 206158430208 cert35_47 51 1 := by decide +kernel
private theorem b35_47_52 : batch 34359738368 201863462912 206158430208 cert35_47 52 1 := by decide +kernel
private theorem b35_47_53 : batch 34359738368 201863462912 206158430208 cert35_47 53 1 := by decide +kernel
private theorem b35_47_54 : batch 34359738368 201863462912 206158430208 cert35_47 54 1 := by decide +kernel
private theorem b35_47_55 : batch 34359738368 201863462912 206158430208 cert35_47 55 1 := by decide +kernel
private theorem b35_47_56 : batch 34359738368 201863462912 206158430208 cert35_47 56 1 := by decide +kernel
private theorem b35_47_57 : batch 34359738368 201863462912 206158430208 cert35_47 57 1 := by decide +kernel
private theorem b35_47_58 : batch 34359738368 201863462912 206158430208 cert35_47 58 1 := by decide +kernel
private theorem b35_47_59 : batch 34359738368 201863462912 206158430208 cert35_47 59 1 := by decide +kernel
private theorem b35_47_60 : batch 34359738368 201863462912 206158430208 cert35_47 60 1 := by decide +kernel
private theorem b35_47_61 : batch 34359738368 201863462912 206158430208 cert35_47 61 1 := by decide +kernel
private theorem b35_47_62 : batch 34359738368 201863462912 206158430208 cert35_47 62 1 := by decide +kernel
private theorem b35_47_63 : batch 34359738368 201863462912 206158430208 cert35_47 63 1 := by decide +kernel
private theorem b35_47_64 : batch 34359738368 201863462912 206158430208 cert35_47 64 1 := by decide +kernel
private theorem b35_47_65 : batch 34359738368 201863462912 206158430208 cert35_47 65 1 := by decide +kernel
private theorem b35_47_66 : batch 34359738368 201863462912 206158430208 cert35_47 66 1 := by decide +kernel
private theorem b35_47_67 : batch 34359738368 201863462912 206158430208 cert35_47 67 1 := by decide +kernel
private theorem b35_47_68 : batch 34359738368 201863462912 206158430208 cert35_47 68 1 := by decide +kernel
private theorem b35_47_69 : batch 34359738368 201863462912 206158430208 cert35_47 69 1 := by decide +kernel
private theorem b35_47_70 : batch 34359738368 201863462912 206158430208 cert35_47 70 1 := by decide +kernel
private theorem b35_47_71 : batch 34359738368 201863462912 206158430208 cert35_47 71 1 := by decide +kernel
private theorem b35_47_72 : batch 34359738368 201863462912 206158430208 cert35_47 72 1 := by decide +kernel
private theorem ok35_47 : checks 34359738368 201863462912 206158430208 cert35_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b35_47_0 b35_47_1) b35_47_2) b35_47_3) b35_47_4) b35_47_5) b35_47_6) b35_47_7) b35_47_8) b35_47_9) b35_47_10) b35_47_11) b35_47_12) b35_47_13) b35_47_14) b35_47_15) b35_47_16) b35_47_17) b35_47_18) b35_47_19) b35_47_20) b35_47_21) b35_47_22) b35_47_23) b35_47_24) b35_47_25) b35_47_26) b35_47_27) b35_47_28) b35_47_29) b35_47_30) b35_47_31) b35_47_32) b35_47_33) b35_47_34) b35_47_35) b35_47_36) b35_47_37) b35_47_38) b35_47_39) b35_47_40) b35_47_41) b35_47_42) b35_47_43) b35_47_44) b35_47_45) b35_47_46) b35_47_47) b35_47_48) b35_47_49) b35_47_50) b35_47_51) b35_47_52) b35_47_53) b35_47_54) b35_47_55) b35_47_56) b35_47_57) b35_47_58) b35_47_59) b35_47_60) b35_47_61) b35_47_62) b35_47_63) b35_47_64) b35_47_65) b35_47_66) b35_47_67) b35_47_68) b35_47_69) b35_47_70) b35_47_71) b35_47_72) (by decide +kernel) (by decide +kernel)
private def D := C [(34,13,0,0)]
private def V39 := F B J O B D D D
private def W39 := F D B J O J B D
private def U39 := F V39 Q R W39 E E Hi
private def Y39 := F D B J O B D D
private def Pp := C [(33,13,0,0),(26,10,0,1)]
private def Z39 := F D D B Pp O J B
private def X39 := F Q Y39 E E Z39 Q R
private def T39 := F U39 Ga Da X39 L L Db
private def S39 := F T39 Ea Lc Ja U U Ja
private def R39 := F S39 V I I M M I
private def Gd := C [(33,13,0,0),(26,10,0,0)]
private def NM := F Gd O J B D D D
private def Ud := C [(34,13,0,0),(26,10,0,0)]
private def WT := F B Ud D D B J O
private def E40 := F NM Q R Q WT E E
private def XT := F D D D B J O B
private def H40 := F J B D D B Gd O
private def G40 := F E Hi XT Q R H40 E
private def D40 := F Ga Da E40 L L Db G40
private def B40 := F D40 Ea Lc Ja U U Ja
private def A40 := F V B40 I Se M I I
private def Q39 := F R39 N A A H A40 A
private def Ue := C [(34,13,0,0),(12,5,0,1)]
private def O40 := F D B J O B Ue D
private def Ve := C [(33,13,0,0),(12,5,0,1)]
private def P40 := F D D B Ve O J B
private def N40 := F E E O40 Q R P40 E
private def R40 := F D D B J O J Ue
private def YT := F B D D D Ve O J
private def Q40 := F Th R Q R40 E E YT
private def M40 := F N40 Ga Da Q40 L L Db
private def L40 := F Ea Lc Ja U U Ja M40
private def J40 := F I I V L40 I Se M
private def W40 := F Ve O J B D D B
private def ZT := F B D D D B J O
private def V40 := F Q R W40 E E E ZT
private def AU := F J O B Ue D D B
private def Y40 := F D Ve O J B D D
private def X40 := F AU E E Y40 Q R Q
private def U40 := F Db V40 Ga Da X40 L L
private def T40 := F Ea Lc Ja U U Ja U40
private def S40 := F I T40 V Lf I M M
private def I40 := F A H H A J40 N S40
private def MM := F Q39 W G G S I40 G
private def Z40 := F Ue D D B J O B
private def PM := F J B D D D Ve O
private def OM := F E E E Z40 Q R PM
private def QM := F J Ue D D B J O
private def E41 := F B Ve O J B D D
private def G41 := F O B D D D B J
private def D41 := F E41 E E E G41 Q R
private def I41 := F D D Ve O J B D
private def H41 := F E I41 Q R Q AU E
private def B41 := F Db D41 Ga Da H41 L L
private def A41 := F Ja B41 Ea Lc Ja U U
private def RM := F I A41 V Lf I M M
private def J41 := F D D B J O B Ue
private def SM := F J41 Q R YT E E E
private def TM := F Ue D D B J O J
private def If := C [(33,13,0,0),(12,5,0,0)]
private def QB := F J B D D D If O
private def Dd := C [(34,13,0,0),(12,5,0,0)]
private def BU := F D D B J O B Dd
private def S41 := F QB E E E BU Q R
private def DU := F O J B D D D If
private def Lu := F Dd D D B J O J
private def T41 := F E DU Je R Q Lu E
private def R41 := F L Db S41 Ga Da T41 L
private def Q41 := F Ib Ja U U Ja R41 Ea
private def P41 := F M M I Q41 V Lb I
private def O41 := F N Xd A H H A P41
private def N41 := F S S G Jk W O41 G
private def VM := F B J O B Ud D D
private def EU := F D B Gd O J B D
private def Z41 := F E E E VM Q R EU
private def GU := F B D D D Gd O J
private def B42 := F D B J O B Ud D
private def A42 := F GU Ai R Q B42 E E
private def Y41 := F Z41 Ga Da A42 L L Db
private def X41 := F Ja U U Ja Y41 Ea Ib
private def W41 := F M I I V X41 I Jc
private def HU := F O J B D D B Gd
private def H42 := F ZT Q R HU E E Hi
private def J42 := F O B Ud D D B J
private def I42 := F Q J42 E E NM Q R
private def G42 := F Db H42 Ga Da I42 L L
private def E42 := F Ja U U Ja G42 Ea Ib
private def D42 := F M I E42 V Lb I M
private def V41 := F A A H W41 A D42 N
private def Q42 := F O B Dd D D B J
private def WM := F If O J B D D D
private def P42 := F E E Q42 Q R WM Bo
private def S42 := F J O J Dd D D B
private def R42 := F Je R Q S42 E E Dg
private def O42 := F L Db P42 Ga Da R42 L
private def N42 := F U U Ja O42 Ea Ib Ja
private def M42 := F I Jc M I I V N42
private def X42 := F B D D B If O J
private def IU := F D B J O B Dd D
private def W42 := F Q R X42 E E E IU
private def Y42 := F Lu E E QB Je R Q
private def V42 := F L L Db W42 Ga Da Y42
private def U42 := F U U Ja V42 Ea Ib Ja
private def T42 := F I M M I U42 V Lb
private def L42 := F H A M42 N T42 A Tc
private def U41 := F V41 W G G S L42 G
private def M41 := F N41 P U41 Ha P Hb Ia
private def L41 := F Y M41 Bc Y Qa Ma Qa
private def UM := F Aa X L41 Eg X Oa X
private def Z42 := F B D D D If O J
private def XM := F E BU Q R Z42 E E
private def H43 := F D D D If O J B
private def G43 := F E E E IU Q R H43
private def J43 := F D D B J O J Dd
private def I43 := F QB Je R Q J43 E E
private def E43 := F L L Db G43 Ga Da I43
private def D43 := F Ib Ja U U Ja E43 Ea
private def B43 := F M I D43 V Lb I M
private def A43 := F B43 A Tc H A A N
private def P43 := F HU E E E XT Q R
private def Q43 := F E NM Q R Q WT E
private def O43 := F Db P43 Ga Da Q43 L L
private def N43 := F Ea Ib Ja U U Ja O43
private def M43 := F N43 V Lb I M M I
private def U43 := F VM Q R EU E E E
private def W43 := F D B J O J Ud D
private def X43 := F D D D Gd O J B
private def V43 := F Q W43 E E X43 Ai R
private def T43 := F U43 Ga Da V43 L L Db
private def S43 := F Ea Ib Ja U U Ja T43
private def R43 := F V S43 I Jc M I I
private def L43 := F M43 N A A H R43 A
private def YM := F G G S A43 G L43 W
private def JU := F B Dd D D B J O
private def ZM := F JU Q R DU E E E
private def RB := F O J Dd D D B J
private def D44 := F D D Gd O J B D
private def B44 := F R Q VM E E D44 Q
private def G44 := F J O B D D D B
private def H44 := F B Gd O J B D D
private def E44 := F G44 Q R H44 E E E
private def A44 := F Ga Da B44 L L Db E44
private def Z43 := F A44 Ea Ib Ja U U Ja
private def Y43 := F V Lb I M M I Z43
private def N44 := F O J B D D D Gd
private def O44 := F Ud D D B J O J
private def M44 := F E N44 Ai R Q O44 E
private def Q44 := F D D B J O B Ud
private def P44 := F E E E Q44 Q R GU
private def L44 := F Da M44 L L Db P44 Ga
private def J44 := F Ja L44 Ea Ib Ja U U
private def I44 := F J44 I Jc M I I V
private def AN := F Y43 N A A H I44 A
private def V44 := F R WM E E E JU Q
private def W44 := F E E Dg Je R Q RB
private def U44 := F V44 Ga Da W44 L L Db
private def T44 := F U Ja U44 Ea Ib Ja U
private def S44 := F T44 V Lb I M M I
private def R44 := F H A S44 N Xd A H
private def BN := F G Lk W R44 G S S
private def cert36_36 : Cert := ⟨12,24222252602,(F (F (F (F (F MM Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db OM Ga Da (F (F Ve O J B D D D) Th R Q QM E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A RM N A A H (F I V (F Ja (F SM Ga Da (F Q TM E E PM Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z UM) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db XM Ga Da (F R Q Lu E E QB Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P YM Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db ZM Ga Da (F Q RB E E WM Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G AN) Ha P Hb Ia BN P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok36_36 : checks 68719476736 309237645312 317827579904 cert36_36 := by decide +kernel
private def Jb := C [(34,13,0,0),(23,9,0,1)]
private def SB := F B J O J Jb D D
private def J45 := F D D Mb O J B D
private def I45 := F SB Q R J45 Ld E E
private def TB := F D B J O J Jb D
private def M45 := F D D D Mb O J B
private def L45 := F Q TB E E M45 Ed R
private def H45 := F I45 Ga Da L45 Le L Db
private def P45 := F O J B Jb D D Mb
private def Mu := F Jb D D B J O J
private def O45 := F P45 Ed R Q Mu E E
private def LU := F D D B J O J Jb
private def R45 := F B D D D Mb O J
private def Q45 := F E E LU Q R R45 Ld
private def N45 := F O45 Xe Da Ga Q45 L L
private def G45 := F H45 Ea Ra N45 Bd U Ja
private def E45 := F G45 V Sa I M M I
private def D45 := F E45 N Va A H H A
private def Qd := C [(34,13,0,0),(23,9,0,0)]
private def X45 := F D B Wd O J Qd D
private def MU := F Qd D D Wd O J B
private def W45 := F Te R Q X45 E E MU
private def NU := F B J O J Qd D D
private def EN := F D D Wd O J B Qd
private def Y45 := F E NU Q R EN Ye E
private def V45 := F L L W45 Qg Da Ga Y45
private def OU := F Wd O J B D D D
private def GN := F J Qd D D B J O
private def A46 := F Q R OU Ye E E GN
private def PU := F J O J Qd D D B
private def QU := F D Wd O J B D D
private def B46 := F PU E E QU Te R Q
private def Z45 := F Db A46 Ga Da B46 Bg L
private def U45 := F Ea Ra V45 Gf U Ja Z45
private def T45 := F I U45 V Sa I M M
private def S45 := F A Ya H A A N T45
private def B45 := F D45 W Eb G S S45 G
private def Wa := C [(34,13,0,0),(9,4,0,1)]
private def Nu := F Wa D D B J O J
private def L46 := F J B D D D Za O
private def J46 := F Pb E E Nu Q R L46
private def HN := F Za O J B Wa D D
private def Ou := F J Wa D D B Za O
private def M46 := F HN Xb R Q Ou E E
private def I46 := F Ec L L J46 Ga Da M46
private def P46 := F D Za O J B Wa D
private def UB := F O J Wa D D B Za
private def O46 := F Q R P46 Pb E E UB
private def Q46 := F D Za O J Wa D D
private def IN := F Q46 E E E Xb R Q
private def N46 := F O46 L L IN Oc Da Ga
private def H46 := F I46 Ea Ra N46 Ob U Ja
private def G46 := F Ab M I H46 V Sa I
private def E46 := F N G46 A Ya H A A
private def RU := F D Za O J B D D
private def JN := F O J Wa D D B J
private def V46 := F RU Pb E E JN Q R
private def X46 := F D D Za O J B Wa
private def LN := F J O J Wa D D B
private def W46 := F E X46 Xb R Q LN E
private def U46 := F Db V46 Ga Da W46 Ec L
private def Pu := F D D B Za O J Wa
private def Z46 := F Q Pu E E E Xb R
private def SU := F Wa D D Za O J B
private def VB := F B J O J Wa D D
private def A47 := F Q R SU Pb E E VB
private def Y46 := F L Z46 Oc Da Ga A47 L
private def T46 := F Ja U46 Ea Ra Y46 Ob U
private def S46 := F I T46 V Sa I Ab M
private def R46 := F A S46 N Va A H H
private def D46 := F S G E46 W R46 G Gb
private def A45 := F B45 Ha Tb Hb Ia D46 P
private def TU := F Za O J Wa D D B
private def J47 := F Q TU E E E Xb R
private def WB := F J Wa D D B J O
private def L47 := F Q R HN Pb E E WB
private def I47 := F Ga Da J47 Ec L L L47
private def UU := F B Za O J Wa D D
private def N47 := F E E UU Q R Q Pb
private def M47 := F Oc Da Ga N47 L L Am
private def H47 := F Ob U Ja I47 Ea Ra M47
private def G47 := F Ab M I H47 V Sa I
private def E47 := F A H H A G47 N Va
private def D47 := F S G G W E47 G Gb
private def U47 := F O J B Wa D D Za
private def T47 := F E E WB Q R U47 Pb
private def V47 := F Xb R Q UB E E HN
private def S47 := F T47 Ga Da V47 Ec L L
private def X47 := F Q Pb E E TU Q R
private def W47 := F Am Oc Da Ga X47 L L
private def R47 := F Ja S47 Ea Ra W47 Ob U
private def Q47 := F I Ab M I R47 V Sa
private def P47 := F A N Q47 A Ya H A
private def D48 := F SU Xb R Q VB E E
private def E48 := F E E LN Q R RU Pb
private def B48 := F Da D48 Ec L L E48 Ga
private def I48 := F B Wa D D Za O J
private def XB := F D B J O J Wa D
private def H48 := F R I48 Pb E E XB Q
private def J48 := F E E E Xb R Q Pu
private def G48 := F Da Ga H48 L L J48 Oc
private def A48 := F U Ja B48 Ea Ra G48 Ob
private def Z47 := F M I A48 V Sa I Ab
private def Y47 := F H A Z47 N Va A H
private def O47 := F W Eb G S P47 G Y47
private def B47 := F D47 Ha O47 P Sb Ia P
private def Z44 := F A45 Ua Zb Qa Ma B47 Y
private def Y44 := F Z44 Dc Aa X Oa X Aa
private def X44 := F Y44 Ng La Z Ta Z La
private def Ze := C [(34,13,0,0),(9,4,0,0)]
private def V48 := F Ze D D B J O J
private def VU := F J B Ze D D Hf O
private def U48 := F V48 Q R VU Df E E
private def WU := F J Ze D D B Hf O
private def X48 := F O J B Ze D D Hf
private def W48 := F Q WU E E X48 Gh R
private def T48 := F U48 Ga Da W48 Nh L L
private def XU := F O J Ze D D B Hf
private def Z48 := F E E XU Q R Q Df
private def Y48 := F Zk Lh Da Ga Z48 L L
private def S48 := F Ja T48 Ea Ra Y48 Rf U
private def R48 := F M I S48 V Ac I Gc
private def Q48 := F H H A R48 N Nb A
private def P48 := F G S Pn G Q48 W Nc
private def O48 := F Oe Ia P Gj Ha P48 P
private def J49 := F D D B J O J Ze
private def L49 := F B D D D Hf O J
private def I49 := F E J49 Q R L49 Df E
private def N49 := F Ze D D B Hf O J
private def M49 := F R Q N49 E E VU Gh
private def H49 := F Nh L L I49 Ga Da M49
private def MN := F Hf O J B Ze D D
private def P49 := F MN Df E E WU Q R
private def Q49 := F O J Ze D D D Hf
private def NN := F E E Gh R Q Q49 E
private def O49 := F P49 L L NN Lh Da Ga
private def G49 := F H49 Ea Ra O49 Rf U Ja
private def E49 := F I G49 V Ac I Gc M
private def D49 := F H A E49 N Nb A H
private def B49 := F G Qn W D49 G Zd S
private def X49 := F O J B Qd D D Wd
private def Y49 := F Qd D D B Wd O J
private def W49 := F Q R X49 Ye E E Y49
private def YU := F O J Qd D D B Wd
private def Z49 := F YU E E E Te R Q
private def V49 := F Ga W49 L L Z49 Qg Da
private def ZU := F D B J O J Qd D
private def D50 := F D D D Wd O J B
private def B50 := F Ye E E ZU Q R D50
private def G50 := F J B Qd D D Wd O
private def H50 := F D D B J O J Qd
private def E50 := F G50 Te R Q H50 E E
private def A50 := F Bg L L B50 Ga Da E50
private def U49 := F Ra V49 Gf U Ja A50 Ea
private def T49 := F M I U49 V Ac I Gc
private def S49 := F T49 A Rc H A A N
private def O50 := F B Wd O J Qd D D
private def N50 := F Q O50 E E EN Te R
private def AV := F D Wd O J B Qd D
private def Q50 := F O J Qd D D B J
private def P50 := F Q R AV Ye E E Q50
private def M50 := F L L N50 Qg Da Ga P50
private def BV := F O J B D D D Wd
private def T50 := F Qd D D B J O J
private def S50 := F BV Ye E E T50 Q R
private def U50 := F E OU Te R Q GN E
private def R50 := F Db S50 Ga Da U50 Bg L
private def L50 := F Ea Ra M50 Gf U Ja R50
private def J50 := F L50 V Ac I M M I
private def I50 := F J50 N Nb A H H A
private def R49 := F Nc G S S49 G I50 W
private def A49 := F B49 P R49 Ha Yd P Ia
private def N48 := F Ma O48 Y A49 Ua Sd Qa
private def M48 := F X Oa X Aa N48 Li Mi
private def L48 := F Z M48 Tg Z Ta Z La
private def DN := F X44 Ef Xa Pa Bb Pa L48
private def H51 := F Hf O J Ze D D B
private def G51 := F E E Gh R Q H51 E
private def J51 := F O J Ze D D B J
private def I51 := F Df E E J51 Q R MN
private def E51 := F G51 Nh L L I51 Ga Da
private def DV := F B Hf O J Ze D D
private def M51 := F Q R Q Df E E DV
private def L51 := F Ga M51 L L Zk Lh Da
private def D51 := F Rf U Ja E51 Ea Ra L51
private def B51 := F I D51 V Ac I Gc M
private def A51 := F H H A B51 N Nb A
private def Z50 := F Nc G S S G A51 W
private def Y50 := F P Zj Ha Z50 P Oe Ia
private def T51 := F GN Q R BV Ye E E
private def V51 := F Wd O J B Qd D D
private def U51 := F Q YU E E V51 Te R
private def S51 := F L T51 Ga Da U51 Bg L
private def X51 := F D Wd O J Qd D D
private def PN := F E Te R Q X51 E E
private def Z51 := F Wd O J Qd D D B
private def Y51 := F E E Z51 Q R AV Ye
private def W51 := F L PN Qg Da Ga Y51 L
private def R51 := F S51 Ea Ra W51 Gf U Ja
private def Q51 := F I R51 V Ac I Gc M
private def P51 := F Q51 A Rc H A A N
private def G52 := F R Q NU E E EN Te
private def H52 := F PU Q R QU Ye E E
private def E52 := F Ga Da G52 Bg L Db H52
private def J52 := F Ye E E ZU Q R MU
private def M52 := F D D B Wd O J Qd
private def L52 := F E Te R Q M52 E E
private def I52 := F Qg Da Ga J52 L L L52
private def D52 := F E52 Ea Ra I52 Gf U Ja
private def B52 := F V Ac I Gc M I D52
private def A52 := F B52 N Nb A H H A
private def O51 := F W Nc G S P51 G A52
private def T52 := F J Ze D D B J O
private def S52 := F R MN Df E E T52 Q
private def V52 := F D Hf O J B Ze D
private def U52 := F E E V52 Gh R Q XU
private def R52 := F S52 Ga Da U52 Nh L L
private def X52 := F DV Q R Q Df E E
private def W52 := F Zk Lh Da Ga X52 L L
private def Q52 := F U Ja R52 Ea Ra W52 Rf
private def P52 := F Q52 V Ac I Gc M I
private def O52 := F H A P52 N Nb A H
private def N52 := F G Rn W O52 G Zd S
private def N51 := F O51 Ha Yd P Ia N52 P
private def X50 := F Ua Sd Qa Ma Y50 Y N51
private def W50 := F X50 Uf Ie X Oa X Aa
private def V50 := F Ug La Z Ta Z La W50
private def ON := F V50 Vg Pa Bb Pa Xa Pa
private def cert36_41 : Cert := ⟨12,24222252602,DN,ON⟩
private theorem ok36_41 : checks 68719476736 352187318272 360777252864 cert36_41 := by decide +kernel
private def Qk := C [(33,13,0,0),(20,8,0,1)]
private def Wj := C [(34,13,0,0),(20,8,0,1)]
private def YB := F B Qk O J Wj D D
private def ZB := F D B Qk O J Wj D
private def AC := F Wj D D B Qk O J
private def Sf := C [(34,13,0,0),(20,8,0,0)]
private def Uh := C [(33,13,0,0),(20,8,0,0)]
private def BC := F O J Sf D D B Uh
private def Do := F Uh O J Sf D D B
private def DC := F D D B Uh O J Sf
private def Er := F B Uh O J Sf D D
private def Gr := F D B Uh O J Sf Sf
private def Oh := C [(33,13,0,0),(6,3,0,1)]
private def Mf := C [(34,13,0,0),(6,3,0,1)]
private def Eo := F Oh O J Mf D D B
private def EC := F J Mf D D B Oh O
private def Hr := F B Oh O J Mf Mf D
private def Go := F D B Oh O J Mf Mf
private def Ho := F O J Mf Mf D B Oh
private def Ir := F B Oh O J Mf D D
private def GC := F Mf D B Oh O J Mf
private def Nj := C [(6,4,0,0),(34,13,0,0)]
private def Oi := C [(6,5,0,0),(34,13,0,0)]
private def Ii := C [(6,6,0,0),(34,13,0,0)]
private def Al := C [(6,9,0,0),(34,13,0,0)]
private def HC := C [(6,11,0,0),(34,13,0,0)]
private def EV := C [(6,12,0,0),(34,13,0,0)]
private def Jr := C [(6,10,0,0),(34,13,0,0)]
private def QN := C [(6,5,0,0),(34,13,0,1)]
private def Xi := C [(33,13,0,0),(6,3,0,0)]
private def Ph := C [(34,13,0,0),(6,3,0,0)]
private def IC := F Xi O J Ph Ph D B
private def JC := F O J Ph Ph D B Xi
private def Ji := C [(2,4,0,0),(34,13,0,0)]
private def Bl := C [(2,6,0,0),(34,13,0,0)]
private def RN := C [(2,10,0,0),(34,13,0,0)]
private def Y52 := C [(2,12,0,0),(34,13,0,0)]
private def GV := C [(2,11,0,0),(34,13,0,0)]
private def Lr := C [(2,9,0,0),(34,13,0,0)]
private def Si := C [(2,5,0,0),(34,13,0,0)]
private def SN := C [(2,5,0,0),(34,13,0,1)]
private def cert36_47 : Cert := ⟨12,24222252602,(F (F (F (F (F (F (F (F (F (F (F YB Hh R Q Ih E E) Ga Da (F Q ZB Ih E E Hh R) Wi L L) Ea Ra (F (F E Hh R Q AC Ih E) Nk Da Ga (F E E (F D D B Qk O J Wj) Hh R Q Ih) Wi L) Ln U Rq) V Yb (F (F (F R Q Ih E E YB Hh) Nk Da (F Ih E E Hh R Q ZB) Wi L L) U U (F (F R Q (F J Wj Wj D B Qk O) Ih E E Hh) Nk Da Ga (F AC Hh R Q Ih E E) Wi L) Oq Ra Ea) Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh (F Mk (F L (F Q Md E E BC Nd R) Pe Da (F E E Nd R Q Do Md) Qe L) Ea Ra (F L (F Q DC Md E E Nd R) Pe Da Ga (F Nd R Q Md E E Er) Qe) Rh U) V Yb (F Ea (F L (F E E Do Nd R Q Md) Pe Da (F Nd R Q (F B Uh O J Sf Sf D) Md E E) Qe L) U U (F L L Pe Da Ga (F Q Md E E Gr Nd R) Qe) Lj Ra) Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma (F (F S Ub G W (F A Hc H A (F Pf M Qf (F Bf U U (F Yc Da (F Q Eo Pc E E Qc R) Zc L L (F Qc R Q Pc E E EC)) Ea Ra (F Yc Da Ga (F E E Hr Qc R Q Pc) Zc L (F Qc R Q Go Pc E E))) V Yb (F Eh Ra Ea (F Yc Da Ga Zc L L (F Q Pc E E Ho Qc R)) Bf U AB)) N Uc) G Rb) Ha (F W Ub G Rb S G (F H A (F M Qf (F U U (F Da (F E Qc R Q Ir Pc E) Zc L L (F E E Eo Qc R Q Pc) Yc) Ea Ra (F Da Ga (F R Q Pc E E (F D B Oh O J Mf D) Qc) Zc L (F Pc E E Qc R Q GC) Yc) Bf) V Yb (F Ra Ea (F Da (F R Q Go Pc E E Qc) Zc L L (F Ir Qc R Q Pc E E) Yc) U U (F Da Ga (F Pc E E GC Qc R Q) Zc L L Yc) Eh) Pf) N Uc A Hc)) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F (F (F V Yb (F Ra Ea (F L L (F Q Pc E E (F J Mf Mf D B Oh O) Qc R) Yc Da Ga Zc) Bf U Xl Eh) Pf M Qf (F U (F L L (F Qc R Q Pc E E (F Mf D D B Oh O J)) Yc Da (F Ho Pc E E Qc R Q) Zc) Ea Ra (F Zc L L Yc Da Ga (F E (F Oh O J Mf Mf D B) Qc R Q Pc E)) Bf U)) N Uc A Hc H A) G Rb S Ub G W) P (F S G (F Uc A Hc H A (F (F Ea (F L (F Eo Qc R Q Pc E E) Yc Da (F Q Hr Pc E E Qc R) Zc L) U U (F L L Yc Da Ga (F E E Go Qc R Q Pc) Zc) Eh Ra) Pf M Qf (F (F L (F E E (F O J Mf D D B Oh) Qc R Q Pc) Yc Da (F Qc R Q Eo Pc E E) Zc L) Ea Ra (F L (F Pc E E Qc R Q Go) Yc Da Ga (F Q Pc E E Ir Qc R) Zc) Bf U U) V Yb) N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F G (F A (F (F Bf U U (F Yc Da (F Pc E E Qc R Q Ho) Zc L L (F Q Pc E E EC Qc R)) Ea Ra (F Yc Da Ga (F Hr Qc R Q Pc E E) Zc L L)) V Yb (F Eh Ra Ea (F Yc Da Ga Zc L L (F E E Ho Qc R Q Pc)) Bf U Xl) Tm M Qf) N Uc A Hc H) W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da (F R Q (F Wa D Nj B J O J) E E (F J B Wa D Nj Za O) Xb) Ec L Un (F (F D Nj B J O J Wa) Q R (F B D D Nj Za O J) Pb E E)) Ea Ra (F Oc Da Ga (F Pb E E (F J Wa D Nj B J O) Q R (F O J B Wa D Nj Za)) L L (F E Xb R Q (F O J Wa D Nj B Za) E E)) Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F Np W (F H H A (F (F Di (F L Vn (F E E (F Oi B J O J Wa D) Q R (F D D Oi Za O J B) Pb) Ga Da (F Xb R Q (F D Oi B J O J Wa) E E (F B D D Oi Za O J)) Ec) Ea Ra (F L L (F E E (F Za O J B Wa D Oi) Xb R Q (F J Wa D Oi B Za O)) Oc Da Ga (F (F O J B Wa D Oi Za) Pb E E (F Wa D Oi B J O J) Q R)) Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra (F (F (F Jb D Ii B J O J) Q R (F J B Jb D Ii Mb O) Ld E E) L L (F Q (F J Jb D Ii B Mb O) E E (F O J B Jb D Ii Mb) Ed R) Xe Da Ga) Bd U Ri (F L Wn (F (F D D Ii Mb O J B) Ld E E (F B J O J Jb D Ii) Q R) Ga Da (F E (F B D D Ii Mb O J) Ed R Q (F Ii B J O J Jb D) E) Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L (F R Q (F J O J Jb D Al B) E E (F Al Mb O J B Jb D) Ed) Xe Da Xn (F (F O J Jb D Al B J) Q R (F Mb O J B D D Al) Ld E E) L) Bd U Gi (F (F R (F J B D D HC Mb O) Ld E E (F D EV B J O J Jb) Q) Ga Da (F E E (F O J B D D Jr Mb) Ed R Q (F Jb D Jr B J O J)) Le L Ok))) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I (F Di (F L (F Pb E E (F B J O J Wa D Oi) Q R (F D Oi Za O J B D)) Ga Da (F (F B Wa D Oi Za O J) Xb R Q (F Oi B Za O J Wa D) E E) Ec L) Ea Ra (F L (F (F J Wa D Oi QN Za O) E E E Xb R Q) Oc Da Ga (F R (F J B Wa D Oi Za O) Pb E E (F D Oi B Za O J Wa) Q) L) Ob U)) N Va) G Gb S G Yn) P (F S (F Rg N (F (F (F L L (F R (F D Ii Mb O J B D) Ld E E (F J O J Jb D Ii B) Q) Ga Da (F E E (F Jb D Ii Mb O J B) Ed R Q (F B J O J Jb D Ii)) Le) Ea Ra (F L L (F R Q (F Jb D Ii B Mb O J) E E E Ed) Xe Da Ga (F (F D Ii B Mb O J Jb) Q R (F B Jb D Ii Mb O J) Ld E E)) Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F (F (F Q R (F B D D HC Mb O J) Ld E E (F EV B J O J Jb D)) Ga Da (F (F Jb D Jr B J O J) E E (F J B D D Jr Mb O) Ed R Q) Le L Ok) Ea Ra (F (F Ed R Q (F O J Jb D Al B Mb) E E (F Mb O J B Jb D Al)) Xe Da Ga (F E (F J Jb D Al B J O) Q R (F O J B Jb D Al Mb) Ld E) L L) Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh (F Da (F Xb R Q (F D Nj B Za O J Wa) E E (F B Wa D Nj Za O J)) Ec L L (F E (F Nj B J O J Wa D) Q R (F Wa D Nj Za O J B) Pb E) Ga) Ea Ra (F Da Ga (F Q Pb E E (F Wa D Nj B Za O J) Q R) L L Dr Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc Ip Ha (F Vc G Ic S G (F Rd H A (F Ni (F Sh U U (F (F E E Jg R Q (F Xi O J Ph D D B) Lg) Ah L L (F Lg E E (F O J Ph D D B Xi) Jg R Q) Bh Da) Ea Ra (F Ga (F Jg R Q Lg E E (F B Xi O J Ph Ph D)) Ah L (F (F Ph D B Xi O J Ph) Lg E E Jg R Q) Bh Da)) V Yb (F Dk Ra Ea (F Ga Ah L L (F E IC Jg R Q Lg E) Bh Da) Sh U BB) Ei M) N Td A) W) P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb (F Ea (F Pe Da (F Gr Md E E Nd R Q) Qe L L (F R Q Md E E Do Nd)) U U (F Pe Da Ga (F E (F Sf D B Uh O J Sf) Nd R Q Md E) Qe L L) Lj Ra) Sg M Qh (F (F Pe Da (F R Q Er Md E E Nd) Qe L L (F Do Nd R Q Md E E)) Ea Ra (F Pe Da Ga (F Md E E (F D B Uh O J Sf D) Nd R Q) Qe L (F E Nd R Q DC Md E)) Rh U Mk)) N Td A Rd H A)) Ha Sc P Wc (F Vc G W (F H A (F (F U U (F (F R Q Md E E (F J Sf D D B Uh O) Nd) Pe Da (F Md E E Nd R Q BC) Qe L L) Ea Ra (F (F R Q Gr Md E E Nd) Pe Da Ga (F Er Nd R Q Md E E) Qe L) Rh) V Yb (F Ra Ea (F (F Md E E (F O J Sf Sf D B Uh) Nd R Q) Pe Da (F E Nd R Q (F Uh O J Sf Sf D B) Md E) Qe L L) Rh U DB Lj) Sg M Qh) N Td A Rd) G Ic S) P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni (F U (F (F Lg E E (F J Ph D D B Xi O) Jg R Q) Bh Da (F E Jg R Q JC Lg E) Ah L L) Ea Ra (F L Bh Da Ga (F R Q Lg E E IC Jg) Ah L) Sh U) V Yb (F Ea (F (F E JC Jg R Q Lg E) Bh Da Ga Ah L L) Sh U Vt Dk Ra))) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra (F Da Ga (F Q Pb E E (F O J Wa D Ji B Za) Q R) L L Yk Oc) Ob U Mh (F (F Xb R Q (F J Wa D Ji B Za O) E E E) Ec L L (F E (F Wa D Ji B J O J) Q R (F J B Wa D Ji Za O) Pb E) Ga Da) Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh (F Da (F E (F O J B Wa D Ji Za) Xb R Q (F Wa D Ji B Za O J) E) Ec L L (F Pb E E (F D Ji B J O J Wa) Q R (F B Wa D Ji Za O J)) Ga) Ea Ra (F Da Ga (F Q R Q Pb E E (F J Wa D Ji B Za O)) L L Yk Oc)) V Sa Jf Ab) A Ya) G (F A H H A (F (F (F Ga (F (F B J O J Wa D Ji) Q R (F D Ji Za O J B Wa) Pb E E) L L (F Q (F Ji B Za O J Wa D) E E E Xb R) Oc Da) Ob U Mh (F Ec L L (F (F Za O J B D D Ji) Pb E E (F J Wa D Ji B J O) Q R) Ga Da (F E (F Ji Za O J B Wa D) Xb R Q (F O J Wa D Ji B J) E)) Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll (F (F E (F Jb D Bl B J O J) Q R (F J B D D Bl Mb O) Ld E) Ga Da (F R Q (F J Jb D Bl B J O) E E (F O J B D D Bl Mb) Ed) Le L Zn) Ea Ra (F (F E (F D Bl Mb O J B Jb) Ed R Q (F Mb O J Jb D Bl B) E) Xe Da Ga (F Ld E E (F O J Jb D Bl B J) Q R (F Mb O J B Jb D Bl)) L L) Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da (F Ed R Q (F J O J Jb D RN B) E E (F RN Mb O J B D D)) Le L Op (F E (F O J Jb D Y52 B J) Q R (F Mb O J B D D GV) Ld E) Ga) Ea Ra (F Da Ga (F (F D D Lr Mb O J B) Ld E E (F B J O J Jb D Lr) Q R) L L (F E (F B Jb D Lr Mb O J) Ed R Q (F Lr B J O J Jb D) E) Xe) Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I (F U Mj (F L (F R (F B D D Si Za O J) Pb E E (F Si B J O J Wa D) Q) Ga Da (F E E (F J B Wa D Si Za O) Xb R Q (F D Si B Za O J Wa)) Ec L) Ea Ra (F L (F R Q (F O J Wa D Si SN Za) E E E Xb) Oc Da Ga (F (F J Wa D Si B Za O) Q R (F O J B Wa D Si Za) Pb E E) L) Ob) V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da (F (F O J Wa D Si B J) E E (F Za O J B Wa D Si) Xb R Q) Ec L Ao (F R (F O J B D D Si Za) Pb E E (F Wa D Si B J O J) Q)) Ea Ra (F Oc Da Ga (F E (F J O J Wa D Si B) Q R (F Si Za O J B Wa D) Pb E) L L (F R Q (F B Za O J Wa D Si) E E E Xb)) Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b36_47_0 : batch 68719476736 403726925824 412316860416 cert36_47 0 11 := by decide +kernel
private theorem b36_47_11 : batch 68719476736 403726925824 412316860416 cert36_47 11 11 := by decide +kernel
private theorem b36_47_22 : batch 68719476736 403726925824 412316860416 cert36_47 22 11 := by decide +kernel
private theorem b36_47_33 : batch 68719476736 403726925824 412316860416 cert36_47 33 11 := by decide +kernel
private theorem b36_47_44 : batch 68719476736 403726925824 412316860416 cert36_47 44 11 := by decide +kernel
private theorem b36_47_55 : batch 68719476736 403726925824 412316860416 cert36_47 55 11 := by decide +kernel
private theorem b36_47_66 : batch 68719476736 403726925824 412316860416 cert36_47 66 11 := by decide +kernel
private theorem ok36_47 : checks 68719476736 403726925824 412316860416 cert36_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b36_47_0 b36_47_11) b36_47_22) b36_47_33) b36_47_44) b36_47_55) b36_47_66) (by decide +kernel) (by decide +kernel)
private def Ek := C [(33,12,0,0),(12,5,0,1)]
private def cert37_36 : Cert := ⟨12,24222252602,(F (F (F (F (F MM Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db OM Ga Da (F Ek Th R Q QM E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A RM N A A H (F I V (F Ja (F SM Ga Da (F Q TM E E PM Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z UM) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db XM Ga Da (F R Q Lu E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P YM Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db ZM Ga Da (F Q RB E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G AN) Ha P Hb Ia BN P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok37_36 : checks 137438953472 618475290624 635655159808 cert37_36 := by decide +kernel
private def cert37_41 : Cert := ⟨12,24222252602,DN,ON⟩
private theorem ok37_41 : checks 137438953472 704374636544 721554505728 cert37_41 := by decide +kernel
private def TN := F D D B J O J Wa
private def LC := C [(6,5,0,0),(33,12,0,0),(9,4,0,1)]
private def UN := F J O J Jb D D B
private def VN := F O J Jb D D B J
private def cert37_47 : Cert := ⟨12,24222252602,(F (F (F (F (F (F (F (F (F (F (F YB Hh R Q Ih E E) Ga Da (F Q ZB Ih E E Hh R) Wi L L) Ea Ra (F (F E Hh R Q AC Ih E) Nk Da Ga (F E E (F D D B Qk O J Wj) Hh R Q Ih) Wi L) Ln U Rq) V Yb (F (F (F R Q Ih E E YB Hh) Nk Da (F Ih E E Hh R Q ZB) Wi L L) U U (F (F R Q (F J Wj Wj D B Qk O) Ih E E Hh) Nk Da Ga (F AC Hh R Q Ih E E) Wi L) Oq Ra Ea) Wk M I) N Uc A Hc H A) W Ub G Rb S G) Ha Mc P Ia (F S Ub G W (F A (F Qh (F Mk (F L (F Q Md E E BC Nd R) Pe Da (F E E Nd R Q Do Md) Qe L) Ea Ra (F L (F Q DC Md E E Nd R) Pe Da Ga (F Nd R Q Md E E Er) Qe) Rh U) V Yb (F Ea (F L (F E E Do Nd R Q Md) Pe Da (F Nd R Q (F B Uh O J Sf Sf D) Md E E) Qe L) U U (F L L Pe Da Ga (F Q Md E E Gr Nd R) Qe) Lj Ra) Sg M) N Uc A Hc H) G Rb) P) Ua Og Y Ma (F (F S Ub G W (F A Hc H A (F Pf M Qf (F Bf U U (F Yc Da (F Q Eo Pc E E Qc R) Zc L L (F Qc R Q Pc E E EC)) Ea Ra (F Yc Da Ga (F E E Hr Qc R Q Pc) Zc L (F Qc R Q Go Pc E E))) V Yb (F Eh Ra Ea (F Yc Da Ga Zc L L (F Q Pc E E Ho Qc R)) Bf U AB)) N Uc) G Rb) Ha (F W Ub G Rb S G (F H A (F M Qf (F U U (F Da (F E Qc R Q Ir Pc E) Zc L L (F E E Eo Qc R Q Pc) Yc) Ea Ra (F Da Ga (F R Q Pc E E (F D B Oh O J Mf D) Qc) Zc L (F Pc E E Qc R Q GC) Yc) Bf) V Yb (F Ra Ea (F Da (F R Q Go Pc E E Qc) Zc L L (F Ir Qc R Q Pc E E) Yc) U U (F Da Ga (F Pc E E GC Qc R Q) Zc L L Yc) Eh) Pf) N Uc A Hc)) P Jd Ia Mc) Y) Pd Gg X Oa (F (F (F (F (F V Yb (F Ra Ea (F L L (F Q Pc E E (F J Mf Mf D B Oh O) Qc R) Yc Da Ga Zc) Bf U Xl Eh) Pf M Qf (F U (F L L (F Qc R Q Pc E E (F Mf D D B Oh O J)) Yc Da (F Ho Pc E E Qc R Q) Zc) Ea Ra (F Zc L L Yc Da Ga (F E (F Oh O J Mf Mf D B) Qc R Q Pc E)) Bf U)) N Uc A Hc H A) G Rb S Ub G W) P (F S G (F Uc A Hc H A (F (F Ea (F L (F Eo Qc R Q Pc E E) Yc Da (F Q Hr Pc E E Qc R) Zc L) U U (F L L Yc Da Ga (F E E Go Qc R Q Pc) Zc) Eh Ra) Pf M Qf (F (F L (F E E (F O J Mf D D B Oh) Qc R Q Pc) Yc Da (F Qc R Q Eo Pc E E) Zc L) Ea Ra (F L (F Pc E E Qc R Q Go) Yc Da Ga (F Q Pc E E Ir Qc R) Zc) Bf U U) V Yb) N) W Ub G Rb) Ha Mc P Jd) Y Wg Ma Y (F Ia Mc P Ha (F G (F A (F (F Bf U U (F Yc Da (F Pc E E Qc R Q Ho) Zc L L (F Q Pc E E EC Qc R)) Ea Ra (F Yc Da Ga (F Hr Qc R Q Pc E E) Zc L L)) V Yb (F Eh Ra Ea (F Yc Da Ga Zc L L (F E E Ho Qc R Q Pc)) Bf U Xl) Tm M Qf) N Uc A Hc H) W Ub G Rb S) P Jd) Ua) Aa) (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da (F R Q Nu E E (F J B Wa D Nj Za O) Xb) Ec L Un (F TN Q R (F B D D Nj Za O J) Pb E E)) Ea Ra (F Oc Da Ga (F Pb E E WB Q R (F O J B Wa D Nj Za)) L L (F E Xb R Q UB E E)) Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F Np W (F H H A (F (F Di (F L Vn (F E E XB Q R (F D D Oi Za O J B) Pb) Ga Da (F Xb R Q TN E E (F B D D Oi Za O J)) Ec) Ea Ra (F L L (F E E LC Xb R Q Ou) Oc Da Ga (F (F O J B Wa D Oi Za) Pb E E Nu Q R)) Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra (F (F Mu Q R (F J B Jb D Ii Mb O) Ld E E) L L (F Q (F J Jb D D B Mb O) E E (F O J B Jb D Ii Mb) Ed R) Xe Da Ga) Bd U Ri (F L Wn (F (F D D Ii Mb O J B) Ld E E SB Q R) Ga Da (F E (F B D D Ii Mb O J) Ed R Q TB E) Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L (F R Q UN E E (F Al Mb O J B Jb D) Ed) Xe Da Xn (F VN Q R (F Mb O J B D D Al) Ld E E) L) Bd U Gi (F (F R (F J B D D HC Mb O) Ld E E LU Q) Ga Da (F E E (F O J B D D Jr Mb) Ed R Q Mu) Le L Ok))) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I (F Di (F L (F Pb E E VB Q R (F D Oi Za O J B D)) Ga Da (F (F B Wa D Oi Za O J) Xb R Q (F D B Za O J Wa D) E E) Ec L) Ea Ra (F L (F (F J Wa D D QN Za O) E E E Xb R Q) Oc Da Ga (F R (F J B Wa D Oi Za O) Pb E E Pu Q) L) Ob U)) N Va) G Gb S G Yn) P (F S (F Rg N (F (F (F L L (F R (F D Ii Mb O J B D) Ld E E UN Q) Ga Da (F E E (F Jb D Ii Mb O J B) Ed R Q SB) Le) Ea Ra (F L L (F R Q (F Jb D D B Mb O J) E E E Ed) Xe Da Ga (F (F D D B Mb O J Jb) Q R (F B Jb D Ii Mb O J) Ld E E)) Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F (F (F Q R (F B D D HC Mb O J) Ld E E TB) Ga Da (F Mu E E (F J B D D Jr Mb O) Ed R Q) Le L Ok) Ea Ra (F (F Ed R Q (F O J Jb D D B Mb) E E (F Mb O J B Jb D Al)) Xe Da Ga (F E (F J Jb D D B J O) Q R (F O J B Jb D Al Mb) Ld E) L L) Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh (F Da (F Xb R Q Pu E E (F B Wa D Nj Za O J)) Ec L L (F E XB Q R (F Wa D Nj Za O J B) Pb E) Ga) Ea Ra (F Da Ga (F Q Pb E E (F Wa D D B Za O J) Q R) L L Dr Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La (F (F Ua Xg Y Ma (F Sc Ip Ha (F Vc G Ic S G (F Rd H A (F Ni (F Sh U U (F (F E E Jg R Q (F Xi O J Ph D D B) Lg) Ah L L (F Lg E E (F O J Ph D D B Xi) Jg R Q) Bh Da) Ea Ra (F Ga (F Jg R Q Lg E E (F B Xi O J Ph Ph D)) Ah L (F (F Ph D B Xi O J Ph) Lg E E Jg R Q) Bh Da)) V Yb (F Dk Ra Ea (F Ga Ah L L (F E IC Jg R Q Lg E) Bh Da) Sh U BB) Ei M) N Td A) W) P Wc Ia) Y (F (F W Vc G Ic S G (F (F V Yb (F Ea (F Pe Da (F Gr Md E E Nd R Q) Qe L L (F R Q Md E E Do Nd)) U U (F Pe Da Ga (F E (F Sf D B Uh O J Sf) Nd R Q Md E) Qe L L) Lj Ra) Sg M Qh (F (F Pe Da (F R Q Er Md E E Nd) Qe L L (F Do Nd R Q Md E E)) Ea Ra (F Pe Da Ga (F Md E E (F D B Uh O J Sf D) Nd R Q) Qe L (F E Nd R Q DC Md E)) Rh U Mk)) N Td A Rd H A)) Ha Sc P Wc (F Vc G W (F H A (F (F U U (F (F R Q Md E E (F J Sf D D B Uh O) Nd) Pe Da (F Md E E Nd R Q BC) Qe L L) Ea Ra (F (F R Q Gr Md E E Nd) Pe Da Ga (F Er Nd R Q Md E E) Qe L) Rh) V Yb (F Ra Ea (F (F Md E E (F O J Sf Sf D B Uh) Nd R Q) Pe Da (F E Nd R Q (F Uh O J Sf Sf D B) Md E) Qe L L) Rh U DB Lj) Sg M Qh) N Td A Rd) G Ic S) P)) Pd Hg Bi Oa (F Y Jh Ma Y Uj Ua (F Ia P (F G (F N Td A Rd H A (F Ei M Ni (F U (F (F Lg E E (F J Ph D D B Xi O) Jg R Q) Bh Da (F E Jg R Q JC Lg E) Ah L L) Ea Ra (F L Bh Da Ga (F R Q Lg E E IC Jg) Ah L) Sh U) V Yb (F Ea (F (F E JC Jg R Q Lg E) Bh Da Ga Ah L L) Sh U Vt Dk Ra))) W Vc G Ic S) Ha Sc P Wc)) Aa)) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra (F Da Ga (F Q Pb E E UB Q R) L L Yk Oc) Ob U Mh (F (F Xb R Q Ou E E E) Ec L L (F E Nu Q R (F J B Wa D Ji Za O) Pb E) Ga Da) Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh (F Da (F E (F O J B Wa D Ji Za) Xb R Q (F Wa D D B Za O J) E) Ec L L (F Pb E E TN Q R (F B Wa D Ji Za O J)) Ga) Ea Ra (F Da Ga (F Q R Q Pb E E Ou) L L Yk Oc)) V Sa Jf Ab) A Ya) G (F A H H A (F (F (F Ga (F VB Q R (F D Ji Za O J B Wa) Pb E E) L L (F Q (F D B Za O J Wa D) E E E Xb R) Oc Da) Ob U Mh (F Ec L L (F (F Za O J B D D Ji) Pb E E WB Q R) Ga Da (F E (F Ji Za O J B Wa D) Xb R Q JN E)) Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll (F (F E Mu Q R (F J B D D Bl Mb O) Ld E) Ga Da (F R Q (F J Jb D D B J O) E E (F O J B D D Bl Mb) Ed) Le L Zn) Ea Ra (F (F E (F D Bl Mb O J B Jb) Ed R Q (F Mb O J Jb D D B) E) Xe Da Ga (F Ld E E VN Q R (F Mb O J B Jb D Bl)) L L) Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da (F Ed R Q UN E E (F RN Mb O J B D D)) Le L Op (F E VN Q R (F Mb O J B D D GV) Ld E) Ga) Ea Ra (F Da Ga (F (F D D Lr Mb O J B) Ld E E SB Q R) L L (F E (F B Jb D Lr Mb O J) Ed R Q TB E) Xe) Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I (F U Mj (F L (F R (F B D D Si Za O J) Pb E E XB Q) Ga Da (F E E (F J B Wa D Si Za O) Xb R Q Pu) Ec L) Ea Ra (F L (F R Q (F O J Wa D D SN Za) E E E Xb) Oc Da Ga (F Ou Q R (F O J B Wa D Si Za) Pb E E) L) Ob) V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da (F JN E E (F Za O J B Wa D Si) Xb R Q) Ec L Ao (F R (F O J B D D Si Za) Pb E E Nu Q)) Ea Ra (F Oc Da Ga (F E LN Q R (F Si Za O J B Wa D) Pb E) L L (F R Q UU E E E Xb)) Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b37_47_0 : batch 137438953472 807453851648 824633720832 cert37_47 0 7 := by decide +kernel
private theorem b37_47_7 : batch 137438953472 807453851648 824633720832 cert37_47 7 7 := by decide +kernel
private theorem b37_47_14 : batch 137438953472 807453851648 824633720832 cert37_47 14 7 := by decide +kernel
private theorem b37_47_21 : batch 137438953472 807453851648 824633720832 cert37_47 21 7 := by decide +kernel
private theorem b37_47_28 : batch 137438953472 807453851648 824633720832 cert37_47 28 7 := by decide +kernel
private theorem b37_47_35 : batch 137438953472 807453851648 824633720832 cert37_47 35 7 := by decide +kernel
private theorem b37_47_42 : batch 137438953472 807453851648 824633720832 cert37_47 42 7 := by decide +kernel
private theorem b37_47_49 : batch 137438953472 807453851648 824633720832 cert37_47 49 7 := by decide +kernel
private theorem b37_47_56 : batch 137438953472 807453851648 824633720832 cert37_47 56 7 := by decide +kernel
private theorem b37_47_63 : batch 137438953472 807453851648 824633720832 cert37_47 63 7 := by decide +kernel
private theorem b37_47_70 : batch 137438953472 807453851648 824633720832 cert37_47 70 7 := by decide +kernel
private theorem ok37_47 : checks 137438953472 807453851648 824633720832 cert37_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b37_47_0 b37_47_7) b37_47_14) b37_47_21) b37_47_28) b37_47_35) b37_47_42) b37_47_49) b37_47_56) b37_47_63) b37_47_70) (by decide +kernel) (by decide +kernel)
private def cert38_36 : Cert := ⟨12,24222252602,(F (F (F (F (F MM Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db OM Ga Da (F Ek Th R Q QM E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A RM N A A H (F I V (F Ja (F SM Ga Da (F Q TM E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z UM) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db XM Ga Da (F R Q Lu E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P YM Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db ZM Ga Da (F Q RB E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G AN) Ha P Hb Ia BN P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem b38_36_0 : batch 274877906944 1236950581248 1271310319616 cert38_36 0 90 := by decide +kernel
private theorem b38_36_90 : batch 274877906944 1236950581248 1271310319616 cert38_36 90 90 := by decide +kernel
private theorem ok38_36 : checks 274877906944 1236950581248 1271310319616 cert38_36 := finishBatch (joinBatch b38_36_0 b38_36_90) (by decide +kernel) (by decide +kernel)
private def cert38_41 : Cert := ⟨12,24222252602,DN,ON⟩
private theorem b38_41_0 : batch 274877906944 1408749273088 1443109011456 cert38_41 0 31 := by decide +kernel
private theorem b38_41_31 : batch 274877906944 1408749273088 1443109011456 cert38_41 31 31 := by decide +kernel
private theorem b38_41_62 : batch 274877906944 1408749273088 1443109011456 cert38_41 62 31 := by decide +kernel
private theorem ok38_41 : checks 274877906944 1408749273088 1443109011456 cert38_41 := finishBatch (joinBatch (joinBatch b38_41_0 b38_41_31) b38_41_62) (by decide +kernel) (by decide +kernel)
private def Qu := C [(34,13,0,1)]
private def J53 := F Qu Qk O J Wj D D
private def I53 := F J53 Hh R Q Ih E E
private def HV := F D D Qk O J Wj D
private def L53 := F Q HV Ih E E Hh R
private def H53 := F I53 Ga Da L53 Wi L L
private def IV := F Wj D D D Qk O J
private def N53 := F E Hh R Q IV Ih E
private def P53 := F D D D Qk O J Wj
private def O53 := F E E P53 Hh R Q Ih
private def M53 := F N53 Nk Da Ga O53 Wi L
private def G53 := F H53 Ea Ra M53 Ln U Rq
private def T53 := F D Qk O J Wj D D
private def S53 := F R Q Ih E E T53 Hh
private def U53 := F Ih E E Hh R Q HV
private def R53 := F S53 Nk Da U53 Wi L L
private def X53 := F J Wj Wj D D Qk O
private def W53 := F R Q X53 Ih E E Hh
private def Y53 := F IV Hh R Q Ih E E
private def V53 := F W53 Nk Da Ga Y53 Wi L
private def Q53 := F R53 U U V53 Oq Ra Ea
private def E53 := F G53 V Yb Q53 Wk M I
private def D53 := F E53 N Uc A Hc H A
private def B53 := F D53 W Ub G Rb S G
private def JV := F O J Sf D D D Uh
private def G54 := F Q Md E E JV Nd R
private def MC := F Uh O J Sf D D D
private def H54 := F E E Nd R Q MC Md
private def E54 := F L G54 Pe Da H54 Qe L
private def LV := F D D D Uh O J Sf
private def J54 := F Q LV Md E E Nd R
private def XN := F D Uh O J Sf D D
private def L54 := F Nd R Q Md E E XN
private def I54 := F L J54 Pe Da Ga L54 Qe
private def D54 := F Mk E54 Ea Ra I54 Rh U
private def O54 := F E E MC Nd R Q Md
private def Q54 := F D Uh O J Sf Sf D
private def P54 := F Nd R Q Q54 Md E E
private def N54 := F L O54 Pe Da P54 Qe L
private def YN := F D D Uh O J Sf Sf
private def S54 := F Q Md E E YN Nd R
private def R54 := F L L Pe Da Ga S54 Qe
private def M54 := F Ea N54 U U R54 Lj Ra
private def B54 := F Qh D54 V Yb M54 Sg M
private def A54 := F A B54 N Uc A Hc H
private def Z53 := F S Ub G W A54 G Rb
private def A53 := F B53 Ha Mc P Ia Z53 P
private def NC := F Oh O J Mf D D D
private def Z54 := F Q NC Pc E E Qc R
private def MV := F J Mf D D D Oh O
private def A55 := F Qc R Q Pc E E MV
private def Y54 := F Yc Da Z54 Zc L L A55
private def ZN := F D Oh O J Mf Mf D
private def D55 := F E E ZN Qc R Q Pc
private def OC := F D D Oh O J Mf Mf
private def E55 := F Qc R Q OC Pc E E
private def B55 := F Yc Da Ga D55 Zc L E55
private def X54 := F Bf U U Y54 Ea Ra B55
private def PC := F O J Mf Mf D D Oh
private def I55 := F Q Pc E E PC Qc R
private def H55 := F Yc Da Ga Zc L L I55
private def G55 := F Eh Ra Ea H55 Bf U AB
private def W54 := F Pf M Qf X54 V Yb G55
private def V54 := F A Hc H A W54 N Uc
private def U54 := F S Ub G W V54 G Rb
private def AO := F D Oh O J Mf D D
private def P55 := F E Qc R Q AO Pc E
private def Q55 := F E E NC Qc R Q Pc
private def O55 := F Da P55 Zc L L Q55 Yc
private def T55 := F D D Oh O J Mf D
private def S55 := F R Q Pc E E T55 Qc
private def NV := F Mf D D Oh O J Mf
private def U55 := F Pc E E Qc R Q NV
private def R55 := F Da Ga S55 Zc L U55 Yc
private def N55 := F U U O55 Ea Ra R55 Bf
private def X55 := F R Q OC Pc E E Qc
private def Y55 := F AO Qc R Q Pc E E
private def W55 := F Da X55 Zc L L Y55 Yc
private def A56 := F Pc E E NV Qc R Q
private def Z55 := F Da Ga A56 Zc L L Yc
private def V55 := F Ra Ea W55 U U Z55 Eh
private def M55 := F M Qf N55 V Yb V55 Pf
private def L55 := F H A M55 N Uc A Hc
private def J55 := F W Ub G Rb S G L55
private def T54 := F U54 Ha J55 P Jd Ia Mc
private def Z52 := F A53 Ua Og Y Ma T54 Y
private def M56 := F J Mf Mf D D Oh O
private def L56 := F Q Pc E E M56 Qc R
private def J56 := F L L L56 Yc Da Ga Zc
private def I56 := F Ra Ea J56 Bf U Xl Eh
private def Q56 := F Mf D D D Oh O J
private def P56 := F Qc R Q Pc E E Q56
private def R56 := F PC Pc E E Qc R Q
private def O56 := F L L P56 Yc Da R56 Zc
private def U56 := F Oh O J Mf Mf D D
private def T56 := F E U56 Qc R Q Pc E
private def S56 := F Zc L L Yc Da Ga T56
private def N56 := F U O56 Ea Ra S56 Bf U
private def H56 := F V Yb I56 Pf M Qf N56
private def G56 := F H56 N Uc A Hc H A
private def E56 := F G56 G Rb S Ub G W
private def A57 := F NC Qc R Q Pc E E
private def B57 := F Q ZN Pc E E Qc R
private def Z56 := F L A57 Yc Da B57 Zc L
private def E57 := F E E OC Qc R Q Pc
private def D57 := F L L Yc Da Ga E57 Zc
private def Y56 := F Ea Z56 U U D57 Eh Ra
private def J57 := F O J Mf D D D Oh
private def I57 := F E E J57 Qc R Q Pc
private def L57 := F Qc R Q NC Pc E E
private def H57 := F L I57 Yc Da L57 Zc L
private def N57 := F Pc E E Qc R Q OC
private def O57 := F Q Pc E E AO Qc R
private def M57 := F L N57 Yc Da Ga O57 Zc
private def G57 := F H57 Ea Ra M57 Bf U U
private def X56 := F Y56 Pf M Qf G57 V Yb
private def W56 := F Uc A Hc H A X56 N
private def V56 := F S G W56 W Ub G Rb
private def D56 := F E56 P V56 Ha Mc P Jd
private def V57 := F Pc E E Qc R Q PC
private def W57 := F Q Pc E E MV Qc R
private def U57 := F Yc Da V57 Zc L L W57
private def Y57 := F ZN Qc R Q Pc E E
private def X57 := F Yc Da Ga Y57 Zc L L
private def T57 := F Bf U U U57 Ea Ra X57
private def B58 := F E E PC Qc R Q Pc
private def A58 := F Yc Da Ga Zc L L B58
private def Z57 := F Eh Ra Ea A58 Bf U Xl
private def S57 := F T57 V Yb Z57 Tm M Qf
private def R57 := F A S57 N Uc A Hc H
private def Q57 := F G R57 W Ub G Rb S
private def P57 := F Ia Mc P Ha Q57 P Jd
private def B56 := F D56 Y Wg Ma Y P57 Ua
private def WN := F Z52 Pd Gg X Oa B56 Aa
private def We := C [(36,14,0,0),(9,4,0,1)]
private def Na := C [(35,14,0,0)]
private def Ba := C [(36,14,0,0)]
private def Ym := F B B B B We Na Ba
private def Zm := F We Na Ba B B B B
private def QC := F B B B Ba Na Ba B
private def Qp := F Na Ba B B B B We
private def Mr := F B We Na Ba B B B
private def Io := F B B We Na Ba B B
private def Ru := F Ba B B B B Ba Na
private def Su := F B B B We Na Ba B
private def Ae := C [(36,14,0,0),(23,9,0,1)]
private def RC := F B B B Ae Na Ba B
private def Rp := F Na Ba B B B B Ae
private def Tu := F B B B B Ae Na Ba
private def Nr := F Ae Na Ba B B B B
private def Uu := F B B Ae Na Ba B B
private def Vu := F Ba B B B B Ae Na
private def SC := F B Ae Na Ba B B B
private def Pr := F Ba B B B B We Na
private def N58 := F Xi O J Ph D D D
private def M58 := F E E Jg R Q N58 Lg
private def P58 := F O J Ph D D D Xi
private def O58 := F Lg E E P58 Jg R Q
private def L58 := F M58 Ah L L O58 Bh Da
private def S58 := F D Xi O J Ph Ph D
private def R58 := F Jg R Q Lg E E S58
private def U58 := F Ph D D Xi O J Ph
private def T58 := F U58 Lg E E Jg R Q
private def Q58 := F Ga R58 Ah L T58 Bh Da
private def J58 := F Sh U U L58 Ea Ra Q58
private def OV := F Xi O J Ph Ph D D
private def X58 := F E OV Jg R Q Lg E
private def W58 := F Ga Ah L L X58 Bh Da
private def V58 := F Dk Ra Ea W58 Sh U BB
private def I58 := F Ni J58 V Yb V58 Ei M
private def H58 := F Rd H A I58 N Td A
private def G58 := F Vc G Ic S G H58 W
private def E58 := F Sc Ip Ha G58 P Wc Ia
private def G59 := F YN Md E E Nd R Q
private def H59 := F R Q Md E E MC Nd
private def E59 := F Pe Da G59 Qe L L H59
private def L59 := F Sf D D Uh O J Sf
private def J59 := F E L59 Nd R Q Md E
private def I59 := F Pe Da Ga J59 Qe L L
private def D59 := F Ea E59 U U I59 Lj Ra
private def O59 := F R Q XN Md E E Nd
private def P59 := F MC Nd R Q Md E E
private def N59 := F Pe Da O59 Qe L L P59
private def S59 := F D D Uh O J Sf D
private def R59 := F Md E E S59 Nd R Q
private def T59 := F E Nd R Q LV Md E
private def Q59 := F Pe Da Ga R59 Qe L T59
private def M59 := F N59 Ea Ra Q59 Rh U Mk
private def B59 := F V Yb D59 Sg M Qh M59
private def A59 := F B59 N Td A Rd H A
private def Z58 := F W Vc G Ic S G A59
private def A60 := F J Sf D D D Uh O
private def Z59 := F R Q Md E E A60 Nd
private def B60 := F Md E E Nd R Q JV
private def Y59 := F Z59 Pe Da B60 Qe L L
private def E60 := F R Q YN Md E E Nd
private def G60 := F XN Nd R Q Md E E
private def D60 := F E60 Pe Da Ga G60 Qe L
private def X59 := F U U Y59 Ea Ra D60 Rh
private def L60 := F O J Sf Sf D D Uh
private def J60 := F Md E E L60 Nd R Q
private def N60 := F Uh O J Sf Sf D D
private def M60 := F E Nd R Q N60 Md E
private def I60 := F J60 Pe Da M60 Qe L L
private def H60 := F Ra Ea I60 Rh U DB Lj
private def W59 := F X59 V Yb H60 Sg M Qh
private def V59 := F H A W59 N Td A Rd
private def U59 := F Vc G W V59 G Ic S
private def Y58 := F Z58 Ha Sc P Wc U59 P
private def D58 := F Ua Xg Y Ma E58 Y Y58
private def W60 := F J Ph D D D Xi O
private def V60 := F Lg E E W60 Jg R Q
private def PV := F O J Ph Ph D D Xi
private def X60 := F E Jg R Q PV Lg E
private def U60 := F V60 Bh Da X60 Ah L L
private def Z60 := F R Q Lg E E OV Jg
private def Y60 := F L Bh Da Ga Z60 Ah L
private def T60 := F U U60 Ea Ra Y60 Sh U
private def D61 := F E PV Jg R Q Lg E
private def B61 := F D61 Bh Da Ga Ah L L
private def A61 := F Ea B61 Sh U Vt Dk Ra
private def S60 := F Ei M Ni T60 V Yb A61
private def R60 := F N Td A Rd H A S60
private def Q60 := F G R60 W Vc G Ic S
private def P60 := F Ia P Q60 Ha Sc P Wc
private def O60 := F Y Jh Ma Y Uj Ua P60
private def BO := F D58 Pd Hg Bi Oa O60 Aa
private def cert38_47 : Cert := ⟨13,508667304637,(F (F WN (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da (F R Q (F Wa D D Ym J O J) E E (F J Zm Wa D D Za O) Xb) Ec L Un (F (F D D QC J O J Wa) Q R (F Qp D D D Za O J) Pb E E)) Ea Ra (F Oc Da Ga (F Pb E E (F J Wa D D Mr J O) Q R (F O J Ym Wa D D Za)) L L (F E Xb R Q (F O J Wa D D Io Za) E E)) Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F Np W (F H H A (F (F Di (F L Vn (F E E (F D Ru J O J Wa D) Q R (F D D D Za O J Zm) Pb) Ga Da (F Xb R Q (F D D Qp J O J Wa) E E (F Io D D D Za O J)) Ec) Ea Ra (F L L (F E E LC Xb R Q (F J Wa D D Ym Za O)) Oc Da Ga (F (F O J Qp Wa D D Za) Pb E E (F Wa D D Su J O J) Q R)) Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra (F (F (F Jb D D RC J O J) Q R (F J Rp Jb D D Mb O) Ld E E) L L (F Q (F J Jb D D Tu Mb O) E E (F O J Nr Jb D D Mb) Ed R) Xe Da Ga) Bd U Ri (F L Wn (F (F D D D Mb O J Nr) Ld E E (F Ru J O J Jb D D) Q R) Ga Da (F E (F Uu D D D Mb O J) Ed R Q (F D Rp J O J Jb D) E) Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L (F R Q (F J O J Jb D D RC) E E (F D Mb O J Rp Jb D) Ed) Xe Da Xn (F (F O J Jb D D (F B B Ba Na Ba B B) J) Q R (F Mb O J Vu D D D) Ld E E) L) Bd U Gi (F (F R (F J (F Ba Na Ba B B B B) D D D Mb O) Ld E E (F D D (F B B B B Ba Na Ba) J O J Jb) Q) Ga Da (F E E (F O J SC D D D Mb) Ed R Q (F Jb D D Ru J O J)) Le L Ok))) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I (F Di (F L (F Pb E E (F Qp J O J Wa D D) Q R (F D D Za O J Mr D)) Ga Da (F (F Su Wa D D Za O J) Xb R Q (F D Zm Za O J Wa D) E E) Ec L) Ea Ra (F L (F (F J Wa D D QN Za O) E E E Xb R Q) Oc Da Ga (F R (F J Zm Wa D D Za O) Pb E E (F D D Ym Za O J Wa) Q) L) Ob U)) N Va) G Gb S G Yn) P (F S (F Rg N (F (F (F L L (F R (F D D Mb O J SC D) Ld E E (F J O J Jb D D Vu) Q) Ga Da (F E E (F Jb D D Mb O J Uu) Ed R Q (F Nr J O J Jb D D)) Le) Ea Ra (F L L (F R Q (F Jb D D Vu Mb O J) E E E Ed) Xe Da Ga (F (F D D Tu Mb O J Jb) Q R (F Nr Jb D D Mb O J) Ld E E)) Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F (F (F Q R (F SC D D D Mb O J) Ld E E (F D Ru J O J Jb D)) Ga Da (F (F Jb D D Rp J O J) E E (F J Uu D D D Mb O) Ed R Q) Le L Ok) Ea Ra (F (F Ed R Q (F O J Jb D D Tu Mb) E E (F Mb O J Nr Jb D D)) Xe Da Ga (F E (F J Jb D D RC J O) Q R (F O J Rp Jb D D Mb) Ld E) L L) Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh (F Da (F Xb R Q (F D D Pr Za O J Wa) E E (F Mr Wa D D Za O J)) Ec L L (F E (F D Ym J O J Wa D) Q R (F Wa D D Za O J Qp) Pb E) Ga) Ea Ra (F Da Ga (F Q Pb E E (F Wa D D Io Za O J) Q R) L L Dr Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La BO) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra (F Da Ga (F Q Pb E E (F O J Wa D D Zm Za) Q R) L L Yk Oc) Ob U Mh (F (F Xb R Q (F J Wa D D Su Za O) E E E) Ec L L (F E (F Wa D D Io J O J) Q R (F J Pr Wa D D Za O) Pb E) Ga Da) Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh (F Da (F E (F O J Qp Wa D D Za) Xb R Q (F Wa D D Su Za O J) E) Ec L L (F Pb E E (F D D Io J O J Wa) Q R (F Pr Wa D D Za O J)) Ga) Ea Ra (F Da Ga (F Q R Q Pb E E (F J Wa D D Zm Za O)) L L Yk Oc)) V Sa Jf Ab) A Ya) G (F A H H A (F (F (F Ga (F (F Zm J O J Wa D D) Q R (F D D Za O J Io Wa) Pb E E) L L (F Q (F D Mr Za O J Wa D) E E E Xb R) Oc Da) Ob U Mh (F Ec L L (F (F Za O J Ym D D D) Pb E E (F J Wa D D (F B Ba Na Ba B B B) J O) Q R) Ga Da (F E (F D Za O J Pr Wa D) Xb R Q (F O J Wa D D Io J) E)) Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll (F (F E (F Jb D D QC J O J) Q R (F J Rp D D D Mb O) Ld E) Ga Da (F R Q (F J Jb D D Tu J O) E E (F O J Nr D D D Mb) Ed) Le L Zn) Ea Ra (F (F E (F D D Mb O J Vu Jb) Ed R Q (F Mb O J Jb D D Uu) E) Xe Da Ga (F Ld E E (F O J Jb D D SC J) Q R (F Mb O J Tu Jb D D)) L L) Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da (F Ed R Q (F J O J Jb D D QC) E E (F D Mb O J Rp D D)) Le L Op (F E (F O J Jb D D (F B B Ba Na Ba B B) J) Q R (F Mb O J Ru D D D) Ld E) Ga) Ea Ra (F Da Ga (F (F D D D Mb O J RC) Ld E E (F (F B Ba Na Ba B B B) J O J Jb D D) Q R) L L (F E (F Vu Jb D D Mb O J) Ed R Q (F D Uu J O J Jb D) E) Xe) Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I (F U Mj (F L (F R (F Zm D D D Za O J) Pb E E (F D Ym J O J Wa D) Q) Ga Da (F E E (F J Mr Wa D D Za O) Xb R Q (F D D Pr Za O J Wa)) Ec L) Ea Ra (F L (F R Q (F O J Wa D D SN Za) E E E Xb) Oc Da Ga (F (F J Wa D D Io Za O) Q R (F O J Pr Wa D D Za) Pb E E) L) Ob) V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da (F (F O J Wa D D Ym J) E E (F Za O J Zm Wa D D) Xb R Q) Ec L Ao (F R (F O J Qp D D D Za) Pb E E (F Wa D D QC J O J) Q)) Ea Ra (F Oc Da Ga (F E (F J O J Wa D D Mr) Q R (F D Za O J Ym Wa D) Pb E) L L (F R Q (F Su Za O J Wa D D) E E E Xb)) Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b38_47_0 : batch 274877906944 1614907703296 1649267441664 cert38_47 0 15 := by decide +kernel
private theorem b38_47_15 : batch 274877906944 1614907703296 1649267441664 cert38_47 15 15 := by decide +kernel
private theorem b38_47_30 : batch 274877906944 1614907703296 1649267441664 cert38_47 30 15 := by decide +kernel
private theorem b38_47_45 : batch 274877906944 1614907703296 1649267441664 cert38_47 45 15 := by decide +kernel
private theorem b38_47_60 : batch 274877906944 1614907703296 1649267441664 cert38_47 60 15 := by decide +kernel
private theorem b38_47_75 : batch 274877906944 1614907703296 1649267441664 cert38_47 75 15 := by decide +kernel
private theorem b38_47_90 : batch 274877906944 1614907703296 1649267441664 cert38_47 90 15 := by decide +kernel
private theorem b38_47_105 : batch 274877906944 1614907703296 1649267441664 cert38_47 105 15 := by decide +kernel
private theorem ok38_47 : checks 274877906944 1614907703296 1649267441664 cert38_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b38_47_0 b38_47_15) b38_47_30) b38_47_45) b38_47_60) b38_47_75) b38_47_90) b38_47_105) (by decide +kernel) (by decide +kernel)
private def T := C [(37,14,0,0)]
private def Bj := C [(36,14,0,0),(26,10,0,1)]
private def Dl := C [(37,14,0,0),(26,10,0,1)]
private def Vd := C [(37,14,0,0),(26,10,0,0)]
private def Jo := F Na Ba Vd T T B Ba
private def Ge := C [(36,14,0,0),(26,10,0,0)]
private def El := F T T B Ba Na Ba Vd
private def TC := F T B Ba Na Ba Vd T
private def Lo := F Ge Na Ba B T T T
private def Qr := F Ba Vd T T B Ba Na
private def Bm := F T T T Ge Na Ba B
private def He := C [(37,14,0,0),(12,5,0,1)]
private def Rr := F T T B Ba Na Ba He
private def Yf := C [(36,14,0,0),(12,5,0,1)]
private def Wu := F T Yf Na Ba B T T
private def Mo := F Ba He T T B Ba Na
private def No := F He T T B Ba Na Ba
private def E61 := F Ba Na Ba He T T T
private def Sr := F E61 D D D Ve O J
private def Tr := F Yf Na Ba B T T T
private def UC := F B Ba Na Ba He T T
private def DO := F T B Ba Na Ba He T
private def VC := F J O Wu Ue D D DO
private def Od := C [(37,14,0,0),(12,5,0,0)]
private def Oo := F Od T T B Ba Na Ba
private def WC := F B Ba Na Ba Od T T
private def Mg := C [(36,14,0,0),(12,5,0,0)]
private def XC := F Na Ba B T T T Mg
private def ZC := F T B Ba Na Ba Od T
private def YC := F Dd D D ZC J O J
private def Dm := F Vd T T B Ba Na Ba
private def G61 := F Na Ba Vd T T T Ba
private def Ur := F G61 D D D Gd O J
private def Em := F T Ge Na Ba B T T
private def AD := F Na Ba B T T T Ge
private def Vr := F Ba Na Ba Vd T T B
private def BD := F B Ba Na Ba Vd T T
private def EO := F T Mg Na Ba B T T
private def Sp := F Ba Od T T B Ba Na
private def DD := F If O J Sp D D D
private def I61 := F T T T Ba Na Ba Od
private def H61 := F J O J Dd D D I61
private def Wr := F Je R Q H61 E E Dg
private def Xr := F T T Mg Na Ba B T
private def J61 := F Ba Od T T T Ba Na
private def Yr := F J J61 D D D If O
private def L61 := F T Ba Na Ba Vd T T
private def Zr := F D D D Gd O J L61
private def ED := F EO Dd D D ZC J O
private def M61 := F T T B Ba Na Ba Od
private def GD := F O J Dd D D M61 J
private def As := C [(33,12,0,0),(26,10,0,0)]
private def cert39_36 : Cert := ⟨13,508667304637,(F (F (F (F (F (F (F (F (F (F (F (F (F B Ba Na Ba T T T) J O (F Na Ba B T T T Bj) D D D) Q R (F D (F T T Bj Na Ba B T) J O J (F T T B Ba Na Ba Dl) D) E E Hi) Ga Da (F Q (F D (F T B Ba Na Ba Dl T) J O (F Bj Na Ba B T T T) D D) E E (F D D (F T T T Bj Na Ba B) Pp O J (F Dl T T B Ba Na Ba)) Q R) L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da (F (F Gd O J Jo D D D) Q R Q (F (F T T Ge Na Ba B T) Ud D D El J O) E E) L L Db (F E Hi (F D D D TC J O Lo) Q R (F J Qr D D Bm Gd O) E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja (F (F E E (F D Rr J O Wu Ue D) Q R (F D D (F B T T T Yf Na Ba) Ve O J Mo) E) Ga Da (F Th R Q (F D D No J O J Ue) E E Sr) L L Db)) I Se M) N (F I (F Ea Lc Ja U U Ja (F Db (F Q R (F Ve O J No D D (F T T Yf Na Ba B T)) E E E (F Tr D D D UC J O)) Ga Da (F VC E E (F D Ve O J Mo D D) Q R Q) L L)) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db (F E E E (F Ue D D DO J O Tr) Q R (F J Mo D D D Ve O)) Ga Da (F Ek Th R Q (F J Ue D D Rr J O) E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja (F Db (F (F (F T T T Yf Na Ba B) Ve O J No D D) E E E (F O Tr D D D UC J) Q R) Ga Da (F E (F D D Ve O J Mo D) Q R Q VC E) L L) Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja (F (F (F D D Rr J O Wu Ue) Q R (F (F Na Ba He T T B Ba) D D D Ve O J) E E E) Ga Da (F Q (F Ue D D No J O J) E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L Db (F (F J Oo D D D If O) E E E (F D D WC J O XC Dd) Q R) Ga Da (F E Dg Je R Q YC E) L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja (F (F E E E (F TC J O Lo Ud D D) Q R (F D Bm Gd O J Dm D)) Ga Da (F Ur Ai R Q (F D El J O Em Ud D) E E) L L Db) Ea Ib) I Jc) A (F M I (F Ja U U Ja (F Db (F (F AD D D D Vr J O) Q R (F O J El D D Em Gd) E E Hi) Ga Da (F Q (F O Lo Ud D D BD J) E E (F Gd O J Dm D D D) Q R) L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db (F E E (F O EO Dd D D ZC J) Q R DD Bo) Ga Da Wr L) Ea Ib Ja)) N (F I M M I (F U U Ja (F L L Db (F Q R (F Oo D D Xr If O J) E E E (F D WC J O XC Dd D)) Ga Da (F YC E E Yr Je R Q)) Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db (F E (F D D Oo J O Xr Dd) Q R (F (F Ba Na Ba Od T T B) D D D If O J) E E) Ga Da (F R Q (F Dd D D Sp J O J) E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja (F L L Db (F E E E (F D Oo J O Xr Dd D) Q R (F D D D If O J (F Na Ba Od T T B Ba))) Ga Da (F (F J (F T Ba Na Ba Od T T) D D D If O) Je R Q (F D D Sp J O J Dd) E E)) Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja (F Db (F (F O J Jo D D (F B T T T Ge Na Ba) Gd) E E E (F D D D El J O Em) Q R) Ga Da (F E (F Gd O J Vr D D D) Q R Q (F Bm Ud D D Dm J O) E) L L)) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja (F (F (F Qr J O Bm Ud D D) Q R (F D AD Gd O J Vr D) E E E) Ga Da (F Q (F D Jo J O J Ud D) E E Zr Ai R) L L Db)) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db (F ED Q R (F O J Sp D D D If) E E E) Ga Da (F Q GD E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da (F R Q (F El J O Em Ud D D) E E (F D D Gd O J Qr D) Q) L L Db (F (F J O Lo D D D BD) Q R (F Bm Gd O J Dm D D) E E E)) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da (F E As Ai R Q (F Ud D D Dm J O J) E) L L Db (F E E E (F D D El J O Em Ud) Q R (F Jo D D D Gd O J)) Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja (F (F R DD E E E ED Q) Ga Da (F E E Dg Je R Q GD) L L Db) Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok39_36 : checks 549755813888 2473901162496 2542620639232 cert39_36 := by decide +kernel
private def Xc := C [(37,14,0,0),(23,9,0,1)]
private def Tp := C [(36,14,0,0),(23,9,0,0)]
private def Gm := C [(37,14,0,0),(23,9,0,0)]
private def Po := F B Tp Na Ba Gm T T
private def An := F T T B Tp Na Ba Gm
private def Qo := F Tp Na Ba Gm T T B
private def Hm := F T B Tp Na Ba Gm T
private def Im := F Gm T T B Tp Na Ba
private def HD := F B Ba Na Ba Gm T T
private def Bn := F Ba Gm T T B Tp Na
private def Me := C [(37,14,0,0),(9,4,0,1)]
private def Ro := F T B We Na Ba Me T
private def So := F Ba Me T T B We Na
private def Bs := F Na Ba Me T T B We
private def Jm := F T T B We Na Ba Me
private def Xu := F We Na Ba Me T T B
private def ID := F Me T T B We Na Ba
private def Lm := F B We Na Ba Me T T
private def JD := F J Wa D D Xu J O
private def Uo := C [(36,14,0,0),(9,4,0,0)]
private def Vo := C [(37,14,0,0),(9,4,0,0)]
private def Ds := F T B Uo Na Ba Vo T
private def Yu := F Ba Vo T T B Uo Na
private def Es := F T T B Uo Na Ba Vo
private def Gs := F Na Ba Vo T T B Uo
private def Hs := F Uo Na Ba Vo T T B
private def Js := F B Uo Na Ba Vo T T
private def LD := F Hf O J Yu Ze D D
private def MD := F O J Qd D D An Wd
private def Ls := F Na Ba Gm T T B Tp
private def ND := F D D Wd O J Bn Qd
private def cert39_41 : Cert := ⟨13,508667304637,(F (F (F (F (F (F (F (F (F (F (F (F (F B Ba Na Ba Xc T T) J O J Jb D D) Q R (F D D Mb O J (F T T B Ba Na Ba Xc) D) Ld E E) Ga Da (F Q (F D (F T B Ba Na Ba Xc T) J O J Jb D) E E (F D D D Mb O J (F Xc T T B Ae Na Ba)) Ed R) Le L Db) Ea Ra (F (F (F O J (F T T B Ae Na Ba Xc) Jb D D Mb) Ed R Q (F Jb D D (F Ae Na Ba Xc T T B) J O J) E E) Xe Da Ga (F E E (F D D (F Na Ba Xc T T B Ba) J O J Jb) Q R (F (F T B Ae Na Ba Xc T) D D D Mb O J) Ld) L L) Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra (F L L (F Te R Q (F D Po Wd O J Qd D) E E (F Qd D D Wd O J An)) Qg Da Ga (F E (F Qo J O J Qd D D) Q R (F D D Wd O J Hm Qd) Ye E)) Gf U Ja (F Db (F Q R (F Wd O J Im D D D) Ye E E (F J Qd D D HD J O)) Ga Da (F (F J O J Qd D D Hm) E E (F D Wd O J Bn D D) Te R Q) Bg L)) V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F (F Ec L L (F Pb E E (F Wa D D Ro J O J) Q R (F J So D D D Za O)) Ga Da (F (F Za O J Bs Wa D D) Xb R Q (F J Wa D D Jm Za O) E E)) Ea Ra (F (F Q R (F D Za O J Jm Wa D) Pb E E (F O J Wa D D Xu Za)) L L IN Oc Da Ga) Ob U Ja) V Sa I) A Ya H A A) W (F A (F I (F Ja (F Db (F (F D Za O J ID D D) Pb E E (F O J Wa D D (F B Ba Na Ba Me T T) J) Q R) Ga Da (F E (F D D Za O J So Wa) Xb R Q (F J O J Wa D D Ro) E) Ec L) Ea Ra (F L (F Q (F D D Lm Za O J Wa) E E E Xb R) Oc Da Ga (F Q R (F Wa D D Za O J Ro) Pb E E (F Xu J O J Wa D D)) L) Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja (F Ga Da (F Q (F Za O J Wa D D Lm) E E E Xb R) Ec L L (F Q R (F Za O J Jm Wa D D) Pb E E JD)) Ea Ra (F Oc Da Ga (F E E (F Bs Za O J Wa D D) Q R Q Pb) L L Am)) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I (F Ja (F (F E E JD Q R (F O J Jm Wa D D Za) Pb) Ga Da (F Xb R Q (F O J Wa D D Lm Za) E E (F Za O J ID Wa D D)) Ec L L) Ea Ra (F Am Oc Da Ga (F Q Pb E E (F Za O J Wa D D So) Q R) L L) Ob U) V Sa) A Ya H A) G (F H A (F M I (F U Ja (F Da (F (F Wa D D Za O J Jm) Xb R Q (F Lm J O J Wa D D) E E) Ec L L (F E E (F J O J Wa D D (F Na Ba Me T T B Ba)) Q R (F D Za O J Ro D D) Pb) Ga) Ea Ra (F Da Ga (F R (F Lm Wa D D Za O J) Pb E E (F D So J O J Wa D) Q) L L (F E E E Xb R Q (F D D Bs Za O J Wa)) Oc) Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G (F H H A (F M I (F Ja (F (F (F Ze D D Ds J O J) Q R (F J Yu Ze D D Hf O) Df E E) Ga Da (F Q (F J Ze D D Es Hf O) E E (F O J Gs Ze D D Hf) Gh R) Nh L L) Ea Ra (F Zk Lh Da Ga (F E E (F O J Ze D D Hs Hf) Q R Q Df) L L) Rf U) V Ac I Gc) N Nb A) W Nc) P) Y (F (F G Qn W (F H A (F I (F (F Nh L L (F E (F D D (F Vo T T B Uo Na Ba) J O J Ze) Q R (F Hs D D D Hf O J) Df E) Ga Da (F R Q (F Ze D D Yu Hf O J) E E (F J Js Ze D D Hf O) Gh)) Ea Ra (F (F LD Df E E (F J Ze D D Ds Hf O) Q R) L L NN Lh Da Ga) Rf U Ja) V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra (F Ga (F Q R (F O J Bn Qd D D Wd) Ye E E (F Qd D D Hm Wd O J)) L L (F MD E E E Te R Q) Qg Da) Gf U Ja (F Bg L L (F Ye E E (F D Im J O J Qd D) Q R (F D D D Wd O J Ls)) Ga Da (F (F J Po Qd D D Wd O) Te R Q (F D D Bn J O J Qd) E E)) Ea) V Ac I Gc) A Rc H A A N) G (F (F (F Ea Ra (F L L (F Q (F An Wd O J Qd D D) E E ND Te R) Qg Da Ga (F Q R (F D Wd O J Im Qd D) Ye E E (F O J Qd D D Po J))) Gf U Ja (F Db (F (F O J Ls D D D Wd) Ye E E (F Qd D D (F T T B Ba Na Ba Gm) J O J) Q R) Ga Da (F E (F Wd O J Qo D D D) Te R Q (F J Qd D D Im J O) E) Bg L)) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja (F (F E E Gh R Q (F Hf O J Ze D D Js) E) Nh L L (F Df E E (F O J Ze D D Hs J) Q R (F Hf O J Es Ze D D)) Ga Da) Ea Ra (F Ga (F Q R Q Df E E (F Gs Hf O J Ze D D)) L L Zk Lh Da)) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I (F (F L (F (F J Qd D D Hm J O) Q R (F O J Bn D D D Wd) Ye E E) Ga Da (F Q MD E E (F Wd O J Ls Qd D D) Te R) Bg L) Ea Ra (F L PN Qg Da Ga (F E E (F Wd O J Qd D D Qo) Q R (F D Wd O J An Qd D) Ye) L) Gf U Ja) V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I (F (F Ga Da (F R Q (F An J O J Qd D D) E E ND Te) Bg L Db (F (F J O J Qd D D HD) Q R (F D Wd O J Im D D) Ye E E)) Ea Ra (F Qg Da Ga (F Ye E E (F D Qo J O J Qd D) Q R (F Qd D D Wd O J Hm)) L L (F E Te R Q (F D D Po Wd O J Qd) E E)) Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W (F H A (F (F U Ja (F (F R LD Df E E (F J Ze D D Ds J O) Q) Ga Da (F E E (F D Hf O J Gs Ze D) Gh R Q (F O J Ze D D Es Hf)) Nh L L) Ea Ra (F Zk Lh Da Ga (F (F Js Hf O J Ze D D) Q R Q Df E E) L L) Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem ok39_41 : checks 549755813888 2817498546176 2886218022912 cert39_41 := by decide +kernel
private def Nl := C [(6,4,0,0),(37,14,0,0)]
private def Ms := F Me T Nl B We Na Ba
private def OD := F Na Ba Me T Nl B We
private def PD := F B We Na Ba Me T Nl
private def QD := F Nl B We Na Ba Me T
private def Ol := C [(6,5,0,0),(37,14,0,0)]
private def Ns := F We Na Ba Me T Ol B
private def Zu := F Na Ba Me T Ol B We
private def RD := F Me T Ol B We Na Ba
private def SD := F T Ol B We Na Ba Me
private def Gl := C [(6,6,0,0),(37,14,0,0)]
private def TD := F Na Ba Xc T Gl B Ae
private def UD := F Xc T Gl B Ae Na Ba
private def Up := F Ae Na Ba Xc T Gl B
private def VD := F Gl B Ae Na Ba Xc T
private def Pl := C [(6,9,0,0),(37,14,0,0)]
private def WD := F T Pl B Ae Na Ba Xc
private def XD := F Na Ba Xc T Pl B Ae
private def YD := C [(6,11,0,0),(37,14,0,0)]
private def Av := C [(6,13,0,0),(37,14,0,0)]
private def Dn := C [(6,10,0,0),(37,14,0,0)]
private def N61 := C [(6,5,0,0),(2,1,0,0),(37,14,0,0)]
private def O61 := C [(6,6,0,0),(2,1,0,0),(37,14,0,0)]
private def GO := F Ba Xc T Gl B Ae Na
private def P61 := C [(6,11,0,0),(2,1,0,0),(37,14,0,0)]
private def Q61 := C [(6,13,0,0),(2,1,0,0),(37,14,0,0)]
private def Rk := C [(2,4,0,0),(37,14,0,0)]
private def Os := F We Na Ba Me T Rk B
private def ZD := F T Rk B We Na Ba Me
private def Wo := F Rk B We Na Ba Me T
private def Ps := F Ba Me T Rk B We Na
private def Pk := C [(2,6,0,0),(37,14,0,0)]
private def AE := F Xc T Pk B Ae Na Ba
private def Bv := C [(2,10,0,0),(37,14,0,0)]
private def HO := C [(2,13,0,0),(37,14,0,0)]
private def JO := C [(2,11,0,0),(37,14,0,0)]
private def En := C [(2,9,0,0),(37,14,0,0)]
private def Sk := C [(2,5,0,0),(37,14,0,0)]
private def BE := F We Na Ba Me T Sk B
private def Qs := F Me T Sk B We Na Ba
private def DE := F B We Na Ba Me T Sk
private def EE := F Ba Me T Sk B We Na
private def cert39_47 : Cert := ⟨13,508667304637,(F (F WN (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da (F R Q (F Wa D D Ms J O J) E E (F J (F We Na Ba Me T Nl B) Wa D D Za O) Xb) Ec L Un (F (F D D (F Nl Nl B Ba Na Ba Me) J O J Wa) Q R (F OD D D D Za O J) Pb E E)) Ea Ra (F Oc Da Ga (F Pb E E (F J Wa D D PD J O) Q R (F O J Ms Wa D D Za)) L L (F E Xb R Q (F O J Wa D D QD Za) E E)) Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F Np W (F H H A (F (F Di (F L Vn (F E E (F D (F Ba Me Ol Ol B Ba Na) J O J Wa D) Q R (F D D D Za O J Ns) Pb) Ga Da (F Xb R Q (F D D Zu J O J Wa) E E (F (F Ol B We Na Ba Me T) D D D Za O J)) Ec) Ea Ra (F L L (F E E LC Xb R Q (F J Wa D D RD Za O)) Oc Da Ga (F (F O J Zu Wa D D Za) Pb E E (F Wa D D SD J O J) Q R)) Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra (F (F (F Jb D D (F T Gl B Ae Na Ba Xc) J O J) Q R (F J TD Jb D D Mb O) Ld E E) L L (F Q (F J Jb D D UD Mb O) E E (F O J Up Jb D D Mb) Ed R) Xe Da Ga) Bd U Ri (F L Wn (F (F D D D Mb O J Up) Ld E E (F (F Ba Xc Gl Gl B Ba Na) J O J Jb D D) Q R) Ga Da (F E (F VD D D D Mb O J) Ed R Q (F D TD J O J Jb D) E) Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L (F R Q (F J O J Jb D D WD) E E (F D Mb O J XD Jb D) Ed) Xe Da Xn (F (F O J Jb D D (F Pl B Ba Na Ba Xc Pl) J) Q R (F Mb O J (F Ba Xc T Pl B Ae Na) D D D) Ld E E) L) Bd U Gi (F (F R (F J (F Ba Na Ba Xc YD YD B) D D D Mb O) Ld E E (F D D (F Xc Av Av B Ba Na Ba) J O J Jb) Q) Ga Da (F E E (F O J (F B Ae Na Ba Xc T Dn) D D D Mb) Ed R Q (F Jb D D (F Ba Xc Dn Dn B Ba Na) J O J)) Le L Ok))) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I (F Di (F L (F Pb E E (F (F Na Ba Me T N61 B We) J O J Wa D D) Q R (F D D Za O J (F B We Na Ba Me T Ol) D)) Ga Da (F (F SD Wa D D Za O J) Xb R Q (F D Ns Za O J Wa D) E E) Ec L) Ea Ra (F L (F (F J Wa D D Qu Za O) E E E Xb R Q) Oc Da Ga (F R (F J Ns Wa D D Za O) Pb E E (F D D RD Za O J Wa) Q) L) Ob U)) N Va) G Gb S G Yn) P (F S (F Rg N (F (F (F L L (F R (F D D Mb O J (F B Ae Na Ba Xc T Gl) D) Ld E E (F J O J Jb D D (F Ba Xc T O61 B Ae Na)) Q) Ga Da (F E E (F Jb D D Mb O J VD) Ed R Q (F Up J O J Jb D D)) Le) Ea Ra (F L L (F R Q (F Jb D D GO Mb O J) E E E Ed) Xe Da Ga (F (F D D UD Mb O J Jb) Q R (F Up Jb D D Mb O J) Ld E E)) Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F (F (F Q R (F (F B Ae Na Ba Xc T P61) D D D Mb O J) Ld E E (F D (F Ba Xc Av Q61 B Ba Na) J O J Jb D)) Ga Da (F (F Jb D D (F Na Ba Xc T Dn B Ae) J O J) E E (F J (F Dn B Ae Na Ba Xc T) D D D Mb O) Ed R Q) Le L Ok) Ea Ra (F (F Ed R Q (F O J Jb D D (F Xc T Pl B Ae Na Ba) Mb) E E (F Mb O J (F Ae Na Ba Xc T Pl B) Jb D D)) Xe Da Ga (F E (F J Jb D D WD J O) Q R (F O J XD Jb D D Mb) Ld E) L L) Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh (F Da (F Xb R Q (F D D (F Ba Me T Nl B We Na) Za O J Wa) E E (F PD Wa D D Za O J)) Ec L L (F E (F D Ms J O J Wa D) Q R (F Wa D D Za O J OD) Pb E) Ga) Ea Ra (F Da Ga (F Q Pb E E (F Wa D D QD Za O J) Q R) L L Dr Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La BO) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra (F Da Ga (F Q Pb E E (F O J Wa D D Os Za) Q R) L L Yk Oc) Ob U Mh (F (F Xb R Q (F J Wa D D ZD Za O) E E E) Ec L L (F E (F Wa D D Wo J O J) Q R (F J Ps Wa D D Za O) Pb E) Ga Da) Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh (F Da (F E (F O J (F Na Ba Me T Rk B We) Wa D D Za) Xb R Q (F Wa D D ZD Za O J) E) Ec L L (F Pb E E (F D D Wo J O J Wa) Q R (F Ps Wa D D Za O J)) Ga) Ea Ra (F Da Ga (F Q R Q Pb E E (F J Wa D D Os Za O)) L L Yk Oc)) V Sa Jf Ab) A Ya) G (F A H H A (F (F (F Ga (F (F Os J O J Wa D D) Q R (F D D Za O J Wo Wa) Pb E E) L L (F Q (F D (F B We Na Ba Me T Rk) Za O J Wa D) E E E Xb R) Oc Da) Ob U Mh (F Ec L L (F (F Za O J (F Me T Rk B We Na Ba) D D D) Pb E E (F J Wa D D (F B Ba Na Ba Me Rk Rk) J O) Q R) Ga Da (F E (F D Za O J Ps Wa D) Xb R Q (F O J Wa D D Wo J) E)) Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll (F (F E (F Jb D D (F Pk Pk B Ba Na Ba Xc) J O J) Q R (F J (F Na Ba Xc T Pk B Ae) D D D Mb O) Ld E) Ga Da (F R Q (F J Jb D D AE J O) E E (F O J (F Ae Na Ba Xc T Pk B) D D D Mb) Ed) Le L Zn) Ea Ra (F (F E (F D D Mb O J (F Ba Xc T Pk B Ae Na) Jb) Ed R Q (F Mb O J Jb D D (F Pk B Ae Na Ba Xc T)) E) Xe Da Ga (F Ld E E (F O J Jb D D (F B Ae Na Ba Xc T Pk) J) Q R (F Mb O J AE Jb D D)) L L) Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da (F Ed R Q (F J O J Jb D D (F Bv Bv B Ba Na Ba Xc)) E E (F D Mb O J (F Na Ba Xc T Bv B Ae) D D)) Le L Op (F E (F O J Jb D D (F HO B Ba Na Ba Xc HO) J) Q R (F Mb O J (F Ba Xc JO JO B Ba Na) D D D) Ld E) Ga) Ea Ra (F Da Ga (F (F D D D Mb O J (F T En B Ae Na Ba Xc)) Ld E E (F (F B Ba Na Ba Xc En En) J O J Jb D D) Q R) L L (F E (F (F Ba Xc T En B Ae Na) Jb D D Mb O J) Ed R Q (F D (F En B Ae Na Ba Xc T) J O J Jb D) E) Xe) Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I (F U Mj (F L (F R (F BE D D D Za O J) Pb E E (F D Qs J O J Wa D) Q) Ga Da (F E E (F J DE Wa D D Za O) Xb R Q (F D D EE Za O J Wa)) Ec L) Ea Ra (F L (F R Q (F O J Wa D D Qu Za) E E E Xb) Oc Da Ga (F (F J Wa D D (F Sk B We Na Ba Me T) Za O) Q R (F O J EE Wa D D Za) Pb E E) L) Ob) V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da (F (F O J Wa D D Qs J) E E (F Za O J BE Wa D D) Xb R Q) Ec L Ao (F R (F O J (F Na Ba Me T Sk B We) D D D Za) Pb E E (F Wa D D (F Sk Sk B Ba Na Ba Me) J O J) Q)) Ea Ra (F Oc Da Ga (F E (F J O J Wa D D DE) Q R (F D Za O J Qs Wa D) Pb E) L L (F R Q (F (F T Sk B We Na Ba Me) Za O J Wa D D) E E E Xb)) Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem ok39_47 : checks 549755813888 3229815406592 3298534883328 cert39_47 := by decide +kernel
private def cert40_36 : Cert := ⟨13,508667304637,(F (F (F (F (F (F (F (F (F (F (F (F (F B Ba Na Ba T T T) J O (F Na Ba B T T T Bj) D D D) Q R (F D (F T T Bj Na Ba B T) J O J (F T T B Ba Na Ba Dl) D) E E Hi) Ga Da (F Q (F D (F T B Ba Na Ba Dl T) J O (F Bj Na Ba B T T T) D D) E E (F D D (F T T T Bj Na Ba B) Pp O J (F Dl T T B Ba Na Ba)) Q R) L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da (F (F Gd O J Jo D D D) Q R Q (F (F T T Ge Na Ba B T) Ud D D El J O) E E) L L Db (F E Hi (F D D D TC J O Lo) Q R (F J Qr D D Bm Gd O) E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja (F (F E E (F D Rr J O Wu Ue D) Q R (F D D (F B T T T Yf Na Ba) Ve O J Mo) E) Ga Da (F Th R Q (F D D No J O J Ue) E E Sr) L L Db)) I Se M) N (F I (F Ea Lc Ja U U Ja (F Db (F Q R (F Ve O J No D D (F T T Yf Na Ba B T)) E E E (F Tr D D D UC J O)) Ga Da (F VC E E (F D Ve O J Mo D D) Q R Q) L L)) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db (F E E E (F Ue D D DO J O Tr) Q R (F J Mo D D D Ve O)) Ga Da (F Ek Th R Q (F J Ue D D Rr J O) E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja (F Db (F (F (F T T T Yf Na Ba B) Ve O J No D D) E E E (F O Tr D D D UC J) Q R) Ga Da (F E (F D D Ve O J Mo D) Q R Q VC E) L L) Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja (F (F (F D D Rr J O Wu Ue) Q R (F (F Na Ba He T T B Ba) D D D Ve O J) E E E) Ga Da (F Q (F Ue D D No J O J) E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L Db (F (F J Oo D D D If O) E E E (F D D WC J O XC Dd) Q R) Ga Da (F E Dg Je R Q YC E) L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja (F (F E E E (F TC J O Lo Ud D D) Q R (F D Bm Gd O J Dm D)) Ga Da (F Ur Ai R Q (F D El J O Em Ud D) E E) L L Db) Ea Ib) I Jc) A (F M I (F Ja U U Ja (F Db (F (F AD D D D Vr J O) Q R (F O J El D D Em Gd) E E Hi) Ga Da (F Q (F O Lo Ud D D BD J) E E (F Gd O J Dm D D D) Q R) L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db (F E E (F O EO Dd D D ZC J) Q R DD Bo) Ga Da Wr L) Ea Ib Ja)) N (F I M M I (F U U Ja (F L L Db (F Q R (F Oo D D Xr If O J) E E E (F D WC J O XC Dd D)) Ga Da (F YC E E Yr Je R Q)) Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db (F E (F D D Oo J O Xr Dd) Q R (F (F Ba Na Ba Od T T B) D D D If O J) E E) Ga Da (F R Q (F Dd D D Sp J O J) E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja (F L L Db (F E E E (F D Oo J O Xr Dd D) Q R (F D D D If O J (F Na Ba Od T T B Ba))) Ga Da (F Dg Je R Q (F D D Sp J O J Dd) E E)) Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja (F Db (F (F O J Jo D D (F B T T T Ge Na Ba) Gd) E E E (F D D D El J O Em) Q R) Ga Da (F E (F Gd O J Vr D D D) Q R Q (F Bm Ud D D Dm J O) E) L L)) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja (F (F (F Qr J O Bm Ud D D) Q R (F D AD Gd O J Vr D) E E E) Ga Da (F Q (F D Jo J O J Ud D) E E Zr Ai R) L L Db)) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db (F ED Q R (F O J Sp D D D If) E E E) Ga Da (F Q GD E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da (F R Q (F El J O Em Ud D D) E E (F D D Gd O J Qr D) Q) L L Db (F (F J O Lo D D D BD) Q R (F Bm Gd O J Dm D D) E E E)) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da (F E As Ai R Q (F Ud D D Dm J O J) E) L L Db (F E E E (F D D El J O Em Ud) Q R (F Jo D D D Gd O J)) Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja (F (F R DD E E E ED Q) Ga Da (F E E Dg Je R Q GD) L L Db) Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem b40_36_0 : batch 1099511627776 4947802324992 5085241278464 cert40_36 0 42 := by decide +kernel
private theorem b40_36_42 : batch 1099511627776 4947802324992 5085241278464 cert40_36 42 42 := by decide +kernel
private theorem b40_36_84 : batch 1099511627776 4947802324992 5085241278464 cert40_36 84 42 := by decide +kernel
private theorem ok40_36 : checks 1099511627776 4947802324992 5085241278464 cert40_36 := finishBatch (joinBatch (joinBatch b40_36_0 b40_36_42) b40_36_84) (by decide +kernel) (by decide +kernel)
private def cert40_41 : Cert := ⟨13,508667304637,(F (F (F (F (F (F (F (F (F (F (F (F (F B Ba Na Ba Xc T T) J O J Jb D D) Q R (F D D Mb O J (F T T B Ba Na Ba Xc) D) Ld E E) Ga Da (F Q (F D (F T B Ba Na Ba Xc T) J O J Jb D) E E (F D D D Mb O J (F Xc T T B Ae Na Ba)) Ed R) Le L Db) Ea Ra (F (F (F O J (F T T B Ae Na Ba Xc) Jb D D Mb) Ed R Q (F Jb D D (F Ae Na Ba Xc T T B) J O J) E E) Xe Da Ga (F E E (F D D (F Na Ba Xc T T B Ba) J O J Jb) Q R (F (F T B Ae Na Ba Xc T) D D D Mb O J) Ld) L L) Bd U Ja) V Sa I M M I) N Va A H H A) W Eb G S (F A Ya H A A N (F I (F Ea Ra (F L L (F Te R Q (F D Po Wd O J Qd D) E E (F Qd D D Wd O J An)) Qg Da Ga (F E (F Qo J O J Qd D D) Q R (F D D Wd O J Hm Qd) Ye E)) Gf U Ja (F Db (F Q R (F Wd O J Im D D D) Ye E E (F J Qd D D HD J O)) Ga Da (F (F J O J Qd D D Hm) E E (F D Wd O J Bn D D) Te R Q) Bg L)) V Sa I M M)) G) Ha Tb Hb Ia (F S G (F N (F Ab M I (F (F Ec L L (F Pb E E (F Wa D D Ro J O J) Q R (F J So D D D Za O)) Ga Da (F (F Za O J Bs Wa D D) Xb R Q (F J Wa D D Jm Za O) E E)) Ea Ra (F (F Q R (F D Za O J Jm Wa D) Pb E E (F O J Wa D D Xu Za)) L L IN Oc Da Ga) Ob U Ja) V Sa I) A Ya H A A) W (F A (F I (F Ja (F Db (F (F D Za O J ID D D) Pb E E (F O J Wa D D (F B Ba Na Ba Me T T) J) Q R) Ga Da (F E (F D D Za O J So Wa) Xb R Q (F J O J Wa D D Ro) E) Ec L) Ea Ra (F L (F Q (F D D Lm Za O J Wa) E E E Xb R) Oc Da Ga (F Q R (F Wa D D Za O J Ro) Pb E E (F Xu J O J Wa D D)) L) Ob U) V Sa I Ab M) N Va A H H) G Gb) P) Ua Zb Qa Ma (F (F S G G W (F A H H A (F Ab M I (F Ob U Ja (F Ga Da (F Q (F Za O J Wa D D Lm) E E E Xb R) Ec L L (F Q R (F Za O J Jm Wa D D) Pb E E JD)) Ea Ra (F Oc Da Ga (F E E (F Bs Za O J Wa D D) Q R Q Pb) L L Am)) V Sa I) N Va) G Gb) Ha (F W Eb G S (F A N (F I Ab M I (F Ja (F (F E E JD Q R (F O J Jm Wa D D Za) Pb) Ga Da (F Xb R Q (F O J Wa D D Lm Za) E E (F Za O J ID Wa D D)) Ec L L) Ea Ra (F Am Oc Da Ga (F Q Pb E E (F Za O J Wa D D So) Q R) L L) Ob U) V Sa) A Ya H A) G (F H A (F M I (F U Ja (F Da (F (F Wa D D Za O J Jm) Xb R Q (F Lm J O J Wa D D) E E) Ec L L (F E E (F J O J Wa D D (F Na Ba Me T T B Ba)) Q R (F D Za O J Ro D D) Pb) Ga) Ea Ra (F Da Ga (F R (F Lm Wa D D Za O J) Pb E E (F D So J O J Wa D) Q) L L (F E E E Xb R Q (F D D Bs Za O J Wa)) Oc) Ob) V Sa I Ab) N Va A H)) P Sb Ia P) Y) Dc Aa X Oa X Aa) Ng La Z Ta Z La) Ef Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma (F Oe Ia P Gj Ha (F G S Pn G (F H H A (F M I (F Ja (F (F (F Ze D D Ds J O J) Q R (F J Yu Ze D D Hf O) Df E E) Ga Da (F Q (F J Ze D D Es Hf O) E E (F O J Gs Ze D D Hf) Gh R) Nh L L) Ea Ra (F Zk Lh Da Ga (F E E (F O J Ze D D Hs Hf) Q R Q Df) L L) Rf U) V Ac I Gc) N Nb A) W Nc) P) Y (F (F G Qn W (F H A (F I (F (F Nh L L (F E (F D D (F Vo T T B Uo Na Ba) J O J Ze) Q R (F Hs D D D Hf O J) Df E) Ga Da (F R Q (F Ze D D Yu Hf O J) E E (F J Js Ze D D Hf O) Gh)) Ea Ra (F (F LD Df E E (F J Ze D D Ds Hf O) Q R) L L NN Lh Da Ga) Rf U Ja) V Ac I Gc M) N Nb A H) G Zd S) P (F Nc G S (F (F M I (F Ra (F Ga (F Q R (F O J Bn Qd D D Wd) Ye E E (F Qd D D Hm Wd O J)) L L (F MD E E E Te R Q) Qg Da) Gf U Ja (F Bg L L (F Ye E E (F D Im J O J Qd D) Q R (F D D D Wd O J Ls)) Ga Da (F (F J Po Qd D D Wd O) Te R Q (F D D Bn J O J Qd) E E)) Ea) V Ac I Gc) A Rc H A A N) G (F (F (F Ea Ra (F L L (F Q (F An Wd O J Qd D D) E E ND Te R) Qg Da Ga (F Q R (F D Wd O J Im Qd D) Ye E E (F O J Qd D D Po J))) Gf U Ja (F Db (F (F O J Ls D D D Wd) Ye E E (F Qd D D (F T T B Ba Na Ba Gm) J O J) Q R) Ga Da (F E (F Wd O J Qo D D D) Te R Q (F J Qd D D Im J O) E) Bg L)) V Ac I M M I) N Nb A H H A) W) Ha Yd P Ia) Ua Sd Qa) Li Mi) Tg Z Ta Z La)),(F (F Ug La Z Ta Z La (F (F Ua Sd Qa Ma (F P Zj Ha (F Nc G S S G (F H H A (F I (F Rf U Ja (F (F E E Gh R Q (F Hf O J Ze D D Js) E) Nh L L (F Df E E (F O J Ze D D Hs J) Q R (F Hf O J Es Ze D D)) Ga Da) Ea Ra (F Ga (F Q R Q Df E E (F Gs Hf O J Ze D D)) L L Zk Lh Da)) V Ac I Gc M) N Nb A) W) P Oe Ia) Y (F (F W Nc G S (F (F I (F (F L (F (F J Qd D D Hm J O) Q R (F O J Bn D D D Wd) Ye E E) Ga Da (F Q MD E E (F Wd O J Ls Qd D D) Te R) Bg L) Ea Ra (F L PN Qg Da Ga (F E E (F Wd O J Qd D D Qo) Q R (F D Wd O J An Qd D) Ye) L) Gf U Ja) V Ac I Gc M) A Rc H A A N) G (F (F V Ac I Gc M I (F (F Ga Da (F R Q (F An J O J Qd D D) E E ND Te) Bg L Db (F (F J O J Qd D D HD) Q R (F D Wd O J Im D D) Ye E E)) Ea Ra (F Qg Da Ga (F Ye E E (F D Qo J O J Qd D) Q R (F Qd D D Wd O J Hm)) L L (F E Te R Q (F D D Po Wd O J Qd) E E)) Gf U Ja)) N Nb A H H A)) Ha Yd P Ia (F G Rn W (F H A (F (F U Ja (F (F R LD Df E E (F J Ze D D Ds J O) Q) Ga Da (F E E (F D Hf O J Gs Ze D) Gh R Q (F O J Ze D D Es Hf)) Nh L L) Ea Ra (F Zk Lh Da Ga (F (F Js Hf O J Ze D D) Q R Q Df E E) L L) Rf) V Ac I Gc M I) N Nb A H) G Zd S) P)) Uf Ie X Oa X Aa)) Vg Pa Bb Pa Xa Pa)⟩
private theorem b40_41_0 : batch 1099511627776 5634997092352 5772436045824 cert40_41 0 36 := by decide +kernel
private theorem b40_41_36 : batch 1099511627776 5634997092352 5772436045824 cert40_41 36 36 := by decide +kernel
private theorem ok40_41 : checks 1099511627776 5634997092352 5772436045824 cert40_41 := finishBatch (joinBatch b40_41_0 b40_41_36) (by decide +kernel) (by decide +kernel)
private def R61 := C [(6,6,0,0),(33,12,0,0),(23,9,0,1)]
private def cert40_47 : Cert := ⟨13,508667304637,(F (F WN (F Aa X Oa Ad Aa (F (F P Sb Ia P Sn Ha (F S Tn G (F A H H A (F I (F U Zh (F Ga Da (F R Q (F Wa D D Ms J O J) E E (F J (F We Na Ba Me T Nl B) Wa D D Za O) Xb) Ec L Un (F (F D D (F T Nl B Ba Na Ba Me) J O J Wa) Q R (F OD D D D Za O J) Pb E E)) Ea Ra (F Oc Da Ga (F Pb E E (F J Wa D D PD J O) Q R (F O J Ms Wa D D Za)) L L (F E Xb R Q (F O J Wa D D QD Za) E E)) Ob) V Sa De Ab M) N Va) W Eb G)) Y (F Ia (F Np W (F H H A (F (F Di (F L Vn (F E E (F D (F Ba Me T Ol B Ba Na) J O J Wa D) Q R (F D D D Za O J Ns) Pb) Ga Da (F Xb R Q (F D D Zu J O J Wa) E E (F (F Ol B We Na Ba Me T) D D D Za O J)) Ec) Ea Ra (F L L (F E E LC Xb R Q (F J Wa D D RD Za O)) Oc Da Ga (F (F O J Zu Wa D D Za) Pb E E (F Wa D D SD J O J) Q R)) Ob U) V Sa Af M M I) N Va A) G Gb S G) P (F G S (F N (F I (F Ea Ra (F (F (F Jb D D (F T Gl B Ae Na Ba Xc) J O J) Q R (F J TD Jb D D Mb O) Ld E E) L L (F Q (F J Jb D D UD Mb O) E E R61 Ed R) Xe Da Ga) Bd U Ri (F L Wn (F (F D D D Mb O J Up) Ld E E (F (F Ba Xc T Gl B Ba Na) J O J Jb D D) Q R) Ga Da (F E (F VD D D D Mb O J) Ed R Q (F D TD J O J Jb D) E) Le)) V Sa Dh M M) A Ya H A Rg) G (F A (F V Sa Pg M M I (F Ea Ra (F L (F R Q (F J O J Jb D D WD) E E (F D Mb O J XD Jb D) Ed) Xe Da Xn (F (F O J Jb D D (F Pl B Ba Na Ba Xc T) J) Q R (F Mb O J (F Ba Xc T Pl B Ae Na) D D D) Ld E E) L) Bd U Gi (F (F R (F J (F Ba Na Ba Xc T YD B) D D D Mb O) Ld E E (F D D (F Xc T Av B Ba Na Ba) J O J Jb) Q) Ga Da (F E E (F O J (F B Ae Na Ba Xc T Dn) D D D Mb) Ed R Q (F Jb D D (F Ba Xc T Dn B Ba Na) J O J)) Le L Ok))) N Va A H H) W Eb) Ha Tb Ig) Ua Zb Hd Ma) Dc) Zf Z Ta Z La) Wl Ag Pa Bb Pa Xa),(F (F (F Wb Ie X Oa Ad Aa (F Y (F P Ia (F W (F A H H A (F V Sa Af Ab M I (F Di (F L (F Pb E E (F Zu J O J Wa D D) Q R (F D D Za O J (F B We Na Ba Me T Ol) D)) Ga Da (F (F SD Wa D D Za O J) Xb R Q (F D Ns Za O J Wa D) E E) Ec L) Ea Ra (F L (F (F J Wa D D Qu Za O) E E E Xb R Q) Oc Da Ga (F R (F J Ns Wa D D Za O) Pb E E (F D D RD Za O J Wa) Q) L) Ob U)) N Va) G Gb S G Yn) P (F S (F Rg N (F (F (F L L (F R (F D D Mb O J (F B Ae Na Ba Xc T Gl) D) Ld E E (F J O J Jb D D GO) Q) Ga Da (F E E (F Jb D D Mb O J VD) Ed R Q (F Up J O J Jb D D)) Le) Ea Ra (F L L (F R Q (F Jb D D GO Mb O J) E E E Ed) Xe Da Ga (F (F D D UD Mb O J Jb) Q R (F Up Jb D D Mb O J) Ld E E)) Bd U Ri) V Sa Dh Ab M I) A Ya H A) G (F H A (F Sa Pg M M I (F (F (F Q R (F (F B Ae Na Ba Xc T YD) D D D Mb O J) Ld E E (F D (F Ba Xc T Av B Ba Na) J O J Jb D)) Ga Da (F (F Jb D D (F Na Ba Xc T Dn B Ae) J O J) E E (F J (F Dn B Ae Na Ba Xc T) D D D Mb O) Ed R Q) Le L Ok) Ea Ra (F (F Ed R Q (F O J Jb D D (F Xc T Pl B Ae Na Ba) Mb) E E (F Mb O J (F Ae Na Ba Xc T Pl B) Jb D D)) Xe Da Ga (F E (F J Jb D D WD J O) Q R (F O J XD Jb D D Mb) Ld E) L L) Bd U Gi) V) N Va A H) W Eb G) Ha Tb) Ua Zb Hd Ma (F P Sb Ia P Hj Ha (F Zl G (F Va A H H A (F (F Ob U Zh (F Da (F Xb R Q (F D D (F Ba Me T Nl B We Na) Za O J Wa) E E (F PD Wa D D Za O J)) Ec L L (F E (F D Ms J O J Wa D) Q R (F Wa D D Za O J OD) Pb E) Ga) Ea Ra (F Da Ga (F Q Pb E E (F Wa D D QD Za O J) Q R) L L Dr Oc)) V Sa De Ab M I) N) W Eb G S)))) Tf Z Ta Z La BO) (F La Z Ta Vh La (F Aa (F Zb Vf Ma (F Ia P (F G W (F N Va A H H A (F I (F Ra (F Da Ga (F Q Pb E E (F O J Wa D D Os Za) Q R) L L Yk Oc) Ob U Mh (F (F Xb R Q (F J Wa D D ZD Za O) E E E) Ec L L (F E (F Wa D D Wo J O J) Q R (F J Ps Wa D D Za O) Pb E) Ga Da) Ea) V Sa Jf Ab M)) G Gb S G) Ha (F G S (F H A Qi N (F M I (F Ob U Mh (F Da (F E (F O J (F Na Ba Me T Rk B We) Wa D D Za) Xb R Q (F Wa D D ZD Za O J) E) Ec L L (F Pb E E (F D D Wo J O J Wa) Q R (F Ps Wa D D Za O J)) Ga) Ea Ra (F Da Ga (F Q R Q Pb E E (F J Wa D D Os Za O)) L L Yk Oc)) V Sa Jf Ab) A Ya) G (F A H H A (F (F (F Ga (F (F Os J O J Wa D D) Q R (F D D Za O J Wo Wa) Pb E E) L L (F Q (F D (F B We Na Ba Me T Rk) Za O J Wa D) E E E Xb R) Oc Da) Ob U Mh (F Ec L L (F (F Za O J (F Me T Rk B We Na Ba) D D D) Pb E E (F J Wa D D (F B Ba Na Ba Me T Rk) J O) Q R) Ga Da (F E (F D Za O J Ps Wa D) Xb R Q (F O J Wa D D Wo J) E)) Ea Ra) V Sa Jf Ab M I) N Va) W Eb) P Sb) Y (F P (F Eb G S (F N (F (F Ll (F (F E (F Jb D D (F T Pk B Ba Na Ba Xc) J O J) Q R (F J (F Na Ba Xc T Pk B Ae) D D D Mb O) Ld E) Ga Da (F R Q (F J Jb D D AE J O) E E (F O J (F Ae Na Ba Xc T Pk B) D D D Mb) Ed) Le L Zn) Ea Ra (F (F E (F D D Mb O J (F Ba Xc T Pk B Ae Na) Jb) Ed R Q (F Mb O J Jb D D (F Pk B Ae Na Ba Xc T)) E) Xe Da Ga (F Ld E E (F O J Jb D D (F B Ae Na Ba Xc T Pk) J) Q R (F Mb O J AE Jb D D)) L L) Bd U) V Sa Ij M M I) A Ya H A Vi) G (F A (F Sa Aj M M I (F Ml (F Da (F Ed R Q (F J O J Jb D D (F T Bv B Ba Na Ba Xc)) E E (F D Mb O J (F Na Ba Xc T Bv B Ae) D D)) Le L Op (F E (F O J Jb D D (F HO B Ba Na Ba Xc T) J) Q R (F Mb O J (F Ba Xc T JO B Ba Na) D D D) Ld E) Ga) Ea Ra (F Da Ga (F (F D D D Mb O J (F T En B Ae Na Ba Xc)) Ld E E (F (F B Ba Na Ba Xc T En) J O J Jb D D) Q R) L L (F E (F (F Ba Xc T En B Ae Na) Jb D D Mb O J) Ed R Q (F D (F En B Ae Na Ba Xc T) J O J Jb D) E) Xe) Bd U) V) N Va A H H) W) Ha Tb Wh Ia (F (F A Ak N (F I (F U Mj (F L (F R (F BE D D D Za O J) Pb E E (F D Qs J O J Wa D) Q) Ga Da (F E E (F J DE Wa D D Za O) Xb R Q (F D D EE Za O J Wa)) Ec L) Ea Ra (F L (F R Q (F O J Wa D D Qu Za) E E E Xb) Oc Da Ga (F (F J Wa D D (F Sk B We Na Ba Me T) Za O) Q R (F O J EE Wa D D Za) Pb E E) L) Ob) V Sa Zg Ab M) A Ya H) W (F H H A (F V Sa Zg Ab M I (F U Mj (F Ga Da (F (F O J Wa D D Qs J) E E (F Za O J BE Wa D D) Xb R Q) Ec L Ao (F R (F O J (F Na Ba Me T Sk B We) D D D Za) Pb E E (F Wa D D (F T Sk B Ba Na Ba Me) J O J) Q)) Ea Ra (F Oc Da Ga (F E (F J O J Wa D D DE) Q R (F D Za O J Qs Wa D) Pb E) L L (F R Q (F (F T Sk B We Na Ba Me) Za O J Wa D D) E E E Xb)) Ob)) N Va A) G Gb S G)) Ua) Wb Aa X Oa Nf) Wf) Xf Bb Pa Xa Pa)⟩
private theorem b40_47_0 : batch 1099511627776 6459630813184 6597069766656 cert40_47 0 4 := by decide +kernel
private theorem b40_47_4 : batch 1099511627776 6459630813184 6597069766656 cert40_47 4 4 := by decide +kernel
private theorem b40_47_8 : batch 1099511627776 6459630813184 6597069766656 cert40_47 8 4 := by decide +kernel
private theorem b40_47_12 : batch 1099511627776 6459630813184 6597069766656 cert40_47 12 4 := by decide +kernel
private theorem b40_47_16 : batch 1099511627776 6459630813184 6597069766656 cert40_47 16 4 := by decide +kernel
private theorem b40_47_20 : batch 1099511627776 6459630813184 6597069766656 cert40_47 20 4 := by decide +kernel
private theorem b40_47_24 : batch 1099511627776 6459630813184 6597069766656 cert40_47 24 4 := by decide +kernel
private theorem b40_47_28 : batch 1099511627776 6459630813184 6597069766656 cert40_47 28 4 := by decide +kernel
private theorem ok40_47 : checks 1099511627776 6459630813184 6597069766656 cert40_47 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch (joinBatch b40_47_0 b40_47_4) b40_47_8) b40_47_12) b40_47_16) b40_47_20) b40_47_24) b40_47_28) (by decide +kernel) (by decide +kernel)
private def Vb := C [(39,15,0,0)]
private def Be := C [(38,15,0,0)]
private def Tk := F B Vb Be Vb B B B
private def Oj := F Be Vb B B B B Vb
private def Gk := F Vb B B B B Vb Be
private def Dj := F B B B Vb Be Vb B
private def Hl := F B B Vb Be Vb B B
private def Ej := F B B B B Vb Be Vb
private def Ql := F Vb Be Vb B B B B
private def LO := F T T T Ge Na Ba Gk
private def cert41_36 : Cert := ⟨14,1186890377486,(F (F (F (F (F (F (F (F (F (F (F (F (F Tk Ba Na Ba T T T) J O (F Na Ba Tk T T T Bj) D D D) Q R (F D (F T T Bj Na Ba Oj T) J O J (F T T Oj Ba Na Ba Dl) D) E E Hi) Ga Da (F Q (F D (F T Gk Ba Na Ba Dl T) J O (F Bj Na Ba Gk T T T) D D) E E (F D D (F T T T Bj Na Ba Dj) Pp O J (F Dl T T Dj Ba Na Ba)) Q R) L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da (F (F Gd O J (F Na Ba Vd T T Hl Ba) D D D) Q R Q (F (F T T Ge Na Ba Ej T) Ud D D (F T T Ej Ba Na Ba Vd) J O) E E) L L Db (F E Hi (F D D D (F T Ql Ba Na Ba Vd T) J O (F Ge Na Ba Ql T T T)) Q R (F J (F Ba Vd T T Gk Ba Na) D D LO Gd O) E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja (F (F E E (F D (F T T Ql Ba Na Ba He) J O (F T Yf Na Ba Ql T T) Ue D) Q R (F D D (F Oj T T T Yf Na Ba) Ve O J (F Ba He T T Gk Ba Na)) E) Ga Da (F Th R Q (F D D (F He T T Ej Ba Na Ba) J O J Ue) E E Sr) L L Db)) I Se M) N (F I (F Ea Lc Ja U U Ja (F Db (F Q R (F Ve O J (F He T T Oj Ba Na Ba) D D (F T T Yf Na Ba Oj T)) E E E (F (F Yf Na Ba Tk T T T) D D D (F Tk Ba Na Ba He T T) J O)) Ga Da (F (F J O (F T Yf Na Ba Gk T T) Ue D D (F T Gk Ba Na Ba He T)) E E (F D Ve O J (F Ba He T T Dj Ba Na) D D) Q R Q) L L)) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db (F E E E (F Ue D D (F T Oj Ba Na Ba He T) J O (F Yf Na Ba Oj T T T)) Q R (F J (F Ba He T T Ej Ba Na) D D D Ve O)) Ga Da (F Ek Th R Q (F J Ue D D (F T T Dj Ba Na Ba He) J O) E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja (F Db (F (F (F T T T Yf Na Ba Ej) Ve O J (F He T T Ej Ba Na Ba) D D) E E E (F O (F Yf Na Ba Oj T T T) D D D (F Oj Ba Na Ba He T T) J) Q R) Ga Da (F E (F D D Ve O J (F Ba He T T Tk Ba Na) D) Q R Q (F J O (F T Yf Na Ba Dj T T) Ue D D (F T Dj Ba Na Ba He T)) E) L L) Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja (F (F (F D D (F T T Gk Ba Na Ba He) J O (F T Yf Na Ba Gk T T) Ue) Q R (F (F Na Ba He T T Dj Ba) D D D Ve O J) E E E) Ga Da (F Q (F Ue D D (F He T T Hl Ba Na Ba) J O J) E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L Db (F (F J (F Od T T Ql Ba Na Ba) D D D If O) E E E (F D D (F Hl Ba Na Ba Od T T) J O (F Na Ba Hl T T T Mg) Dd) Q R) Ga Da (F E Dg Je R Q (F Dd D D (F T Oj Ba Na Ba Od T) J O J) E) L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja (F (F E E E (F (F T Dj Ba Na Ba Vd T) J O (F Ge Na Ba Dj T T T) Ud D D) Q R (F D (F T T T Ge Na Ba Tk) Gd O J (F Vd T T Tk Ba Na Ba) D)) Ga Da (F Ur Ai R Q (F D (F T T Ql Ba Na Ba Vd) J O (F T Ge Na Ba Ql T T) Ud D) E E) L L Db) Ea Ib) I Jc) A (F M I (F Ja U U Ja (F Db (F (F (F Na Ba Ej T T T Ge) D D D (F Ba Na Ba Vd T T Dj) J O) Q R (F O J (F T T Hl Ba Na Ba Vd) D D (F T Ge Na Ba Hl T T) Gd) E E Hi) Ga Da (F Q (F O (F Ge Na Ba Tk T T T) Ud D D (F Tk Ba Na Ba Vd T T) J) E E (F Gd O J (F Vd T T Oj Ba Na Ba) D D D) Q R) L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db (F E E (F O (F T Mg Na Ba Dj T T) Dd D D (F T Dj Ba Na Ba Od T) J) Q R (F If O J (F Ba Od T T Tk Ba Na) D D D) Bo) Ga Da Wr L) Ea Ib Ja)) N (F I M M I (F U U Ja (F L L Db (F Q R (F (F Od T T Hl Ba Na Ba) D D (F T T Mg Na Ba Hl T) If O J) E E E (F D (F Ej Ba Na Ba Od T T) J O (F Na Ba Ej T T T Mg) Dd D)) Ga Da (F (F Dd D D (F T Tk Ba Na Ba Od T) J O J) E E Yr Je R Q)) Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db (F E (F D D (F Od T T Ej Ba Na Ba) J O (F T T Mg Na Ba Ej T) Dd) Q R (F (F Ba Na Ba Od T T Hl) D D D If O J) E E) Ga Da (F R Q (F Dd D D (F Ba Od T T Tk Ba Na) J O J) E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja (F L L Db (F E E E (F D (F Od T T Oj Ba Na Ba) J O (F T T Mg Na Ba Oj T) Dd D) Q R (F D D D If O J (F Na Ba Od T T Ej Ba))) Ga Da (F Dg Je R Q (F D D (F Ba Od T T Dj Ba Na) J O J Dd) E E)) Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja (F Db (F (F O J (F Na Ba Vd T T Ej Ba) D D (F Gk T T T Ge Na Ba) Gd) E E E (F D D D (F T T Oj Ba Na Ba Vd) J O (F T Ge Na Ba Oj T T)) Q R) Ga Da (F E (F Gd O J (F Ba Na Ba Vd T T Tk) D D D) Q R Q (F (F T T T Ge Na Ba Dj) Ud D D (F Vd T T Dj Ba Na Ba) J O) E) L L)) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja (F (F (F (F Ba Vd T T Gk Ba Na) J O LO Ud D D) Q R (F D (F Na Ba Ej T T T Ge) Gd O J (F Ba Na Ba Vd T T Dj) D) E E E) Ga Da (F Q (F D (F Na Ba Vd T T Hl Ba) J O J Ud D) E E Zr Ai R) L L Db)) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db (F (F (F T Mg Na Ba Ql T T) Dd D D (F T Ql Ba Na Ba Od T) J O) Q R (F O J (F Ba Od T T Gk Ba Na) D D D If) E E E) Ga Da (F Q (F O J Dd D D (F T T Ej Ba Na Ba Od) J) E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da (F R Q (F (F T T Ej Ba Na Ba Vd) J O (F T Ge Na Ba Ej T T) Ud D D) E E (F D D Gd O J (F Ba Vd T T Hl Ba Na) D) Q) L L Db (F (F J O (F Ge Na Ba Ql T T T) D D D (F Ql Ba Na Ba Vd T T)) Q R (F LO Gd O J (F Vd T T Gk Ba Na Ba) D D) E E E)) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da (F E As Ai R Q (F Ud D D (F Vd T T Dj Ba Na Ba) J O J) E) L L Db (F E E E (F D D (F T T Oj Ba Na Ba Vd) J O (F T Ge Na Ba Oj T T) Ud) Q R (F (F Na Ba Vd T T Ej Ba) D D D Gd O J)) Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja (F (F R (F If O J (F Ba Od T T Dj Ba Na) D D D) E E E (F (F T Mg Na Ba Gk T T) Dd D D (F T Gk Ba Na Ba Od T) J O) Q) Ga Da (F E E Dg Je R Q (F O J Dd D D (F T T Hl Ba Na Ba Od) J)) L L Db) Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem b41_36_0 : batch 2199023255552 9895604649984 10170482556928 cert41_36 0 81 := by decide +kernel
private theorem b41_36_81 : batch 2199023255552 9895604649984 10170482556928 cert41_36 81 81 := by decide +kernel
private theorem b41_36_162 : batch 2199023255552 9895604649984 10170482556928 cert41_36 162 81 := by decide +kernel
private theorem b41_36_243 : batch 2199023255552 9895604649984 10170482556928 cert41_36 243 81 := by decide +kernel
private theorem b41_36_324 : batch 2199023255552 9895604649984 10170482556928 cert41_36 324 81 := by decide +kernel
private theorem ok41_36 : checks 2199023255552 9895604649984 10170482556928 cert41_36 := finishBatch (joinBatch (joinBatch (joinBatch (joinBatch b41_36_0 b41_36_81) b41_36_162) b41_36_243) b41_36_324) (by decide +kernel) (by decide +kernel)
private def Dv := C [(40,15,0,0),(26,10,0,1)]
private def Qb := C [(40,15,0,0)]
private def QV := F B Vb Be Vb Dv Qb Qb
private def T61 := F QV Ba Na Ba T T T
private def U61 := F Na Ba QV T T T Bj
private def S61 := F T61 J O U61 D D D
private def RV := F Be Vb Dv Qb Qb B Vb
private def W61 := F T T Bj Na Ba RV T
private def X61 := F T T RV Ba Na Ba Dl
private def V61 := F D W61 J O J X61 D
private def MO := F S61 Q R V61 E E Hi
private def SV := F Vb Dv Qb Qb B Vb Be
private def Y61 := F T SV Ba Na Ba Dl T
private def Z61 := F Bj Na Ba SV T T T
private def NO := F D Y61 J O Z61 D D
private def OO := F Qb Qb B Vb Be Vb Dv
private def PO := F Dl T T OO Ba Na Ba
private def Xj := C [(40,15,0,0),(26,10,0,0)]
private def Rs := F Qb B Vb Be Vb Xj Qb
private def HE := F Na Ba Vd T T Rs Ba
private def Vp := F Xj Qb Qb B Vb Be Vb
private def Ss := F T T Vp Ba Na Ba Vd
private def Wp := F Vb Be Vb Xj Qb Qb B
private def A62 := F T Wp Ba Na Ba Vd T
private def TV := F Ge Na Ba Wp T T T
private def QO := F D D D A62 J O TV
private def Ev := F Vb Xj Qb Qb B Vb Be
private def Ts := F Ba Vd T T Ev Ba Na
private def Us := F T T T Ge Na Ba Ev
private def Hk := C [(40,15,0,0),(12,5,0,1)]
private def SO := F Vb Be Vb Hk Qb Qb B
private def RO := F T T SO Ba Na Ba He
private def Xo := F Be Vb Hk Qb Qb B Vb
private def Gv := F Vb Hk Qb Qb B Vb Be
private def Iv := F Hk Qb Qb B Vb Be Vb
private def Hv := F He T T Iv Ba Na Ba
private def TO := F He T T Xo Ba Na Ba
private def IE := F B Vb Be Vb Hk Qb Qb
private def B62 := F Yf Na Ba IE T T T
private def D62 := F IE Ba Na Ba He T T
private def UO := F B62 D D D D62 J O
private def JE := F T Yf Na Ba Gv T T
private def VO := F T Gv Ba Na Ba He T
private def Mm := F Qb Qb B Vb Be Vb Hk
private def WO := F T Xo Ba Na Ba He T
private def XO := F Yf Na Ba Xo T T T
private def E62 := F Xo Ba Na Ba He T T
private def YO := F O XO D D D E62 J
private def ZO := F T T Gv Ba Na Ba He
private def Pj := C [(40,15,0,0),(12,5,0,0)]
private def Jv := F Vb Be Vb Pj Qb Qb B
private def Rl := F Qb B Vb Be Vb Pj Qb
private def AP := F Rl Ba Na Ba Od T T
private def Lv := F Be Vb Pj Qb Qb B Vb
private def Xp := F Qb Qb B Vb Be Vb Xj
private def BP := F T Xp Ba Na Ba Vd T
private def Gn := F B Vb Be Vb Xj Qb Qb
private def EP := F Na Ba Vp T T T Ge
private def GP := F Ba Na Ba Vd T T Xp
private def DP := F EP D D D GP J O
private def HP := F T T Rs Ba Na Ba Vd
private def IP := F Gn Ba Na Ba Vd T T
private def ME := F Be Vb Xj Qb Qb B Vb
private def Mv := F Qb Qb B Vb Be Vb Pj
private def JP := F B Vb Be Vb Pj Qb Qb
private def NE := F Ba Od T T JP Ba Na
private def Nm := F Pj Qb Qb B Vb Be Vb
private def LP := F Nm Ba Na Ba Od T T
private def MP := F Od T T Nm Ba Na Ba
private def NP := F Od T T Lv Ba Na Ba
private def OE := F Ba Od T T Mv Ba Na
private def Nv := F Na Ba Vd T T Vp Ba
private def PE := F T T ME Ba Na Ba Vd
private def PP := F T Ge Na Ba ME T T
private def OP := F D D D PE J O PP
private def Ov := F Vd T T Xp Ba Na Ba
private def QP := F T Jv Ba Na Ba Od T
private def Pv := F Vb Pj Qb Qb B Vb Be
private def G62 := F Wp Ba Na Ba Vd T T
private def RP := F J O TV D D D G62
private def SP := F Vd T T Ev Ba Na Ba
private def TP := F T Pv Ba Na Ba Od T
private def cert42_36 : Cert := ⟨14,1186890377486,(F (F (F (F (F (F (F (F (F (F MO Ga Da (F Q NO E E (F D D (F T T T Bj Na Ba OO) Pp O J PO) Q R) L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da (F (F Gd O J HE D D D) Q R Q (F (F T T Ge Na Ba Vp T) Ud D D Ss J O) E E) L L Db (F E Hi QO Q R (F J Ts D D Us Gd O) E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja (F (F E E (F D RO J O (F T Yf Na Ba SO T T) Ue D) Q R (F D D (F Xo T T T Yf Na Ba) Ve O J (F Ba He T T Gv Ba Na)) E) Ga Da (F Th R Q (F D D Hv J O J Ue) E E Sr) L L Db)) I Se M) N (F I (F Ea Lc Ja U U Ja (F Db (F Q R (F Ve O J TO D D (F T T Yf Na Ba Xo T)) E E E UO) Ga Da (F (F J O JE Ue D D VO) E E (F D Ve O J (F Ba He T T Mm Ba Na) D D) Q R Q) L L)) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db (F E E E (F Ue D D WO J O XO) Q R (F J (F Ba He T T Iv Ba Na) D D D Ve O)) Ga Da (F Ek Th R Q (F J Ue D D (F T T Mm Ba Na Ba He) J O) E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja (F Db (F (F (F T T T Yf Na Ba Iv) Ve O J Hv D D) E E E YO Q R) Ga Da (F E (F D D Ve O J (F Ba He T T IE Ba Na) D) Q R Q (F J O (F T Yf Na Ba Mm T T) Ue D D (F T Mm Ba Na Ba He T)) E) L L) Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja (F (F (F D D ZO J O JE Ue) Q R (F (F Na Ba He T T Mm Ba) D D D Ve O J) E E E) Ga Da (F Q (F Ue D D (F He T T (F Qb B Vb Be Vb Hk Qb) Ba Na Ba) J O J) E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L Db (F (F J (F Od T T Jv Ba Na Ba) D D D If O) E E E (F D D AP J O (F Na Ba Rl T T T Mg) Dd) Q R) Ga Da (F E Dg Je R Q (F Dd D D (F T Lv Ba Na Ba Od T) J O J) E) L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja (F (F E E E (F BP J O (F Ge Na Ba Xp T T T) Ud D D) Q R (F D (F T T T Ge Na Ba Gn) Gd O J (F Vd T T Gn Ba Na Ba) D)) Ga Da (F Ur Ai R Q (F D (F T T Wp Ba Na Ba Vd) J O (F T Ge Na Ba Wp T T) Ud D) E E) L L Db) Ea Ib) I Jc) A (F M I (F Ja U U Ja (F Db (F DP Q R (F O J HP D D (F T Ge Na Ba Rs T T) Gd) E E Hi) Ga Da (F Q (F O (F Ge Na Ba Gn T T T) Ud D D IP J) E E (F Gd O J (F Vd T T ME Ba Na Ba) D D D) Q R) L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db (F E E (F O (F T Mg Na Ba Mv T T) Dd D D (F T Mv Ba Na Ba Od T) J) Q R (F If O J NE D D D) Bo) Ga Da Wr L) Ea Ib Ja)) N (F I M M I (F U U Ja (F L L Db (F Q R (F (F Od T T Rl Ba Na Ba) D D (F T T Mg Na Ba Rl T) If O J) E E E (F D LP J O (F Na Ba Nm T T T Mg) Dd D)) Ga Da (F (F Dd D D (F T JP Ba Na Ba Od T) J O J) E E Yr Je R Q)) Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db (F E (F D D MP J O (F T T Mg Na Ba Nm T) Dd) Q R (F (F Ba Na Ba Od T T Rl) D D D If O J) E E) Ga Da (F R Q (F Dd D D NE J O J) E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja (F L L Db (F E E E (F D NP J O (F T T Mg Na Ba Lv T) Dd D) Q R (F D D D If O J (F Na Ba Od T T Nm Ba))) Ga Da (F Dg Je R Q (F D D OE J O J Dd) E E)) Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja (F Db (F (F O J Nv D D (F Ev T T T Ge Na Ba) Gd) E E E OP Q R) Ga Da (F E (F Gd O J (F Ba Na Ba Vd T T Gn) D D D) Q R Q (F (F T T T Ge Na Ba Xp) Ud D D Ov J O) E) L L)) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja (F (F (F Ts J O Us Ud D D) Q R (F D EP Gd O J GP D) E E E) Ga Da (F Q (F D HE J O J Ud D) E E Zr Ai R) L L Db)) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db (F (F (F T Mg Na Ba Jv T T) Dd D D QP J O) Q R (F O J (F Ba Od T T Pv Ba Na) D D D If) E E E) Ga Da (F Q (F O J Dd D D (F T T Nm Ba Na Ba Od) J) E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da (F R Q (F Ss J O (F T Ge Na Ba Vp T T) Ud D D) E E (F D D Gd O J (F Ba Vd T T Rs Ba Na) D) Q) L L Db (F RP Q R (F Us Gd O J SP D D) E E E)) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da (F E As Ai R Q (F Ud D D Ov J O J) E) L L Db (F E E E (F D D PE J O PP Ud) Q R (F Nv D D D Gd O J)) Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja (F (F R (F If O J OE D D D) E E E (F (F T Mg Na Ba Pv T T) Dd D D TP J O) Q) Ga Da (F E E Dg Je R Q (F O J Dd D D (F T T Rl Ba Na Ba Od) J)) L L Db) Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok42_36 : checks 4398046511104 19791209299968 20340965113856 cert42_36 := by decide +kernel
private def cert43_36 : Cert := ⟨14,1186890377486,(F (F (F (F (F (F (F (F (F (F MO Ga Da (F Q NO E E (F D D (F T T T Bj Na Ba OO) Pp O J PO) Q R) L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da (F (F Gd O J HE D D D) Q R Q (F (F T T Ge Na Ba Vp T) Ud D D Ss J O) E E) L L Db (F E Hi QO Q R (F J Ts D D Us Gd O) E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja (F (F E E (F D RO J O (F T Yf Na Ba SO T T) Ue D) Q R (F D D (F Xo T T T Yf Na Ba) Ve O J (F Ba He T T Gv Ba Na)) E) Ga Da (F Th R Q (F D D Hv J O J Ue) E E Sr) L L Db)) I Se M) N (F I (F Ea Lc Ja U U Ja (F Db (F Q R (F Ve O J TO D D (F T T Yf Na Ba Xo T)) E E E UO) Ga Da (F (F J O JE Ue D D VO) E E (F D Ve O J (F Ba He T T Mm Ba Na) D D) Q R Q) L L)) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db (F E E E (F Ue D D WO J O XO) Q R (F J (F Ba He T T Iv Ba Na) D D D Ve O)) Ga Da (F Ek Th R Q (F J Ue D D (F T T Mm Ba Na Ba He) J O) E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja (F Db (F (F (F T T T Yf Na Ba Iv) Ve O J Hv D D) E E E YO Q R) Ga Da (F E (F D D Ve O J (F Ba He T T IE Ba Na) D) Q R Q (F J O (F T Yf Na Ba Mm T T) Ue D D (F T Mm Ba Na Ba He T)) E) L L) Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja (F (F (F D D ZO J O JE Ue) Q R (F (F Na Ba He T T Mm Ba) D D D Ve O J) E E E) Ga Da (F Q (F Ue D D (F He T T (F Qb B Vb Be Vb Hk Qb) Ba Na Ba) J O J) E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L Db (F (F J (F Od T T Jv Ba Na Ba) D D D If O) E E E (F D D AP J O (F Na Ba Rl T T T Mg) Dd) Q R) Ga Da (F E Dg Je R Q (F Dd D D (F T Lv Ba Na Ba Od T) J O J) E) L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja (F (F E E E (F BP J O (F Ge Na Ba Xp T T T) Ud D D) Q R (F D (F T T T Ge Na Ba Gn) Gd O J (F Vd T T Gn Ba Na Ba) D)) Ga Da (F Ur Ai R Q (F D (F T T Wp Ba Na Ba Vd) J O (F T Ge Na Ba Wp T T) Ud D) E E) L L Db) Ea Ib) I Jc) A (F M I (F Ja U U Ja (F Db (F DP Q R (F O J HP D D (F T Ge Na Ba Rs T T) Gd) E E Hi) Ga Da (F Q (F O (F Ge Na Ba Gn T T T) Ud D D IP J) E E (F Gd O J (F Vd T T ME Ba Na Ba) D D D) Q R) L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db (F E E (F O (F T Mg Na Ba Mv T T) Dd D D (F T Mv Ba Na Ba Od T) J) Q R (F If O J NE D D D) Bo) Ga Da Wr L) Ea Ib Ja)) N (F I M M I (F U U Ja (F L L Db (F Q R (F (F Od T T Rl Ba Na Ba) D D (F T T Mg Na Ba Rl T) If O J) E E E (F D LP J O (F Na Ba Nm T T T Mg) Dd D)) Ga Da (F (F Dd D D (F T JP Ba Na Ba Od T) J O J) E E Yr Je R Q)) Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db (F E (F D D MP J O (F T T Mg Na Ba Nm T) Dd) Q R (F (F Ba Na Ba Od T T Rl) D D D If O J) E E) Ga Da (F R Q (F Dd D D NE J O J) E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja (F L L Db (F E E E (F D NP J O (F T T Mg Na Ba Lv T) Dd D) Q R (F D D D If O J (F Na Ba Od T T Nm Ba))) Ga Da (F Dg Je R Q (F D D OE J O J Dd) E E)) Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja (F Db (F (F O J Nv D D (F Ev T T T Ge Na Ba) Gd) E E E OP Q R) Ga Da (F E (F Gd O J (F Ba Na Ba Vd T T Gn) D D D) Q R Q (F (F T T T Ge Na Ba Xp) Ud D D Ov J O) E) L L)) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja (F (F (F Ts J O Us Ud D D) Q R (F D EP Gd O J GP D) E E E) Ga Da (F Q (F D HE J O J Ud D) E E Zr Ai R) L L Db)) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db (F (F (F T Mg Na Ba Jv T T) Dd D D QP J O) Q R (F O J (F Ba Od T T Pv Ba Na) D D D If) E E E) Ga Da (F Q (F O J Dd D D (F T T Nm Ba Na Ba Od) J) E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da (F R Q (F Ss J O (F T Ge Na Ba Vp T T) Ud D D) E E (F D D Gd O J (F Ba Vd T T Rs Ba Na) D) Q) L L Db (F RP Q R (F Us Gd O J SP D D) E E E)) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da (F E As Ai R Q (F Ud D D Ov J O J) E) L L Db (F E E E (F D D PE J O PP Ud) Q R (F Nv D D D Gd O J)) Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja (F (F R (F If O J OE D D D) E E E (F (F T Mg Na Ba Pv T T) Dd D D TP J O) Q) Ga Da (F E E Dg Je R Q (F O J Dd D D (F T T Rl Ba Na Ba Od) J)) L L Db) Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok43_36 : checks 8796093022208 39582418599936 40681930227712 cert43_36 := by decide +kernel
private def QE := F Qb Qb Vb Be Vb Xj Qb
private def RE := F Xj Qb Qb Qb Vb Be Vb
private def UV := F Vb Xj Qb Qb Qb Vb Be
private def UP := F T T T Ge Na Ba UV
private def VP := F Be Vb Hk Qb Qb Qb Vb
private def WP := F Vb Hk Qb Qb Qb Vb Be
private def XP := F Hk Qb Qb Qb Vb Be Vb
private def Qv := F Qb Qb Qb Vb Be Vb Hk
private def Rv := F Qb Qb Vb Be Vb Pj Qb
private def SE := F Qb Qb Qb Vb Be Vb Xj
private def TE := F Qb Vb Be Vb Xj Qb Qb
private def UE := F Qb Qb Qb Vb Be Vb Pj
private def YP := F Qb Vb Be Vb Pj Qb Qb
private def VE := F Pj Qb Qb Qb Vb Be Vb
private def cert44_36 : Cert := ⟨14,1186890377486,(F (F (F (F (F (F (F (F (F (F MO Ga Da (F Q NO E E (F D D (F T T T Bj Na Ba (F Qb Qb Qb Vb Be Vb Dv)) Pp O J PO) Q R) L L Db) Ea Lc Ja U U Ja) V I I M M I) N A A H (F V (F (F Ga Da (F (F Gd O J (F Na Ba Vd T T QE Ba) D D D) Q R Q (F (F T T Ge Na Ba RE T) Ud D D Ss J O) E E) L L Db (F E Hi QO Q R (F J Ts D D UP Gd O) E)) Ea Lc Ja U U Ja) I Se M I I) A) W G G S (F A H H A (F I I V (F Ea Lc Ja U U Ja (F (F E E (F D RO J O (F T Yf Na Ba (F Vb Be Vb Hk Qb Qb Qb) T T) Ue D) Q R (F D D (F VP T T T Yf Na Ba) Ve O J (F Ba He T T WP Ba Na)) E) Ga Da (F Th R Q (F D D (F He T T XP Ba Na Ba) J O J Ue) E E Sr) L L Db)) I Se M) N (F I (F Ea Lc Ja U U Ja (F Db (F Q R (F Ve O J TO D D (F T T Yf Na Ba VP T)) E E E UO) Ga Da (F (F J O (F T Yf Na Ba WP T T) Ue D D VO) E E (F D Ve O J (F Ba He T T Qv Ba Na) D D) Q R Q) L L)) V Lf I M M)) G) Ha P Hb Ia (F S G (F N (F M M I (F (F L L Db (F E E E (F Ue D D WO J O (F Yf Na Ba VP T T T)) Q R (F J (F Ba He T T XP Ba Na) D D D Ve O)) Ga Da (F Ek Th R Q (F J Ue D D (F T T Qv Ba Na Ba He) J O) E E)) Ea Lc Ja U U Ja) V Lf I) A Ti H A A) W (F A (F I (F Ja (F Db (F (F (F T T T Yf Na Ba XP) Ve O J Hv D D) E E E YO Q R) Ga Da (F E (F D D Ve O J (F Ba He T T (F Qb Vb Be Vb Hk Qb Qb) Ba Na) D) Q R Q (F J O (F T Yf Na Ba Qv T T) Ue D D (F T Qv Ba Na Ba He T)) E) L L) Ea Lc Ja U U) V Lf I M M) N A A H (F I V (F Ja (F (F (F D D ZO J O (F T Yf Na Ba WP T T) Ue) Q R (F (F Na Ba He T T Qv Ba) D D D Ve O J) E E E) Ga Da (F Q (F Ue D D (F He T T (F Qb Qb Vb Be Vb Hk Qb) Ba Na Ba) J O J) E E Ek Th R) L L Db) Ea Lc Ja U U) I Se M I)) G S) P) Bc Y Qa Ma Qa Y) X Aa X Oa X Aa) Z La Z Ta Z (F Aa X (F Y (F (F S S G Jk W (F N Xd A H H A (F M M I (F Ib Ja U U Ja (F L Db (F (F J (F Od T T (F Vb Be Vb Pj Qb Qb Qb) Ba Na Ba) D D D If O) E E E (F D D AP J O (F Na Ba Rv T T T Mg) Dd) Q R) Ga Da (F E Dg Je R Q (F Dd D D (F T (F Be Vb Pj Qb Qb Qb Vb) Ba Na Ba Od T) J O J) E) L) Ea) V Lb I)) G) P (F (F A A H (F M I I V (F Ja U U Ja (F (F E E E (F BP J O (F Ge Na Ba SE T T T) Ud D D) Q R (F D (F T T T Ge Na Ba TE) Gd O J (F Vd T T TE Ba Na Ba) D)) Ga Da (F Ur Ai R Q (F D (F T T (F Vb Be Vb Xj Qb Qb Qb) Ba Na Ba Vd) J O (F T Ge Na Ba (F Vb Be Vb Xj Qb Qb Qb) T T) Ud D) E E) L L Db) Ea Ib) I Jc) A (F M I (F Ja U U Ja (F Db (F DP Q R (F O J HP D D (F T Ge Na Ba QE T T) Gd) E E Hi) Ga Da (F Q (F O (F Ge Na Ba TE T T T) Ud D D IP J) E E (F Gd O J (F Vd T T (F Be Vb Xj Qb Qb Qb Vb) Ba Na Ba) D D D) Q R) L L) Ea Ib) V Lb I M) N) W G G S (F H A (F I Jc M I I V (F U U Ja (F L Db (F E E (F O (F T Mg Na Ba UE T T) Dd D D (F T UE Ba Na Ba Od T) J) Q R (F If O J (F Ba Od T T YP Ba Na) D D D) Bo) Ga Da Wr L) Ea Ib Ja)) N (F I M M I (F U U Ja (F L L Db (F Q R (F (F Od T T Rv Ba Na Ba) D D (F T T Mg Na Ba Rv T) If O J) E E E (F D LP J O (F Na Ba VE T T T Mg) Dd D)) Ga Da (F (F Dd D D (F T YP Ba Na Ba Od T) J O J) E E Yr Je R Q)) Ea Ib Ja) V Lb) A Tc) G) Ha P Hb Ia) Bc Y Qa Ma Qa) Eg X Oa X)) Pa Xa Pa Bb Pa (F Z (F X Oa X Aa (F Ma Qa Y (F (F G Vj W (F H A (F I (F (F L L Db (F E (F D D MP J O (F T T Mg Na Ba VE T) Dd) Q R (F (F Ba Na Ba Od T T Rv) D D D If O J) E E) Ga Da (F R Q (F Dd D D (F Ba Od T T YP Ba Na) J O J) E E Dg Je)) Ea Ib Ja U U Ja) V Lb I M M) N Xd A H) G S S) P (F G G S (F (F M I (F Ib Ja U U Ja (F L L Db (F E E E (F D NP J O (F T T Mg Na Ba (F Be Vb Pj Qb Qb Qb Vb) T) Dd D) Q R (F D D D If O J (F Na Ba Od T T VE Ba))) Ga Da (F Dg Je R Q (F D D (F Ba Od T T UE Ba Na) J O J Dd) E E)) Ea) V Lb I M) A Tc H A A N) G (F (F (F Ea Ib Ja U U Ja (F Db (F (F O J Nv D D (F UV T T T Ge Na Ba) Gd) E E E OP Q R) Ga Da (F E (F Gd O J (F Ba Na Ba Vd T T TE) D D D) Q R Q (F (F T T T Ge Na Ba SE) Ud D D Ov J O) E) L L)) V Lb I M M I) N A A H (F V (F Ea Ib Ja U U Ja (F (F (F Ts J O UP Ud D D) Q R (F D (F Na Ba RE T T T Ge) Gd O J (F Ba Na Ba Vd T T SE) D) E E E) Ga Da (F Q (F D (F Na Ba Vd T T QE Ba) J O J Ud D) E E Zr Ai R) L L Db)) I Jc M I I) A) W) Ha P Hb Ia) Bc Y Qa) Dc Aa) La Z Ta Z La)),(F (F Z La Z Ta Z La (F (F Ee Y Qa Ma Qa Y (F (F W G G S (F (F I (F (F Db (F (F (F T Mg Na Ba (F Vb Be Vb Pj Qb Qb Qb) T T) Dd D D QP J O) Q R (F O J (F Ba Od T T (F Vb Pj Qb Qb Qb Vb Be) Ba Na) D D D If) E E E) Ga Da (F Q (F O J Dd D D (F T T VE Ba Na Ba Od) J) E E Dg Je R) L L) Ea Ib Ja U U Ja) V Lb I M M) A Tc H A A N) G (F (F V Lb I M M I (F (F Ga Da (F R Q (F Ss J O (F T Ge Na Ba RE T T) Ud D D) E E (F D D Gd O J (F Ba Vd T T QE Ba Na) D) Q) L L Db (F RP Q R (F UP Gd O J SP D D) E E E)) Ea Ib Ja U U Ja)) N A A H (F (F Ja (F Da (F E As Ai R Q (F Ud D D (F Vd T T SE Ba Na Ba) J O J) E) L L Db (F E E E (F D D PE J O (F T Ge Na Ba (F Be Vb Xj Qb Qb Qb Vb) T T) Ud) Q R (F (F Na Ba Vd T T RE Ba) D D D Gd O J)) Ga) Ea Ib Ja U U) I Jc M I I V) A)) Ha P Hb Ia (F G Lk W (F H A (F (F U Ja (F (F R (F If O J (F Ba Od T T UE Ba Na) D D D) E E E (F (F T Mg Na Ba (F Vb Pj Qb Qb Qb Vb Be) T T) Dd D D TP J O) Q) Ga Da (F E E Dg Je R Q (F O J Dd D D (F T T Rv Ba Na Ba Od) J)) L L Db) Ea Ib Ja U) V Lb I M M I) N Xd A H) G S S) P)) Wb Aa X Oa X Aa)) Xa Pa Bb Pa Xa Yh)⟩
private theorem ok44_36 : checks 17592186044416 79164837199872 81363860455424 cert44_36 := by decide +kernel
end SevenCodes

private theorem bounds (a i : ℕ) (ha : 13 ≤ a) (hb : a < 44) (hi : 32 ≤ i) (hj : i < 48)
    (cut : a+1 < [14,15,16,31,45,12,12,13,27,41,8,9,10,13,27,41].getD (i-32) 0) :
    ∃ L U c, 4*L = i*2^a ∧ 4*U = (i+1)*2^a ∧ checks (2*2^a) L U c := by
  interval_cases i
  · change a+1 < 14 at cut
    omega
  · change a+1 < 15 at cut
    have h : a < 14 := by omega
    interval_cases a
    · exact ⟨67584,69632,_,rfl,rfl,SevenCodes.ok14_33⟩
  · change a+1 < 16 at cut
    have h : a < 15 := by omega
    interval_cases a
    · exact ⟨69632,71680,_,rfl,rfl,SevenCodes.ok14_34⟩
    · exact ⟨139264,143360,_,rfl,rfl,SevenCodes.ok15_34⟩
  · change a+1 < 31 at cut
    have h : a < 30 := by omega
    interval_cases a
    · exact ⟨71680,73728,_,rfl,rfl,SevenCodes.ok14_35⟩
    · exact ⟨143360,147456,_,rfl,rfl,SevenCodes.ok15_35⟩
    · exact ⟨286720,294912,_,rfl,rfl,SevenCodes.ok16_35⟩
    · exact ⟨573440,589824,_,rfl,rfl,SevenCodes.ok17_35⟩
    · exact ⟨1146880,1179648,_,rfl,rfl,SevenCodes.ok18_35⟩
    · exact ⟨2293760,2359296,_,rfl,rfl,SevenCodes.ok19_35⟩
    · exact ⟨4587520,4718592,_,rfl,rfl,SevenCodes.ok20_35⟩
    · exact ⟨9175040,9437184,_,rfl,rfl,SevenCodes.ok21_35⟩
    · exact ⟨18350080,18874368,_,rfl,rfl,SevenCodes.ok22_35⟩
    · exact ⟨36700160,37748736,_,rfl,rfl,SevenCodes.ok23_35⟩
    · exact ⟨73400320,75497472,_,rfl,rfl,SevenCodes.ok24_35⟩
    · exact ⟨146800640,150994944,_,rfl,rfl,SevenCodes.ok25_35⟩
    · exact ⟨293601280,301989888,_,rfl,rfl,SevenCodes.ok26_35⟩
    · exact ⟨587202560,603979776,_,rfl,rfl,SevenCodes.ok27_35⟩
    · exact ⟨1174405120,1207959552,_,rfl,rfl,SevenCodes.ok28_35⟩
    · exact ⟨2348810240,2415919104,_,rfl,rfl,SevenCodes.ok29_35⟩
    · exact ⟨4697620480,4831838208,_,rfl,rfl,SevenCodes.ok30_35⟩
  · change a+1 < 45 at cut
    have h : a < 44 := by omega
    interval_cases a
    · exact ⟨73728,75776,_,rfl,rfl,SevenCodes.ok14_36⟩
    · exact ⟨147456,151552,_,rfl,rfl,SevenCodes.ok15_36⟩
    · exact ⟨294912,303104,_,rfl,rfl,SevenCodes.ok16_36⟩
    · exact ⟨589824,606208,_,rfl,rfl,SevenCodes.ok17_36⟩
    · exact ⟨1179648,1212416,_,rfl,rfl,SevenCodes.ok18_36⟩
    · exact ⟨2359296,2424832,_,rfl,rfl,SevenCodes.ok19_36⟩
    · exact ⟨4718592,4849664,_,rfl,rfl,SevenCodes.ok20_36⟩
    · exact ⟨9437184,9699328,_,rfl,rfl,SevenCodes.ok21_36⟩
    · exact ⟨18874368,19398656,_,rfl,rfl,SevenCodes.ok22_36⟩
    · exact ⟨37748736,38797312,_,rfl,rfl,SevenCodes.ok23_36⟩
    · exact ⟨75497472,77594624,_,rfl,rfl,SevenCodes.ok24_36⟩
    · exact ⟨150994944,155189248,_,rfl,rfl,SevenCodes.ok25_36⟩
    · exact ⟨301989888,310378496,_,rfl,rfl,SevenCodes.ok26_36⟩
    · exact ⟨603979776,620756992,_,rfl,rfl,SevenCodes.ok27_36⟩
    · exact ⟨1207959552,1241513984,_,rfl,rfl,SevenCodes.ok28_36⟩
    · exact ⟨2415919104,2483027968,_,rfl,rfl,SevenCodes.ok29_36⟩
    · exact ⟨4831838208,4966055936,_,rfl,rfl,SevenCodes.ok30_36⟩
    · exact ⟨9663676416,9932111872,_,rfl,rfl,SevenCodes.ok31_36⟩
    · exact ⟨19327352832,19864223744,_,rfl,rfl,SevenCodes.ok32_36⟩
    · exact ⟨38654705664,39728447488,_,rfl,rfl,SevenCodes.ok33_36⟩
    · exact ⟨77309411328,79456894976,_,rfl,rfl,SevenCodes.ok34_36⟩
    · exact ⟨154618822656,158913789952,_,rfl,rfl,SevenCodes.ok35_36⟩
    · exact ⟨309237645312,317827579904,_,rfl,rfl,SevenCodes.ok36_36⟩
    · exact ⟨618475290624,635655159808,_,rfl,rfl,SevenCodes.ok37_36⟩
    · exact ⟨1236950581248,1271310319616,_,rfl,rfl,SevenCodes.ok38_36⟩
    · exact ⟨2473901162496,2542620639232,_,rfl,rfl,SevenCodes.ok39_36⟩
    · exact ⟨4947802324992,5085241278464,_,rfl,rfl,SevenCodes.ok40_36⟩
    · exact ⟨9895604649984,10170482556928,_,rfl,rfl,SevenCodes.ok41_36⟩
    · exact ⟨19791209299968,20340965113856,_,rfl,rfl,SevenCodes.ok42_36⟩
    · exact ⟨39582418599936,40681930227712,_,rfl,rfl,SevenCodes.ok43_36⟩
    · exact ⟨79164837199872,81363860455424,_,rfl,rfl,SevenCodes.ok44_36⟩
  · change a+1 < 12 at cut
    omega
  · change a+1 < 12 at cut
    omega
  · change a+1 < 13 at cut
    omega
  · change a+1 < 27 at cut
    have h : a < 26 := by omega
    interval_cases a
    · exact ⟨81920,83968,_,rfl,rfl,SevenCodes.ok14_40⟩
    · exact ⟨163840,167936,_,rfl,rfl,SevenCodes.ok15_40⟩
    · exact ⟨327680,335872,_,rfl,rfl,SevenCodes.ok16_40⟩
    · exact ⟨655360,671744,_,rfl,rfl,SevenCodes.ok17_40⟩
    · exact ⟨1310720,1343488,_,rfl,rfl,SevenCodes.ok18_40⟩
    · exact ⟨2621440,2686976,_,rfl,rfl,SevenCodes.ok19_40⟩
    · exact ⟨5242880,5373952,_,rfl,rfl,SevenCodes.ok20_40⟩
    · exact ⟨10485760,10747904,_,rfl,rfl,SevenCodes.ok21_40⟩
    · exact ⟨20971520,21495808,_,rfl,rfl,SevenCodes.ok22_40⟩
    · exact ⟨41943040,42991616,_,rfl,rfl,SevenCodes.ok23_40⟩
    · exact ⟨83886080,85983232,_,rfl,rfl,SevenCodes.ok24_40⟩
    · exact ⟨167772160,171966464,_,rfl,rfl,SevenCodes.ok25_40⟩
    · exact ⟨335544320,343932928,_,rfl,rfl,SevenCodes.ok26_40⟩
  · change a+1 < 41 at cut
    have h : a < 40 := by omega
    interval_cases a
    · exact ⟨83968,86016,_,rfl,rfl,SevenCodes.ok14_41⟩
    · exact ⟨167936,172032,_,rfl,rfl,SevenCodes.ok15_41⟩
    · exact ⟨335872,344064,_,rfl,rfl,SevenCodes.ok16_41⟩
    · exact ⟨671744,688128,_,rfl,rfl,SevenCodes.ok17_41⟩
    · exact ⟨1343488,1376256,_,rfl,rfl,SevenCodes.ok18_41⟩
    · exact ⟨2686976,2752512,_,rfl,rfl,SevenCodes.ok19_41⟩
    · exact ⟨5373952,5505024,_,rfl,rfl,SevenCodes.ok20_41⟩
    · exact ⟨10747904,11010048,_,rfl,rfl,SevenCodes.ok21_41⟩
    · exact ⟨21495808,22020096,_,rfl,rfl,SevenCodes.ok22_41⟩
    · exact ⟨42991616,44040192,_,rfl,rfl,SevenCodes.ok23_41⟩
    · exact ⟨85983232,88080384,_,rfl,rfl,SevenCodes.ok24_41⟩
    · exact ⟨171966464,176160768,_,rfl,rfl,SevenCodes.ok25_41⟩
    · exact ⟨343932928,352321536,_,rfl,rfl,SevenCodes.ok26_41⟩
    · exact ⟨687865856,704643072,_,rfl,rfl,SevenCodes.ok27_41⟩
    · exact ⟨1375731712,1409286144,_,rfl,rfl,SevenCodes.ok28_41⟩
    · exact ⟨2751463424,2818572288,_,rfl,rfl,SevenCodes.ok29_41⟩
    · exact ⟨5502926848,5637144576,_,rfl,rfl,SevenCodes.ok30_41⟩
    · exact ⟨11005853696,11274289152,_,rfl,rfl,SevenCodes.ok31_41⟩
    · exact ⟨22011707392,22548578304,_,rfl,rfl,SevenCodes.ok32_41⟩
    · exact ⟨44023414784,45097156608,_,rfl,rfl,SevenCodes.ok33_41⟩
    · exact ⟨88046829568,90194313216,_,rfl,rfl,SevenCodes.ok34_41⟩
    · exact ⟨176093659136,180388626432,_,rfl,rfl,SevenCodes.ok35_41⟩
    · exact ⟨352187318272,360777252864,_,rfl,rfl,SevenCodes.ok36_41⟩
    · exact ⟨704374636544,721554505728,_,rfl,rfl,SevenCodes.ok37_41⟩
    · exact ⟨1408749273088,1443109011456,_,rfl,rfl,SevenCodes.ok38_41⟩
    · exact ⟨2817498546176,2886218022912,_,rfl,rfl,SevenCodes.ok39_41⟩
    · exact ⟨5634997092352,5772436045824,_,rfl,rfl,SevenCodes.ok40_41⟩
  · change a+1 < 8 at cut
    omega
  · change a+1 < 9 at cut
    omega
  · change a+1 < 10 at cut
    omega
  · change a+1 < 13 at cut
    omega
  · change a+1 < 27 at cut
    have h : a < 26 := by omega
    interval_cases a
    · exact ⟨94208,96256,_,rfl,rfl,SevenCodes.ok14_46⟩
    · exact ⟨188416,192512,_,rfl,rfl,SevenCodes.ok15_46⟩
    · exact ⟨376832,385024,_,rfl,rfl,SevenCodes.ok16_46⟩
    · exact ⟨753664,770048,_,rfl,rfl,SevenCodes.ok17_46⟩
    · exact ⟨1507328,1540096,_,rfl,rfl,SevenCodes.ok18_46⟩
    · exact ⟨3014656,3080192,_,rfl,rfl,SevenCodes.ok19_46⟩
    · exact ⟨6029312,6160384,_,rfl,rfl,SevenCodes.ok20_46⟩
    · exact ⟨12058624,12320768,_,rfl,rfl,SevenCodes.ok21_46⟩
    · exact ⟨24117248,24641536,_,rfl,rfl,SevenCodes.ok22_46⟩
    · exact ⟨48234496,49283072,_,rfl,rfl,SevenCodes.ok23_46⟩
    · exact ⟨96468992,98566144,_,rfl,rfl,SevenCodes.ok24_46⟩
    · exact ⟨192937984,197132288,_,rfl,rfl,SevenCodes.ok25_46⟩
    · exact ⟨385875968,394264576,_,rfl,rfl,SevenCodes.ok26_46⟩
  · change a+1 < 41 at cut
    have h : a < 40 := by omega
    interval_cases a
    · exact ⟨96256,98304,_,rfl,rfl,SevenCodes.ok14_47⟩
    · exact ⟨192512,196608,_,rfl,rfl,SevenCodes.ok15_47⟩
    · exact ⟨385024,393216,_,rfl,rfl,SevenCodes.ok16_47⟩
    · exact ⟨770048,786432,_,rfl,rfl,SevenCodes.ok17_47⟩
    · exact ⟨1540096,1572864,_,rfl,rfl,SevenCodes.ok18_47⟩
    · exact ⟨3080192,3145728,_,rfl,rfl,SevenCodes.ok19_47⟩
    · exact ⟨6160384,6291456,_,rfl,rfl,SevenCodes.ok20_47⟩
    · exact ⟨12320768,12582912,_,rfl,rfl,SevenCodes.ok21_47⟩
    · exact ⟨24641536,25165824,_,rfl,rfl,SevenCodes.ok22_47⟩
    · exact ⟨49283072,50331648,_,rfl,rfl,SevenCodes.ok23_47⟩
    · exact ⟨98566144,100663296,_,rfl,rfl,SevenCodes.ok24_47⟩
    · exact ⟨197132288,201326592,_,rfl,rfl,SevenCodes.ok25_47⟩
    · exact ⟨394264576,402653184,_,rfl,rfl,SevenCodes.ok26_47⟩
    · exact ⟨788529152,805306368,_,rfl,rfl,SevenCodes.ok27_47⟩
    · exact ⟨1577058304,1610612736,_,rfl,rfl,SevenCodes.ok28_47⟩
    · exact ⟨3154116608,3221225472,_,rfl,rfl,SevenCodes.ok29_47⟩
    · exact ⟨6308233216,6442450944,_,rfl,rfl,SevenCodes.ok30_47⟩
    · exact ⟨12616466432,12884901888,_,rfl,rfl,SevenCodes.ok31_47⟩
    · exact ⟨25232932864,25769803776,_,rfl,rfl,SevenCodes.ok32_47⟩
    · exact ⟨50465865728,51539607552,_,rfl,rfl,SevenCodes.ok33_47⟩
    · exact ⟨100931731456,103079215104,_,rfl,rfl,SevenCodes.ok34_47⟩
    · exact ⟨201863462912,206158430208,_,rfl,rfl,SevenCodes.ok35_47⟩
    · exact ⟨403726925824,412316860416,_,rfl,rfl,SevenCodes.ok36_47⟩
    · exact ⟨807453851648,824633720832,_,rfl,rfl,SevenCodes.ok37_47⟩
    · exact ⟨1614907703296,1649267441664,_,rfl,rfl,SevenCodes.ok38_47⟩
    · exact ⟨3229815406592,3298534883328,_,rfl,rfl,SevenCodes.ok39_47⟩
    · exact ⟨6459630813184,6597069766656,_,rfl,rfl,SevenCodes.ok40_47⟩
theorem OMA.solution : OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hn h9 _ h0 h5 a k p q w ha hbnd cut hw hl hu _ hk hk' hb hc hp hq hql hl' _ e ep eq
  by_contra! hlarge
  let i := 4*(k+7*w)/w
  have hw' : 0 < w := by omega
  have hi : 32 ≤ i := (Nat.le_div_iff_mul_le hw').mpr (by omega)
  have hj : i < 48 := (Nat.div_lt_iff_lt_mul hw').mpr (by omega)
  obtain ⟨L,U,c,hL,hU,ok⟩ := bounds a i ha hbnd hi hj cut
  change 4*L = i*w at hL
  change 4*U = (i+1)*w at hU
  have h1 : i*w ≤ 4*(k+7*w) := (Nat.le_div_iff_mul_le hw').mp (le_refl i)
  have h2 : 4*(k+7*w) < (i+1)*w := (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self i)
  exact solve (a := a) hn h9 (by omega) hlarge w rfl hw hl hk (by omega) (by omega)
    hb hc hp hq hql hl' e ep eq c ok
