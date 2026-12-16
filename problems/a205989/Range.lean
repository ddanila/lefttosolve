import LongDivision

/-! Lucas certificates for Wilson's decimal block conjecture. -/
namespace WilsonRange
open OMA.S_oeis_a205989 OMA.R_oeis_a205989_R1

private def power (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, x, e => (power p t (x*x % p) (e/2) * x^(e%2)) % p

private theorem correct (p t x e : ℕ) (h : e < 2^t) :
    power p t x e ≡ x^e [MOD p] := by
  induction t generalizing x e with
  | zero =>
    rw [show e = 0 by simpa using h]
    simp [power, Nat.ModEq]
  | succ t ih =>
    rw [power]
    rw [pow_succ] at h
    apply (Nat.mod_modEq _ _).trans
    have hs : x*x%p ≡ x^2 [MOD p] := by rw [sq]; exact Nat.mod_modEq _ _
    have ht := (ih (x*x%p) (e/2) (by omega)).trans (hs.pow (e/2))
    have hh := ht.mul_right (x^(e%2))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod] at hh
    exact hh

private def verify (n p : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  1 < p ∧ 10^n ≤ p ∧ 2*p ≤ 3*10^n ∧ p-1 < 2^(4*n+2) ∧
  (L.map fun z => z.1^z.2).prod = p-1 ∧
  power p (4*n+2) 10 (p-1) % p = 1 ∧
  L.all (fun z => decide (Nat.Prime z.1) &&
    decide (power p (4*n+2) 10 ((p-1)/z.1) % p ≠ 1)) = true

private instance (n p : ℕ) (L : List (ℕ × ℕ)) : Decidable (verify n p L) := by
  unfold verify
  infer_instance
private theorem factor {q : ℕ} (hq : q.Prime) (l : List ℕ) (h : q ∣ l.prod) :
    ∃ x ∈ l, q ∣ x := by
  induction l with
  | nil => exact False.elim (hq.not_dvd_one h)
  | cons x l ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with d|d
    · exact ⟨x,by simp,d⟩
    obtain ⟨y,hy,hd⟩ := ih d
    exact ⟨y,List.mem_cons_of_mem _ hy,hd⟩


private theorem sound (n p : ℕ) (L : List (ℕ × ℕ)) (h : verify n p L) :
    p ∈ Cands n ∧ 2*p ≤ 3*10^n := by
  obtain ⟨hp,lo,hi,size,eq,one,all⟩ := h
  have test (e : ℕ) (he : e ≤ p-1) :
      (10 : ZMod p)^e = 1 ↔ power p (4*n+2) 10 e % p = 1 := by
    have t := (correct p (4*n+2) 10 e (he.trans_lt size)).symm
    rw [show (10 : ZMod p)^e = ((10^e : ℕ) : ZMod p) by push_cast; rfl,
      show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp, ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq at *
    rw [t, Nat.mod_eq_of_lt hp]
  have h1 := (test _ le_rfl).mpr one
  have hd (q : ℕ) (hq : q.Prime) (d : q ∣ p-1) :
      (10 : ZMod p)^((p-1)/q) ≠ 1 := by
    rw [← eq] at d
    obtain ⟨x,hx,hdiv⟩ := factor hq _ d
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have hc := List.all_eq_true.mp all z hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hqz := (Nat.prime_dvd_prime_iff_eq hq hc.1).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    exact fun hh => hc.2 ((test _ (Nat.div_le_self _ _)).mp hh)
  exact ⟨⟨lucas_primality p 10 h1 hd,lo,orderOf_eq_of_pow_and_pow_div_prime
    (by omega : 0 < p-1) h1 hd⟩,hi⟩

private theorem first : 17 ∈ Cands 1 := by
  refine ⟨by decide, by decide, ?_⟩
  apply orderOf_eq_prime_pow (p:=2) (n:=3) <;> decide

private theorem initial (k : ℕ) (hk : 0 < k) (lb : 15 ≤ k) (ub : k < 17)
    (h : ∀ a < 10^1, ∃ i : ℕ, 10^1 * (10^i % k) / k = a) : False := by
  obtain ⟨i,hi⟩ := h 9 (by decide)
  have hl := (Nat.le_div_iff_mul_le hk).mp hi.ge
  have hm := Nat.mod_lt (10^i) hk
  have ht := Nat.mod_add_div (10^i) k
  have hn : i ≠ 0 := by
    intro he
    rw [he,pow_zero,Nat.mod_eq_of_lt (by omega : 1 < k)] at hl
    omega
  have hd := dvd_pow_self 10 hn
  interval_cases k <;> omega

private def close (n : ℕ) : Prop := ∃ p ∈ Cands n, 2*p ≤ 3*10^n

private theorem certified (n p : ℕ) (L : List (ℕ × ℕ)) (h : verify n p L) : close n :=
  ⟨p, sound n p L h⟩

-- BEGIN GENERATED
set_option maxRecDepth 8192 in
private theorem witness2 : close 2 :=
  certified 2 113 [(2, 4), (7, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness3 : close 3 :=
  certified 3 1153 [(2, 7), (3, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness4 : close 4 :=
  certified 4 13313 [(2, 10), (13, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness5 : close 5 :=
  certified 5 147457 [(2, 14), (3, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness6 : close 6 :=
  certified 6 1376257 [(2, 16), (3, 1), (7, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness7 : close 7 :=
  certified 7 10223617 [(2, 18), (3, 1), (13, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness8 : close 8 :=
  certified 8 111149057 [(2, 21), (53, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness9 : close 9 :=
  certified 9 1107296257 [(2, 25), (3, 1), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness10 : close 10 :=
  certified 10 12348030977 [(2, 29), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness11 : close 11 :=
  certified 11 142807662593 [(2, 30), (7, 1), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness12 : close 12 :=
  certified 12 1211180777473 [(2, 33), (3, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness13 : close 13 :=
  certified 13 12266426597377 [(2, 35), (3, 1), (7, 1), (17, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness14 : close 14 :=
  certified 14 103903848824833 [(2, 39), (3, 3), (7, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness15 : close 15 :=
  certified 15 1337006139375617 [(2, 46), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness16 : close 16 :=
  certified 16 12947848928690177 [(2, 49), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness17 : close 17 :=
  certified 17 138907901006708737 [(2, 47), (3, 1), (7, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness18 : close 18 :=
  certified 18 1288029493427961857 [(2, 53), (11, 1), (13, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness19 : close 19 :=
  certified 19 11853474219239145473 [(2, 55), (7, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness20 : close 20 :=
  certified 20 122209679488325779457 [(2, 61), (53, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness21 : close 21 :=
  certified 21 1097581272385718321153 [(2, 63), (7, 1), (17, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness22 : close 22 :=
  certified 22 13576803638250229989377 [(2, 69), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness23 : close 23 :=
  certified 23 109795020726719251218433 [(2, 70), (3, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness24 : close 24 :=
  certified 24 1095589024025757689577473 [(2, 75), (29, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness25 : close 25 :=
  certified 25 10559211455696526697824257 [(2, 74), (13, 1), (43, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness26 : close 26 :=
  certified 26 104723199124117252258922497 [(2, 77), (3, 2), (7, 1), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness27 : close 27 :=
  certified 27 1442852965710059920011821057 [(2, 79), (7, 1), (11, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness28 : close 28 :=
  certified 28 11697566230591151894456958977 [(2, 82), (41, 1), (59, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness29 : close 29 :=
  certified 29 133697524242821069689105416193 [(2, 92), (3, 3)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness30 : close 30 :=
  certified 30 1247843559599663317098317217793 [(2, 94), (3, 2), (7, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness31 : close 31 :=
  certified 31 13627243952453466066089559457793 [(2, 98), (43, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness32 : close 32 :=
  certified 32 128111938785565433888760567693313 [(2, 96), (3, 1), (7, 2), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness33 : close 33 :=
  certified 33 1102222196898445464601383437074433 [(2, 99), (37, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness34 : close 34 :=
  certified 34 12899612507922462389630451817906177 [(2, 106), (3, 1), (53, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness35 : close 35 :=
  certified 35 135811014706051585158750794611163137 [(2, 107), (3, 3), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness36 : close 36 :=
  certified 36 1301968437277608027854021954551939073 [(2, 110), (17, 1), (59, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness37 : close 37 :=
  certified 37 10966130965225555951456408247312842753 [(2, 118), (3, 1), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness38 : close 38 :=
  certified 38 117636677626965054751986924834810494977 [(2, 119), (3, 1), (59, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness39 : close 39 :=
  certified 39 1284034243928228733225077620230812860417 [(2, 121), (3, 1), (7, 1), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness40 : close 40 :=
  certified 40 11931150490165404875184572173076372914177 [(2, 124), (3, 1), (11, 1), (17, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness41 : close 41 :=
  certified 41 131529768638908995455577516228860656484353 [(2, 123), (3, 1), (7, 1), (19, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness42 : close 42 :=
  certified 42 1344795914071548807607256448570347971674113 [(2, 132), (13, 1), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness43 : close 43 :=
  certified 43 12696615674554055948745433352494135505846273 [(2, 134), (11, 1), (53, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness44 : close 44 :=
  certified 44 114204206856537683353723932247820320056016897 [(2, 136), (3, 1), (19, 1), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness45 : close 45 :=
  certified 45 1103886887327265845506018054496093894546030593 [(2, 143), (3, 2), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness46 : close 46 :=
  certified 46 14406281398250782549432074004130841532863348737 [(2, 145), (17, 1), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness47 : close 47 :=
  certified 47 111994342387020789416792377165240071483033649153 [(2, 145), (3, 4), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness48 : close 48 :=
  certified 48 1068562506932793338449825476752218889920557613057 [(2, 146), (3, 2), (11, 3)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness49 : close 49 :=
  certified 49 10687230722982227589364445339237819581234006720513 [(2, 156), (3, 2), (13, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness50 : close 50 :=
  certified 50 120528213153632900035610133548070965277250186903553 [(2, 155), (7, 1), (13, 1), (29, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness51 : close 51 :=
  certified 51 1018666641219639333987968328403249264700184982454273 [(2, 160), (17, 1), (41, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness52 : close 52 :=
  certified 52 11417250790829013597007185913179602949552145025728513 [(2, 162), (3, 2), (7, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness53 : close 53 :=
  certified 53 139181723926296546706373313989237064527873767932690433 [(2, 170), (3, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness54 : close 54 :=
  certified 54 1293043112605593724239855304158073373678311134342414337 [(2, 175), (3, 3)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness55 : close 55 :=
  certified 55 12283909569753140380278625389501697049943955776252936193 [(2, 174), (3, 3), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness56 : close 56 :=
  certified 56 139073970333579413896019992713890558413400575338161897473 [(2, 178), (3, 1), (11, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness57 : close 57 :=
  certified 57 1116423001520800033314055809279000240266251450510754185217 [(2, 179), (31, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness58 : close 58 :=
  certified 58 12100584790677058425597508126378841313853564108761722781697 [(2, 183), (3, 1), (7, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness59 : close 59 :=
  certified 59 111590195303690563110221397128976913514382107920921176047617 [(2, 184), (3, 1), (37, 1), (41, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness60 : close 60 :=
  certified 60 1393516585255843129571545251952101944374722908671015661862913 [(2, 193), (3, 1), (37, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness61 : close 61 :=
  certified 61 10551808017185010364007962020412087245468059502144042016178177 [(2, 192), (41, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness62 : close 62 :=
  certified 62 131668486001471015702219518941204010744163007803077587942506497 [(2, 196), (3, 1), (19, 1), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness63 : close 63 :=
  certified 63 1071827675520746513786488715591555455882309396853122821146017793 [(2, 200), (23, 1), (29, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness64 : close 64 :=
  certified 64 10181559448424962385833871817073606249580678168607775404469518337 [(2, 206), (3, 2), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness65 : close 65 :=
  certified 65 107369172365208694250611739161867120450123515232591086083496738817 [(2, 208), (3, 2), (29, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness66 : close 66 :=
  certified 66 1421715937525522020421893373729550836305083787907413001933198196737 [(2, 215), (3, 3)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness67 : close 67 :=
  certified 67 14009825801032748242907407620293282199423013160004298956550057230337 [(2, 211), (3, 2), (11, 1), (43, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness68 : close 68 :=
  certified 68 117528517502109820354876518894976202467886926467012808159811050930177 [(2, 218), (3, 2), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness69 : close 69 :=
  certified 69 1176548922521120889789140205281966069866696005814934670933162241032193 [(2, 218), (3, 1), (7, 2), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness70 : close 70 :=
  certified 70 10029100160180038003616129612371302610593017725185092962970543012708353 [(2, 226), (3, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness71 : close 71 :=
  certified 71 100075322028463174917803960003016869060541080096470605049856601245089793 [(2, 231), (29, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness72 : close 72 :=
  certified 72 1428661493785646703998994463491344268657379557239270016918642514326454273 [(2, 232), (3, 2), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness73 : close 73 :=
  certified 73 14162383503614236891816119029392456228429675610893633211193499707236155393 [(2, 234), (3, 3), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness74 : close 74 :=
  certified 74 117716185690859855958487195986996946117006114629338113084852013161120792577 [(2, 237), (13, 1), (41, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness75 : close 75 :=
  certified 75 1244633329194823111170834133179589661993223187605318829811788968423069843457 [(2, 236), (3, 1), (13, 1), (17, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness76 : close 76 :=
  certified 76 11477438532800384604973100564825998678815335394104020751957953883596858064897 [(2, 245), (7, 1), (29, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness77 : close 77 :=
  certified 77 141121608757979113172477137979338387696172793811249437423088930509644126748673 [(2, 251), (3, 1), (13, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness78 : close 78 :=
  certified 78 1403074456305292336734051544909960508440794892315691522071864943720884875558913 [(2, 249), (3, 1), (11, 1), (47, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness79 : close 79 :=
  certified 79 11503220365169630789110380041956839345798290039127229783794864361286119972667393 [(2, 251), (11, 1), (17, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness80 : close 80 :=
  certified 80 112549910738671341951710997428444646433378425095002628246352771655691562010017793 [(2, 258), (3, 5)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness81 : close 81 :=
  certified 81 1178300300078929604630258343448408150314875363957558379665520374864524007215988737 [(2, 262), (3, 1), (53, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness82 : close 82 :=
  certified 82 11249433053583743017790768335564047623760885550236312077561383201536776370779062273 [(2, 263), (3, 1), (11, 1), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness83 : close 83 :=
  certified 83 118926812677148819466077898714843106894673709690508785389133779722175353885548347393 [(2, 266), (17, 1), (59, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness84 : close 84 :=
  certified 84 1083621277224788695015439597562264360827939215215912053510761328894277725982080106497 [(2, 266), (13, 1), (19, 1), (37, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness85 : close 85 :=
  certified 85 10278691462967773541251606065595532652527890873031730396623359019497444743400214495233 [(2, 271), (3, 2), (7, 1), (43, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness86 : close 86 :=
  certified 86 136229656067329251098227266215999263328298779588531283927783345232940663000015245934593 [(2, 277), (3, 1), (11, 1), (17, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness87 : close 87 :=
  certified 87 1313244171144592851941556249012698780890267023199246316366225188983499296798720944766977 [(2, 282), (13, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness88 : close 88 :=
  certified 88 13136327049230379977557401413940634846715955045670567442704755514654470776557619864666113 [(2, 281), (3, 1), (7, 2), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness89 : close 89 :=
  certified 89 115814148678929064291934641037190903138393726116932349698948048618994517866793709827260417 [(2, 285), (3, 4), (23, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness90 : close 90 :=
  certified 90 1141854150796870130388757641745100648870647322230710359243305290946694205140776630223896577 [(2, 291), (7, 1), (41, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness91 : close 91 :=
  certified 91 14683219893380745716316583185410811893545917624216292683570978685782087569546541645925711873 [(2, 287), (3, 10)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness92 : close 92 :=
  certified 92 130943218853751183732943524408065339915089702680338464611204403260061322925411987644351512577 [(2, 295), (11, 2), (17, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness93 : close 93 :=
  certified 93 1459790906540701091572124891456370624663508537610851565612124149518583498942901167068677144577 [(2, 297), (3, 2), (7, 2), (13, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness94 : close 94 :=
  certified 94 13499437415168639293700989577088949073288081044824159532965702757871484873531632351877374410753 [(2, 300), (3, 1), (47, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness95 : close 95 :=
  certified 95 108679943409397501674594114368017143648417941738865030843939365253954951104973539948296616804353 [(2, 303), (3, 3), (13, 1), (19, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness96 : close 96 :=
  certified 96 1228609730622476600127605258724478706543938441082098126463679206061804119614059847620629559771137 [(2, 310), (19, 1), (31, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness97 : close 97 :=
  certified 97 14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 [(2, 320), (7, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness98 : close 98 :=
  certified 98 105731358278085049078553574455392829672833873856654312112378559587199876426141707226136623303360513 [(2, 319), (3, 2), (11, 1)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness99 : close 99 :=
  certified 99 1080275443417000274171282227895250981960317812181877138400716293156087626313558958174113075468173313 [(2, 318), (7, 1), (17, 2)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem witness100 : close 100 :=
  certified 100 14144506151868266565619833738254774102899109347045754642589309526998739024119401722252054939694006273 [(2, 321), (7, 1), (11, 1), (43, 1)] (by decide +kernel)

private theorem witnesses (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 100) : close n := by
  interval_cases n
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50
  · exact witness51
  · exact witness52
  · exact witness53
  · exact witness54
  · exact witness55
  · exact witness56
  · exact witness57
  · exact witness58
  · exact witness59
  · exact witness60
  · exact witness61
  · exact witness62
  · exact witness63
  · exact witness64
  · exact witness65
  · exact witness66
  · exact witness67
  · exact witness68
  · exact witness69
  · exact witness70
  · exact witness71
  · exact witness72
  · exact witness73
  · exact witness74
  · exact witness75
  · exact witness76
  · exact witness77
  · exact witness78
  · exact witness79
  · exact witness80
  · exact witness81
  · exact witness82
  · exact witness83
  · exact witness84
  · exact witness85
  · exact witness86
  · exact witness87
  · exact witness88
  · exact witness89
  · exact witness90
  · exact witness91
  · exact witness92
  · exact witness93
  · exact witness94
  · exact witness95
  · exact witness96
  · exact witness97
  · exact witness98
  · exact witness99
  · exact witness100
-- END GENERATED

theorem wilson {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 100) :
    ∃ p, IsLeast (Cands n) p ∧ IsLeast {k : ℕ | 0 < k ∧ AllBlocks n k} p := by
  classical
  have ex : ∃ p, p ∈ Cands n := by
    by_cases h : n = 1
    · exact ⟨17,h.symm ▸ first⟩
    obtain ⟨p,hp,_⟩ := witnesses n (by omega) hu
    exact ⟨p,hp⟩
  let p := Nat.find ex
  have least : IsLeast (Cands n) p := ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  have pos := least.1.1.pos
  refine ⟨p,least,⟨pos,(OMA.solution n p hn pos).mpr (covers_candidate hn least.1)⟩,?_⟩
  intro k hk
  have h := (OMA.solution n k hn hk.1).mp hk.2
  by_contra! hlt
  apply hlt.not_ge
  apply least.2
  apply candidate_of_small hn hk.1 _ h
  by_cases h1 : n = 1
  · subst n
    have := least.2 first
    by_contra! bad
    exact initial k hk.1 (by omega) (by omega) h
  obtain ⟨q,hq,hb⟩ := witnesses n (by omega) hu
  have := least.2 hq
  omega

#print axioms wilson
end WilsonRange
