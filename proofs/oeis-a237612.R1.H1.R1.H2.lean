import OMAReductions.R_oeis_a237612_R1_H1_R1


private def fastFactorial : ℕ := 1718416206065652067076935516028757015578050363242258250108498808062029984590968912810635577616431264640765110174719468067875959399161535685232624254411483819753388056262209356853883573896798429287304672707021245336475663325505739542167331239909623981693799690073039785047249838400246603604586960598570921486151139193363199485906389464342910880987407828470655367577414565098910974416546518716501088312360454485834313418321066961647707659460238725336958728216735316526173227123374007918271220215441268963266727869435903740556121924010315136929159078387712765193951267919469104927006865415541174963007443224747264193301330909336973892063062794441152572208584263058221982577320318872644096441224960870368448939305673663858445079288717458036357164300420081438852573886959678807543063001429069632098156941772669143860905077422460946282827007328726816055861353291244989976102011533744788916494020042610693948520089664696454742550043804965375937967970794832392397858389337588672172798404333234973016356637842892051504792516782742409826957595510989018644921719450917927670974445171355797493218525898687322188199867485144940972607226412692023676514664588985396386207180557300822739542097964899121604744677813016759105049788649241242164061114268526380425415216090532828062535176281499231541528539812230405047356002189810418810661717678465166862189811564503482823608795587605902277607126192473114076675558869908245169974438711755965987678401390867145490882833566090514195875181302797393366240357608737884975726407061440713957725255433188873086155117647914305379269506755787257972591730190116872134113205531788787983886032919895970043949776304395280883341130518117221175565694535861983632588713287552255503300879970302243415154296880787045026993870459495676090394168112882481979228282968311923567753843132650875082319542122967248025204256535118064283088842288561999983757473764321984831587233102695330969882179549419879176853191833007495991612538848836967670810392159906577059678396726815609471123116875042891392145516519397869515360024007354941443930265230081239515266030145596423887351874052894094593454116151000599966462668163024780697483353396904617725050667075779360138288012073847957335705887563354284137834140144904663230957786628951431634782396646177748659649103766567529267971415358897384173335078838086090317877186326525886990283224026561951680713137305417336462459195808767520340805151268527118617529110724896290599546474505648800437278947438615221943095088850757065191811432455433017217672301239908371721597630502994111381769188637216175894676415230817938217084112962341141091204788566543919419318049221003224607319301772737229433713097064862229097722727176634227347313421060859135748329781285272889706672255187830116229909911781251855779497698196404537131600780856416932009832937508180011456384733275557244497092991921690386695313535274386802856167561197474727220383759334517855661212930760088413557949176082919360966623452394472419473664272254300313411576010250880934372420928869056768103984819966833736568884059695758897155774352738489808482582610181436803787285810592409896711771614568154658743511500726266969859620733029362220244119539630381338959435093540049241322985571700145087649386780308442223203100194271497206617465000823144336087072985860330762680236167775049318361279875559127577301797060002561513308893824837889369604643343093944075930380704405799521855860518887160061190664793624166762327182846756096234423513502426223740909158801443858866417293104764473714420564895586490615478467869191469157127254231794906387798113328824338469038015560944897499768465081260734036769293225378385332631192899336784742274794097101528203881877445959021474395899335826736240566104569363070800943478812813082447893181974405237392002291561794221120061006047394639895633118518623469173407032458051537532141291189003539076714452982561772125842867743439071278345109852416219458803617722984357582468720352565082441354097259423736471243688372827887245696743097631285366223045592697965157614334980884160941316147047997478158703288644680208094158083876633263380172550857335932732573377088063960038346946890436572315648717801626100039278620100666897332885245205320076699437555227109884132784250384268050387959273254799376399823110235092630186898691015761195420652861775204651332310646525583985135123368168533268527024201219305688930110637865622981461778278972193524365015123994125208690397977966043439811136199400368330504831593016888339891171209919325769202131423359679062829624392932568963792650373526556484895702465337475170674625789048868367535087645048846549706572583478436556343002966975059238571635299068490802094171207570131589928427548170564532353714839599330169535044328449460572681701928193955362601205900709862351909399680494825526819056982740057513439903589918669871095772421709523315436664961764509937583430845059505618967354085195582778969199440980212312080966843509032602106005577426932452979137063428443334173196166493663107281306252067034185193969083601771274215025618986775289454103527051639729552063010954129617545442553804949684781486527166740604560914691268086480467313646320809529162727845900016085012862533527142400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def smallPrimorial : ℕ := 6469693230

private def smallFactorial : ℕ := 2658271574788448768043625811014615890319638528000000000

private def lowPrime (x : ℕ) : Bool :=
  if x < 45 then decide x.Prime else Nat.gcd x smallFactorial == 1

private theorem smallFactorial_eq : smallFactorial = Nat.factorial 44 := by decide

private theorem gcd_factorial_prime {x f : ℕ}
    (hf : 1 ≤ f) (hlarge : f < x) (hbound : x < (f + 1) ^ 2) :
    (Nat.gcd x (Nat.factorial f) == 1) = decide x.Prime := by
  by_cases hp : x.Prime
  · have hd : ¬ x ∣ Nat.factorial f := fun h => (Nat.not_le_of_lt hlarge) (hp.dvd_factorial.mp h)
    have hc : Nat.gcd x (Nat.factorial f) = 1 := hp.coprime_iff_not_dvd.mpr hd
    simp [hc, hp]
  · have hxpos : 0 < x := by omega
    have hmin := Nat.minFac_sq_le_self hxpos hp
    have hle : x.minFac ≤ f := by
      by_contra! h
      have hsq : (f + 1) ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
    have hdvd := Nat.dvd_factorial hprime.pos hle
    have hne : Nat.gcd x (Nat.factorial f) ≠ 1 := by
      intro he
      have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
      rw [he] at hd
      exact hprime.ne_one (Nat.dvd_one.mp hd)
    simp [hp, hne]

private theorem lowPrime_eq (x : ℕ) (hx : x < 1963) :
    lowPrime x = decide x.Prime := by
  unfold lowPrime
  split
  · rfl
  next hlarge =>
    rw [smallFactorial_eq]
    exact gcd_factorial_prime (f := 44) (by decide) (by omega) (by omega)

private def quickPrime (x : ℕ) : Bool :=
  if x < 1963 then lowPrime x else (Nat.gcd x smallPrimorial == 1) && (Nat.gcd x fastFactorial == 1)

private def countLoop (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => countLoop lo n (acc + (quickPrime (lo + n)).toNat)

private def countBlock (lo len : ℕ) : ℕ := countLoop lo len 0

private theorem countLoop_add (lo len acc : ℕ) :
    countLoop lo len acc = acc + countLoop lo len 0 := by
  induction len generalizing acc with
  | zero => simp [countLoop]
  | succ len ih =>
    simp only [countLoop, Nat.zero_add]
    rw [ih (acc + _), ih ((quickPrime (lo + len)).toNat), Nat.add_assoc]

private theorem countBlock_succ (lo len : ℕ) :
    countBlock lo (len + 1) = countBlock lo len + (quickPrime (lo + len)).toNat := by
  simp only [countBlock, countLoop, Nat.zero_add]
  rw [countLoop_add]
  exact Nat.add_comm _ _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fastFactorial_eq : fastFactorial = Nat.factorial 1962 := by decide

private theorem smallPrimorial_dvd : smallPrimorial ∣ fastFactorial := by decide

private theorem quickPrime_eq (x : ℕ) (hx : x ≤ 3853304) :
    quickPrime x = decide x.Prime := by
  unfold quickPrime
  split
  · exact lowPrime_eq x (by omega)
  next hlarge =>
    have hdvdGcd : Nat.gcd x smallPrimorial ∣ Nat.gcd x fastFactorial :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans smallPrimorial_dvd)
    rw [fastFactorial_eq] at hdvdGcd ⊢
    by_cases hp : x.Prime
    · have hnot : ¬ x ∣ Nat.factorial 1962 :=
        fun hd => hlarge (by have := hp.dvd_factorial.mp hd; omega)
      have hc := hp.coprime_iff_not_dvd.mpr hnot
      have he : Nat.gcd x (Nat.factorial 1962) = 1 := hc
      rw [he] at hdvdGcd
      have hs := Nat.dvd_one.mp hdvdGcd
      simp [hp, hs, show Nat.gcd x (Nat.factorial 1962) = 1 from hc]
    · have hxpos : 0 < x := by omega
      have hmin := Nat.minFac_sq_le_self hxpos hp
      have hle : x.minFac ≤ 1962 := by
        by_contra! h
        have hsq : 1963 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left h 2
        omega
      have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
      have hdvd := Nat.dvd_factorial hprime.pos hle
      have hne : Nat.gcd x (Nat.factorial 1962) ≠ 1 := by
        intro he
        have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
        rw [he] at hd
        have h1 := Nat.dvd_one.mp hd
        exact hprime.ne_one h1
      simp [hp, hne]

private theorem countBlock_eq (lo len : ℕ) (h : lo + len ≤ 3853305) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo + countBlock lo len := by
  induction len with
  | zero => simp [countBlock, countLoop]
  | succ len ih =>
    have hbound : lo + len ≤ 3853304 := by omega
    rw [Nat.add_succ, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting' (lo + len) + (if Nat.Prime (lo + len) then 1 else 0) = _
    rw [ih (by omega), countBlock_succ, quickPrime_eq _ hbound, Nat.add_assoc]
    by_cases hp : Nat.Prime (lo + len) <;> simp [hp, Nat.primeCounting']

private theorem step {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 3853305 ∧ a + countBlock lo (hi - lo) = b) :
    Nat.primeCounting' hi = b := by
  obtain ⟨hle, hhi, hv⟩ := check
  have he : lo + (hi - lo) = hi := by omega
  have h := countBlock_eq lo (hi - lo) (by omega)
  rw [he, prev, hv] at h
  exact h

private def pairValue (x : ℕ) : ℕ :=
  if x % 2 = 0 then (x == 2).toNat + (quickPrime (x + 1)).toNat
  else (quickPrime x).toNat + (x + 1 == 2).toNat

private theorem quickPrime_even {x : ℕ} (h : x ≤ 3853304) (he : x % 2 = 0) :
    quickPrime x = (x == 2) := by
  rw [quickPrime_eq x h]
  have hiff : x.Prime ↔ x = 2 := by
    constructor
    · intro hp
      exact hp.eq_two_or_odd.resolve_right (by omega)
    · rintro rfl
      exact Nat.prime_two
  by_cases hx : x = 2 <;> simp [hiff, hx, Nat.prime_two]

private theorem pairValue_eq (x : ℕ) (h : x + 1 ≤ 3853304) :
    pairValue x = (quickPrime x).toNat + (quickPrime (x + 1)).toNat := by
  unfold pairValue
  split
  · next he => rw [quickPrime_even (by omega) he]
  · next ho => rw [quickPrime_even h (by omega)]

private def pairLoop (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => pairLoop lo n (acc + pairValue (lo + 2 * n))

private theorem pairLoop_eq (lo len acc : ℕ) (h : lo + 2 * len ≤ 3853305) :
    pairLoop lo len acc = countLoop lo (2 * len) acc := by
  induction len generalizing acc with
  | zero => rfl
  | succ len ih =>
    rw [pairLoop, ih _ (by omega), pairValue_eq _ (by omega)]
    have he : 2 * (len + 1) = 2 * len + 1 + 1 := by omega
    rw [he]
    simp only [countLoop, Nat.add_assoc]
    congr 1
    omega

private def pairedBlock (lo len : ℕ) : ℕ :=
  pairLoop lo (len / 2)
    (if len % 2 = 0 then 0 else (quickPrime (lo + 2 * (len / 2))).toNat)

private theorem pairedBlock_eq (lo len : ℕ) (h : lo + len ≤ 3853305) :
    pairedBlock lo len = countBlock lo len := by
  unfold pairedBlock countBlock
  rw [pairLoop_eq _ _ _ (by omega)]
  by_cases he : len % 2 = 0
  · simp only [he, if_true]
    rw [show 2 * (len / 2) = len by omega]
  · simp only [he, if_false]
    conv_rhs => rw [show len = 2 * (len / 2) + 1 by omega, countLoop, Nat.zero_add]

private theorem pairedStep {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 3853305 ∧ a + pairedBlock lo (hi - lo) = b) :
    Nat.primeCounting' hi = b := by
  obtain ⟨hl, hh, hv⟩ := check
  rw [pairedBlock_eq _ _ (by omega)] at hv
  exact step prev ⟨hl, hh, hv⟩

private def wheelValue (x : ℕ) : ℕ :=
  (if x = 0 then 3 else 0) +
    (quickPrime (x + 1)).toNat + (quickPrime (x + 7)).toNat +
    (quickPrime (x + 11)).toNat + (quickPrime (x + 13)).toNat +
    (quickPrime (x + 17)).toNat + (quickPrime (x + 19)).toNat +
    (quickPrime (x + 23)).toNat + (quickPrime (x + 29)).toNat

private theorem quickPrime_composite {x d : ℕ} (h : x ≤ 3853304)
    (hd : d ∣ x) (hlo : 1 < d) (hhi : d < x) : quickPrime x = false := by
  rw [quickPrime_eq x h]
  have hn : ¬ x.Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  simp [hn]

set_option maxHeartbeats 0 in
private theorem wheelValue_eq (x : ℕ) (hm : x % 30 = 0) (h : x + 30 ≤ 3853305) :
    wheelValue x = countLoop x 30 0 := by
  by_cases hz : x = 0
  · subst x
    decide
  have h0 : quickPrime x = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h2 : quickPrime (x + 2) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h3 : quickPrime (x + 3) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h4 : quickPrime (x + 4) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h5 : quickPrime (x + 5) = false :=
    quickPrime_composite (d := 5) (by omega) (by omega) (by decide) (by omega)
  have h6 : quickPrime (x + 6) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h8 : quickPrime (x + 8) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h9 : quickPrime (x + 9) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h10 : quickPrime (x + 10) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h12 : quickPrime (x + 12) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h14 : quickPrime (x + 14) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h15 : quickPrime (x + 15) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h16 : quickPrime (x + 16) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h18 : quickPrime (x + 18) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h20 : quickPrime (x + 20) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h21 : quickPrime (x + 21) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h22 : quickPrime (x + 22) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h24 : quickPrime (x + 24) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h25 : quickPrime (x + 25) = false :=
    quickPrime_composite (d := 5) (by omega) (by omega) (by decide) (by omega)
  have h26 : quickPrime (x + 26) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h27 : quickPrime (x + 27) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h28 : quickPrime (x + 28) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  simp only [wheelValue, hz, if_false, countLoop, h0, h2, h3, h4, h5, h6, h8, h9, h10, h12, h14, h15, h16, h18, h20, h21, h22, h24, h25, h26, h27, h28,
    Bool.toNat_false, Nat.add_zero, Nat.zero_add]
  omega

private theorem countLoop_append (lo len extra acc : ℕ) :
    countLoop lo (len + extra) acc =
      countLoop lo len (countLoop (lo + len) extra acc) := by
  induction extra generalizing acc with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ, countLoop, ih, countLoop, Nat.add_assoc]

private def wheelLoop (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => wheelLoop lo n (acc + wheelValue (lo + 30 * n))

private theorem wheelLoop_eq (lo len acc : ℕ) (hm : lo % 30 = 0)
    (h : lo + 30 * len ≤ 3853305) :
    wheelLoop lo len acc = countLoop lo (30 * len) acc := by
  induction len generalizing acc with
  | zero => rfl
  | succ len ih =>
    rw [wheelLoop, ih _ (by omega)]
    have he : 30 * (len + 1) = 30 * len + 30 := by omega
    rw [he, countLoop_append, countLoop_add (lo + 30 * len), wheelValue_eq _ (by omega) (by omega)]

private theorem wheelStep {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 3853305 ∧ lo % 30 = 0 ∧ hi % 30 = 0 ∧
      a + wheelLoop lo ((hi - lo) / 30) 0 = b) : Nat.primeCounting' hi = b := by
  obtain ⟨hl, hh, hm, hn, hv⟩ := check
  rw [wheelLoop_eq _ _ _ hm (by omega), show 30 * ((hi - lo) / 30) = hi - lo by omega] at hv
  exact step prev ⟨hl, hh, hv⟩

open OMA.S_oeis_a237612

private def claim (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

private theorem w (n k root : ℕ) {p rank endpoint c : ℕ}
    (hr : Nat.primeCounting' p = rank) (hc : Nat.primeCounting' endpoint = c)
    (check : 0 < k ∧ k < p ∧ p ≤ 3853304 ∧ quickPrime p = true ∧ rank = n - 1 ∧
      k * n + 1 = endpoint ∧ c = root * root) : claim n := by
  obtain ⟨hk, hkp, hbound, hp, hn, he, hs⟩ := check
  rw [quickPrime_eq _ hbound] at hp
  have hnth : Nat.nth Nat.Prime (Nat.primeCounting' p) = p :=
    Nat.nth_count (of_decide_eq_true hp : p.Prime)
  rw [hr, hn] at hnth
  have hc' : Nat.primeCounting (k * n) = c := by
    change Nat.primeCounting' (k * n + 1) = c
    rwa [he]
  exact ⟨k, hk, hkp.trans_eq hnth.symm, root, hc'.trans hs⟩

private theorem wLower (n k root : ℕ) {endpoint c : ℕ}
    (hc : Nat.primeCounting' endpoint = c)
    (check : 0 < k ∧ k ≤ n ∧ k * n + 1 = endpoint ∧ c = root * root) : claim n := by
  obtain ⟨hk, hkn, he, hs⟩ := check
  have hn := Nat.add_two_le_nth_prime (n - 1)
  have hpr : k < pr n := by
    unfold pr
    omega
  have hc' : Nat.primeCounting (k * n) = c := by
    change Nat.primeCounting' (k * n + 1) = c
    rwa [he]
  exact ⟨k, hk, hpr, root, hc'.trans hs⟩

private theorem c0 : Nat.primeCounting' 0 = 0 := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3000 : Nat.primeCounting' 3000 = 430 :=
  wheelStep (c0) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3253 : Nat.primeCounting' 3253 = 458 :=
  pairedStep (c3000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4871 : Nat.primeCounting' 4871 = 651 :=
  pairedStep (c3253) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5167 : Nat.primeCounting' 5167 = 687 :=
  pairedStep (c4871) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5953 : Nat.primeCounting' 5953 = 780 :=
  pairedStep (c5167) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  pairedStep (c5953) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7187 : Nat.primeCounting' 7187 = 917 :=
  pairedStep (c6000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7703 : Nat.primeCounting' 7703 = 977 :=
  pairedStep (c7187) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7841 : Nat.primeCounting' 7841 = 990 :=
  pairedStep (c7703) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1003000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1003000 = 78731 :=
  pairedStep (h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1006000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1006000 = 78939 :=
  pairedStep (c1003000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1009000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1009000 = 79176 :=
  pairedStep (c1006000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1012000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1012000 = 79387 :=
  pairedStep (c1009000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1015000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1015000 = 79608 :=
  pairedStep (c1012000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1018000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1018000 = 79826 :=
  pairedStep (c1015000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1021000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1021000 = 80049 :=
  pairedStep (c1018000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1024000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1024000 = 80265 :=
  pairedStep (c1021000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1027000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1027000 = 80486 :=
  pairedStep (c1024000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1030000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1030000 = 80702 :=
  pairedStep (c1027000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1033000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1033000 = 80907 :=
  pairedStep (c1030000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1036000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1036000 = 81126 :=
  pairedStep (c1033000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1037333 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1037333 = 81225 :=
  pairedStep (c1036000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1039000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1039000 = 81339 :=
  pairedStep (c1037333 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1042000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1042000 = 81554 :=
  pairedStep (c1039000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1045000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1045000 = 81774 :=
  pairedStep (c1042000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1048000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1048000 = 81989 :=
  pairedStep (c1045000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1051000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1051000 = 82196 :=
  pairedStep (c1048000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1054000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1054000 = 82403 :=
  pairedStep (c1051000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1057000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1057000 = 82619 :=
  pairedStep (c1054000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1060000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1060000 = 82832 :=
  pairedStep (c1057000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1063000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1063000 = 83033 :=
  pairedStep (c1060000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1066000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1066000 = 83257 :=
  pairedStep (c1063000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1069000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1069000 = 83472 :=
  pairedStep (c1066000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1072000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1072000 = 83697 :=
  pairedStep (c1069000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1075000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1075000 = 83905 :=
  pairedStep (c1072000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1078000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1078000 = 84123 :=
  pairedStep (c1075000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1081000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1081000 = 84352 :=
  pairedStep (c1078000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1084000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1084000 = 84564 :=
  pairedStep (c1081000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1087000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1087000 = 84776 :=
  pairedStep (c1084000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1090000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1090000 = 84976 :=
  pairedStep (c1087000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1093000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1093000 = 85205 :=
  pairedStep (c1090000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1096000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1096000 = 85437 :=
  pairedStep (c1093000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1099000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1099000 = 85637 :=
  pairedStep (c1096000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1102000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1102000 = 85858 :=
  pairedStep (c1099000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1105000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1105000 = 86081 :=
  pairedStep (c1102000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1108000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1108000 = 86299 :=
  pairedStep (c1105000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1111000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1111000 = 86526 :=
  pairedStep (c1108000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1114000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1114000 = 86749 :=
  pairedStep (c1111000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1117000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1117000 = 86957 :=
  pairedStep (c1114000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1120000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1120000 = 87166 :=
  pairedStep (c1117000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1123000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1123000 = 87377 :=
  pairedStep (c1120000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1126000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1126000 = 87592 :=
  pairedStep (c1123000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1129000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1129000 = 87814 :=
  pairedStep (c1126000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1132000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1132000 = 88033 :=
  pairedStep (c1129000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1135000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1135000 = 88249 :=
  pairedStep (c1132000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1138000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1138000 = 88466 :=
  pairedStep (c1135000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1141000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1141000 = 88669 :=
  pairedStep (c1138000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1144000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1144000 = 88877 :=
  pairedStep (c1141000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1147000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1147000 = 89090 :=
  pairedStep (c1144000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1150000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1150000 = 89302 :=
  pairedStep (c1147000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1153000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1153000 = 89519 :=
  pairedStep (c1150000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1156000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1156000 = 89736 :=
  pairedStep (c1153000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1159000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1159000 = 89962 :=
  pairedStep (c1156000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1162000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1162000 = 90180 :=
  pairedStep (c1159000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1165000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1165000 = 90411 :=
  pairedStep (c1162000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1167697 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1167697 = 90601 :=
  pairedStep (c1165000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1168000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1168000 = 90627 :=
  pairedStep (c1167697 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1171000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1171000 = 90840 :=
  pairedStep (c1168000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1174000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1174000 = 91044 :=
  pairedStep (c1171000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1177000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1177000 = 91262 :=
  pairedStep (c1174000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1180000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1180000 = 91490 :=
  pairedStep (c1177000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1183000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1183000 = 91712 :=
  pairedStep (c1180000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1186000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1186000 = 91937 :=
  pairedStep (c1183000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1189000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1189000 = 92151 :=
  pairedStep (c1186000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1192000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1192000 = 92367 :=
  pairedStep (c1189000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1195000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1195000 = 92587 :=
  pairedStep (c1192000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1198000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1198000 = 92792 :=
  pairedStep (c1195000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1201000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1201000 = 93002 :=
  pairedStep (c1198000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1204000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1204000 = 93216 :=
  pairedStep (c1201000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1207000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1207000 = 93413 :=
  pairedStep (c1204000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1210000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1210000 = 93614 :=
  pairedStep (c1207000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1213000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1213000 = 93840 :=
  pairedStep (c1210000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1216000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1216000 = 94059 :=
  pairedStep (c1213000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1218589 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1218589 = 94249 :=
  pairedStep (c1216000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1219000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1219000 = 94277 :=
  pairedStep (c1218589 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1222000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1222000 = 94485 :=
  pairedStep (c1219000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1225000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1225000 = 94693 :=
  pairedStep (c1222000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1228000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1228000 = 94906 :=
  pairedStep (c1225000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1231000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1231000 = 95116 :=
  pairedStep (c1228000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1234000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1234000 = 95325 :=
  pairedStep (c1231000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1237000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1237000 = 95521 :=
  pairedStep (c1234000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1240000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1240000 = 95745 :=
  pairedStep (c1237000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1243000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1243000 = 95953 :=
  pairedStep (c1240000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1246000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1246000 = 96164 :=
  pairedStep (c1243000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1249000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1249000 = 96392 :=
  pairedStep (c1246000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1252000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1252000 = 96603 :=
  pairedStep (c1249000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1255000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1255000 = 96813 :=
  pairedStep (c1252000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1258000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1258000 = 97030 :=
  pairedStep (c1255000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1261000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1261000 = 97256 :=
  pairedStep (c1258000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1264000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1264000 = 97468 :=
  pairedStep (c1261000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1267000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1267000 = 97693 :=
  pairedStep (c1264000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1270000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1270000 = 97900 :=
  pairedStep (c1267000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1273000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1273000 = 98124 :=
  pairedStep (c1270000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1276000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1276000 = 98324 :=
  pairedStep (c1273000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1279000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1279000 = 98531 :=
  pairedStep (c1276000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1282000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1282000 = 98747 :=
  pairedStep (c1279000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1285000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1285000 = 98959 :=
  pairedStep (c1282000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1288000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1288000 = 99186 :=
  pairedStep (c1285000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1291000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1291000 = 99396 :=
  pairedStep (c1288000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1294000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1294000 = 99604 :=
  pairedStep (c1291000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1297000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1297000 = 99810 :=
  pairedStep (c1294000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1300000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1300000 = 100021 :=
  pairedStep (c1297000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1303000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1303000 = 100232 :=
  pairedStep (c1300000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1306000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1306000 = 100444 :=
  pairedStep (c1303000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1309000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1309000 = 100656 :=
  pairedStep (c1306000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1312000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1312000 = 100878 :=
  pairedStep (c1309000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1315000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1315000 = 101077 :=
  pairedStep (c1312000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1318000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1318000 = 101295 :=
  pairedStep (c1315000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1321000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1321000 = 101498 :=
  pairedStep (c1318000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1324000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1324000 = 101733 :=
  pairedStep (c1321000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1327000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1327000 = 101946 :=
  pairedStep (c1324000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1330000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1330000 = 102146 :=
  pairedStep (c1327000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1333000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1333000 = 102360 :=
  pairedStep (c1330000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1336000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1336000 = 102559 :=
  pairedStep (c1333000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1339000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1339000 = 102778 :=
  pairedStep (c1336000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1342000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1342000 = 102996 :=
  pairedStep (c1339000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1342540 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1342540 = 103041 :=
  pairedStep (c1342000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1345000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1345000 = 103213 :=
  pairedStep (c1342540 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1348000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1348000 = 103416 :=
  pairedStep (c1345000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1351000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1351000 = 103619 :=
  pairedStep (c1348000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1354000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1354000 = 103831 :=
  pairedStep (c1351000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1357000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1357000 = 104056 :=
  pairedStep (c1354000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1360000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1360000 = 104258 :=
  pairedStep (c1357000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1363000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1363000 = 104471 :=
  pairedStep (c1360000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1366000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1366000 = 104681 :=
  pairedStep (c1363000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1369000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1369000 = 104898 :=
  pairedStep (c1366000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1372000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1372000 = 105108 :=
  pairedStep (c1369000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1375000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1375000 = 105313 :=
  pairedStep (c1372000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1378000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1378000 = 105535 :=
  pairedStep (c1375000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1381000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1381000 = 105760 :=
  pairedStep (c1378000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1384000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1384000 = 105960 :=
  pairedStep (c1381000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1387000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1387000 = 106180 :=
  pairedStep (c1384000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1388385 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1388385 = 106276 :=
  pairedStep (c1387000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1388392 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1388392 = 106276 :=
  pairedStep (c1388385 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1390000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1390000 = 106385 :=
  pairedStep (c1388392 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1393000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1393000 = 106589 :=
  pairedStep (c1390000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1396000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1396000 = 106809 :=
  pairedStep (c1393000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1399000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1399000 = 107043 :=
  pairedStep (c1396000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1402000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1402000 = 107257 :=
  pairedStep (c1399000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1405000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1405000 = 107460 :=
  pairedStep (c1402000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1408000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1408000 = 107667 :=
  pairedStep (c1405000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1411000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1411000 = 107880 :=
  pairedStep (c1408000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1414000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1414000 = 108096 :=
  pairedStep (c1411000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1417000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1417000 = 108283 :=
  pairedStep (c1414000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1420000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1420000 = 108487 :=
  pairedStep (c1417000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1423000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1423000 = 108692 :=
  pairedStep (c1420000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1426000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1426000 = 108912 :=
  pairedStep (c1423000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1429000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1429000 = 109130 :=
  pairedStep (c1426000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1432000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1432000 = 109349 :=
  pairedStep (c1429000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1435000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1435000 = 109569 :=
  pairedStep (c1432000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1438000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1438000 = 109786 :=
  pairedStep (c1435000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1441000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1441000 = 109995 :=
  pairedStep (c1438000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1444000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1444000 = 110204 :=
  pairedStep (c1441000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1447000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1447000 = 110417 :=
  pairedStep (c1444000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1450000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1450000 = 110630 :=
  pairedStep (c1447000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1453000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1453000 = 110839 :=
  pairedStep (c1450000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1456000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1456000 = 111070 :=
  pairedStep (c1453000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1459000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1459000 = 111268 :=
  pairedStep (c1456000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1462000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1462000 = 111483 :=
  pairedStep (c1459000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1465000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1465000 = 111695 :=
  pairedStep (c1462000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1468000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1468000 = 111913 :=
  pairedStep (c1465000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1471000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1471000 = 112105 :=
  pairedStep (c1468000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1474000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1474000 = 112322 :=
  pairedStep (c1471000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1477000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1477000 = 112524 :=
  pairedStep (c1474000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1480000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1480000 = 112752 :=
  pairedStep (c1477000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1483000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1483000 = 112961 :=
  pairedStep (c1480000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1486000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1486000 = 113166 :=
  pairedStep (c1483000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1489000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1489000 = 113378 :=
  pairedStep (c1486000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1492000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1492000 = 113604 :=
  pairedStep (c1489000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1495000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1495000 = 113824 :=
  pairedStep (c1492000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1498000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1498000 = 114030 :=
  pairedStep (c1495000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1501000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1501000 = 114238 :=
  pairedStep (c1498000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1504000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1504000 = 114450 :=
  pairedStep (c1501000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1507000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1507000 = 114680 :=
  pairedStep (c1504000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1510000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1510000 = 114886 :=
  pairedStep (c1507000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1513000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1513000 = 115097 :=
  pairedStep (c1510000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1516000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1516000 = 115308 :=
  pairedStep (c1513000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1519000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1519000 = 115521 :=
  pairedStep (c1516000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1522000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1522000 = 115722 :=
  pairedStep (c1519000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1525000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1525000 = 115935 :=
  pairedStep (c1522000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1528000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1528000 = 116140 :=
  pairedStep (c1525000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1531000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1531000 = 116345 :=
  pairedStep (c1528000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1534000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1534000 = 116540 :=
  pairedStep (c1531000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1537000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1537000 = 116754 :=
  pairedStep (c1534000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1540000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1540000 = 116965 :=
  pairedStep (c1537000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1543000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1543000 = 117170 :=
  pairedStep (c1540000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1546000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1546000 = 117375 :=
  pairedStep (c1543000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1549000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1549000 = 117596 :=
  pairedStep (c1546000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1552000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1552000 = 117802 :=
  pairedStep (c1549000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1555000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1555000 = 118004 :=
  pairedStep (c1552000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1558000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1558000 = 118227 :=
  pairedStep (c1555000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1561000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1561000 = 118442 :=
  pairedStep (c1558000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1564000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1564000 = 118641 :=
  pairedStep (c1561000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1567000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1567000 = 118857 :=
  pairedStep (c1564000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1570000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1570000 = 119057 :=
  pairedStep (c1567000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1573000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1573000 = 119275 :=
  pairedStep (c1570000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1576000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1576000 = 119483 :=
  pairedStep (c1573000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1579000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1579000 = 119685 :=
  pairedStep (c1576000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1582000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1582000 = 119895 :=
  pairedStep (c1579000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1585000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1585000 = 120105 :=
  pairedStep (c1582000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1588000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1588000 = 120301 :=
  pairedStep (c1585000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1591000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1591000 = 120516 :=
  pairedStep (c1588000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1594000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1594000 = 120709 :=
  pairedStep (c1591000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1597000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1597000 = 120923 :=
  pairedStep (c1594000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1600000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1600000 = 121127 :=
  pairedStep (c1597000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1603000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1603000 = 121355 :=
  pairedStep (c1600000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1606000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1606000 = 121574 :=
  pairedStep (c1603000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1609000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1609000 = 121779 :=
  pairedStep (c1606000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1612000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1612000 = 121991 :=
  pairedStep (c1609000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1615000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1615000 = 122189 :=
  pairedStep (c1612000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1618000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1618000 = 122394 :=
  pairedStep (c1615000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1621000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1621000 = 122609 :=
  pairedStep (c1618000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1624000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1624000 = 122818 :=
  pairedStep (c1621000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1627000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1627000 = 123034 :=
  pairedStep (c1624000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1630000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1630000 = 123250 :=
  pairedStep (c1627000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1633000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1633000 = 123462 :=
  pairedStep (c1630000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1636000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1636000 = 123683 :=
  pairedStep (c1633000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1639000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1639000 = 123875 :=
  pairedStep (c1636000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1642000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1642000 = 124072 :=
  pairedStep (c1639000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1645000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1645000 = 124288 :=
  pairedStep (c1642000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1648000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1648000 = 124500 :=
  pairedStep (c1645000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1651000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1651000 = 124709 :=
  pairedStep (c1648000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1654000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1654000 = 124917 :=
  pairedStep (c1651000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1657000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1657000 = 125141 :=
  pairedStep (c1654000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1660000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1660000 = 125335 :=
  pairedStep (c1657000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1663000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1663000 = 125547 :=
  pairedStep (c1660000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1666000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1666000 = 125744 :=
  pairedStep (c1663000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1669000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1669000 = 125972 :=
  pairedStep (c1666000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1672000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1672000 = 126179 :=
  pairedStep (c1669000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1675000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1675000 = 126392 :=
  pairedStep (c1672000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1678000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1678000 = 126600 :=
  pairedStep (c1675000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1681000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1681000 = 126825 :=
  pairedStep (c1678000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1684000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1684000 = 127014 :=
  pairedStep (c1681000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1687000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1687000 = 127231 :=
  pairedStep (c1684000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1690000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1690000 = 127428 :=
  pairedStep (c1687000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1693000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1693000 = 127641 :=
  pairedStep (c1690000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1696000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1696000 = 127848 :=
  pairedStep (c1693000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1699000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1699000 = 128064 :=
  pairedStep (c1696000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1702000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1702000 = 128290 :=
  pairedStep (c1699000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1705000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1705000 = 128488 :=
  pairedStep (c1702000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1708000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1708000 = 128696 :=
  pairedStep (c1705000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1711000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1711000 = 128908 :=
  pairedStep (c1708000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1714000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1714000 = 129105 :=
  pairedStep (c1711000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1717000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1717000 = 129321 :=
  pairedStep (c1714000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1720000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1720000 = 129522 :=
  pairedStep (c1717000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1723000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1723000 = 129729 :=
  pairedStep (c1720000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1726000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1726000 = 129926 :=
  pairedStep (c1723000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1729000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1729000 = 130142 :=
  pairedStep (c1726000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1732000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1732000 = 130343 :=
  pairedStep (c1729000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1735000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1735000 = 130550 :=
  pairedStep (c1732000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1738000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1738000 = 130749 :=
  pairedStep (c1735000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1741000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1741000 = 130972 :=
  pairedStep (c1738000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1744000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1744000 = 131172 :=
  pairedStep (c1741000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1747000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1747000 = 131385 :=
  pairedStep (c1744000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1750000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1750000 = 131608 :=
  pairedStep (c1747000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1753000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1753000 = 131830 :=
  pairedStep (c1750000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1756000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1756000 = 132032 :=
  pairedStep (c1753000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1759000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1759000 = 132233 :=
  pairedStep (c1756000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1762000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1762000 = 132418 :=
  pairedStep (c1759000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1765000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1765000 = 132625 :=
  pairedStep (c1762000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1768000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1768000 = 132834 :=
  pairedStep (c1765000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1771000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1771000 = 133042 :=
  pairedStep (c1768000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1774000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1774000 = 133252 :=
  pairedStep (c1771000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1777000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1777000 = 133461 :=
  pairedStep (c1774000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1780000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1780000 = 133671 :=
  pairedStep (c1777000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1783000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1783000 = 133888 :=
  pairedStep (c1780000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1786000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1786000 = 134091 :=
  pairedStep (c1783000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1789000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1789000 = 134297 :=
  pairedStep (c1786000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1792000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1792000 = 134505 :=
  pairedStep (c1789000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1795000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1795000 = 134717 :=
  pairedStep (c1792000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1798000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1798000 = 134916 :=
  pairedStep (c1795000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1801000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1801000 = 135147 :=
  pairedStep (c1798000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1804000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1804000 = 135341 :=
  pairedStep (c1801000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1807000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1807000 = 135559 :=
  pairedStep (c1804000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1810000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1810000 = 135776 :=
  pairedStep (c1807000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1813000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1813000 = 135980 :=
  pairedStep (c1810000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1816000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1816000 = 136192 :=
  pairedStep (c1813000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1819000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1819000 = 136383 :=
  pairedStep (c1816000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1822000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1822000 = 136588 :=
  pairedStep (c1819000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1825000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1825000 = 136813 :=
  pairedStep (c1822000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1828000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1828000 = 137024 :=
  pairedStep (c1825000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1831000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1831000 = 137238 :=
  pairedStep (c1828000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1834000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1834000 = 137450 :=
  pairedStep (c1831000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1837000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1837000 = 137644 :=
  pairedStep (c1834000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1840000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1840000 = 137841 :=
  pairedStep (c1837000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1843000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1843000 = 138051 :=
  pairedStep (c1840000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1846000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1846000 = 138259 :=
  pairedStep (c1843000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1849000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1849000 = 138469 :=
  pairedStep (c1846000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1852000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1852000 = 138681 :=
  pairedStep (c1849000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1855000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1855000 = 138896 :=
  pairedStep (c1852000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1858000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1858000 = 139110 :=
  pairedStep (c1855000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1861000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1861000 = 139322 :=
  pairedStep (c1858000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1864000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1864000 = 139530 :=
  pairedStep (c1861000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1867000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1867000 = 139749 :=
  pairedStep (c1864000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1870000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1870000 = 139952 :=
  pairedStep (c1867000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1873000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1873000 = 140159 :=
  pairedStep (c1870000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1876000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1876000 = 140365 :=
  pairedStep (c1873000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1879000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1879000 = 140580 :=
  pairedStep (c1876000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1882000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1882000 = 140788 :=
  pairedStep (c1879000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1885000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1885000 = 140989 :=
  pairedStep (c1882000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1888000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1888000 = 141197 :=
  pairedStep (c1885000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1891000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1891000 = 141411 :=
  pairedStep (c1888000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1894000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1894000 = 141626 :=
  pairedStep (c1891000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1897000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1897000 = 141829 :=
  pairedStep (c1894000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1900000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1900000 = 142029 :=
  pairedStep (c1897000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1903000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1903000 = 142230 :=
  pairedStep (c1900000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1906000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1906000 = 142430 :=
  pairedStep (c1903000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1909000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1909000 = 142645 :=
  pairedStep (c1906000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1912000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1912000 = 142858 :=
  pairedStep (c1909000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1915000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1915000 = 143071 :=
  pairedStep (c1912000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1918000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1918000 = 143290 :=
  pairedStep (c1915000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1921000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1921000 = 143487 :=
  pairedStep (c1918000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1924000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1924000 = 143691 :=
  pairedStep (c1921000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1927000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1927000 = 143905 :=
  pairedStep (c1924000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1930000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1930000 = 144125 :=
  pairedStep (c1927000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1933000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1933000 = 144328 :=
  pairedStep (c1930000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1936000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1936000 = 144528 :=
  pairedStep (c1933000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1939000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1939000 = 144731 :=
  pairedStep (c1936000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1942000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1942000 = 144945 :=
  pairedStep (c1939000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1945000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1945000 = 145158 :=
  pairedStep (c1942000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1948000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1948000 = 145375 :=
  pairedStep (c1945000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1951000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1951000 = 145569 :=
  pairedStep (c1948000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1954000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1954000 = 145777 :=
  pairedStep (c1951000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1957000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1957000 = 145987 :=
  pairedStep (c1954000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1960000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1960000 = 146186 :=
  pairedStep (c1957000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1963000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1963000 = 146399 :=
  pairedStep (c1960000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1966000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1966000 = 146599 :=
  pairedStep (c1963000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1969000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1969000 = 146796 :=
  pairedStep (c1966000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1972000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1972000 = 146983 :=
  pairedStep (c1969000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1975000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1975000 = 147182 :=
  pairedStep (c1972000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1978000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1978000 = 147391 :=
  pairedStep (c1975000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1981000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1981000 = 147608 :=
  pairedStep (c1978000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1984000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1984000 = 147816 :=
  pairedStep (c1981000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1987000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1987000 = 148018 :=
  pairedStep (c1984000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1990000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1990000 = 148219 :=
  pairedStep (c1987000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1993000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1993000 = 148436 :=
  pairedStep (c1990000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1996000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1996000 = 148642 :=
  pairedStep (c1993000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1999000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 1999000 = 148867 :=
  pairedStep (c1996000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2000000 (h : Nat.primeCounting' 1000000 = 78498) : Nat.primeCounting' 2000000 = 148933 :=
  pairedStep (c1999000 h) (by decide)


theorem OMA.solution : OMA.R_oeis_a237612_R1_H1_R1.H2 := by
  intro h
  refine ⟨c2000000 h, ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w 459 2544 301 c3253 (c1167697 h) (by decide)
  · exact w 652 1591 285 c4871 (c1037333 h) (by decide)
  · exact w 688 2018 326 c5167 (c1388385 h) (by decide)
  · exact w 781 1719 321 c5953 (c1342540 h) (by decide)
  · exact w 918 1272 301 c7187 (c1167697 h) (by decide)
  · exact w 978 1246 307 c7703 (c1218589 h) (by decide)
  · exact w 991 1401 326 c7841 (c1388392 h) (by decide)
