import OMAReductions.R_oeis_a237612_R1_H1_R1_H4_R1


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

private theorem c0 : Nat.primeCounting' 0 = 0 := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3000 : Nat.primeCounting' 3000 = 430 :=
  wheelStep (c0) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  wheelStep (c3000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7369 : Nat.primeCounting' 7369 = 937 :=
  pairedStep (c6000) (by decide)

theorem OMA.solution : OMA.R_oeis_a237612_R1_H1_R1_H4_R1.H2 := c7369
