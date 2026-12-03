import OMAReductions.R_oeis_a237612_R1_H1_R1_H1_R1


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
private theorem c2 : Nat.primeCounting' 2 = 0 :=
  pairedStep (c0) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : Nat.primeCounting' 3 = 1 :=
  pairedStep (c2) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : Nat.primeCounting' 8 = 4 :=
  pairedStep (c3) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : Nat.primeCounting' 9 = 4 :=
  pairedStep (c8) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : Nat.primeCounting' 10 = 4 :=
  pairedStep (c9) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : Nat.primeCounting' 11 = 4 :=
  pairedStep (c10) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : Nat.primeCounting' 24 = 9 :=
  pairedStep (c11) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : Nat.primeCounting' 25 = 9 :=
  pairedStep (c24) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : Nat.primeCounting' 26 = 9 :=
  pairedStep (c25) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : Nat.primeCounting' 27 = 9 :=
  pairedStep (c26) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : Nat.primeCounting' 28 = 9 :=
  pairedStep (c27) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : Nat.primeCounting' 29 = 9 :=
  pairedStep (c28) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : Nat.primeCounting' 47 = 14 :=
  pairedStep (c29) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : Nat.primeCounting' 53 = 15 :=
  pairedStep (c47) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : Nat.primeCounting' 54 = 16 :=
  pairedStep (c53) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : Nat.primeCounting' 55 = 16 :=
  pairedStep (c54) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : Nat.primeCounting' 56 = 16 :=
  pairedStep (c55) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : Nat.primeCounting' 57 = 16 :=
  pairedStep (c56) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : Nat.primeCounting' 58 = 16 :=
  pairedStep (c57) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : Nat.primeCounting' 59 = 16 :=
  pairedStep (c58) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : Nat.primeCounting' 98 = 25 :=
  pairedStep (c59) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : Nat.primeCounting' 99 = 25 :=
  pairedStep (c98) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : Nat.primeCounting' 100 = 25 :=
  pairedStep (c99) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : Nat.primeCounting' 101 = 25 :=
  pairedStep (c100) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : Nat.primeCounting' 152 = 36 :=
  pairedStep (c101) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : Nat.primeCounting' 153 = 36 :=
  pairedStep (c152) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c154 : Nat.primeCounting' 154 = 36 :=
  pairedStep (c153) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c155 : Nat.primeCounting' 155 = 36 :=
  pairedStep (c154) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156 : Nat.primeCounting' 156 = 36 :=
  pairedStep (c155) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c157 : Nat.primeCounting' 157 = 36 :=
  pairedStep (c156) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c179 : Nat.primeCounting' 179 = 40 :=
  pairedStep (c157) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c191 : Nat.primeCounting' 191 = 42 :=
  pairedStep (c179) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c228 : Nat.primeCounting' 228 = 49 :=
  pairedStep (c191) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c229 : Nat.primeCounting' 229 = 49 :=
  pairedStep (c228) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c293 : Nat.primeCounting' 293 = 61 :=
  pairedStep (c229) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c311 : Nat.primeCounting' 311 = 63 :=
  pairedStep (c293) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c313 : Nat.primeCounting' 313 = 64 :=
  pairedStep (c311) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c317 : Nat.primeCounting' 317 = 65 :=
  pairedStep (c313) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c353 : Nat.primeCounting' 353 = 70 :=
  pairedStep (c317) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c367 : Nat.primeCounting' 367 = 72 :=
  pairedStep (c353) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c421 : Nat.primeCounting' 421 = 81 :=
  pairedStep (c367) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c439 : Nat.primeCounting' 439 = 84 :=
  pairedStep (c421) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c449 : Nat.primeCounting' 449 = 86 :=
  pairedStep (c439) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c457 : Nat.primeCounting' 457 = 87 :=
  pairedStep (c449) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c461 : Nat.primeCounting' 461 = 88 :=
  pairedStep (c457) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c544 : Nat.primeCounting' 544 = 100 :=
  pairedStep (c461) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c545 : Nat.primeCounting' 545 = 100 :=
  pairedStep (c544) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c546 : Nat.primeCounting' 546 = 100 :=
  pairedStep (c545) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c547 : Nat.primeCounting' 547 = 100 :=
  pairedStep (c546) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c587 : Nat.primeCounting' 587 = 106 :=
  pairedStep (c547) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c661 : Nat.primeCounting' 661 = 120 :=
  pairedStep (c587) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c664 : Nat.primeCounting' 664 = 121 :=
  pairedStep (c661) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c665 : Nat.primeCounting' 665 = 121 :=
  pairedStep (c664) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c666 : Nat.primeCounting' 666 = 121 :=
  pairedStep (c665) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c667 : Nat.primeCounting' 667 = 121 :=
  pairedStep (c666) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c669 : Nat.primeCounting' 669 = 121 :=
  pairedStep (c667) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c670 : Nat.primeCounting' 670 = 121 :=
  pairedStep (c669) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c671 : Nat.primeCounting' 671 = 121 :=
  pairedStep (c670) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c672 : Nat.primeCounting' 672 = 121 :=
  pairedStep (c671) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c673 : Nat.primeCounting' 673 = 121 :=
  pairedStep (c672) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c701 : Nat.primeCounting' 701 = 125 :=
  pairedStep (c673) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c733 : Nat.primeCounting' 733 = 129 :=
  pairedStep (c701) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c743 : Nat.primeCounting' 743 = 131 :=
  pairedStep (c733) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c797 : Nat.primeCounting' 797 = 138 :=
  pairedStep (c743) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c829 : Nat.primeCounting' 829 = 144 :=
  pairedStep (c797) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c839 : Nat.primeCounting' 839 = 145 :=
  pairedStep (c829) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c941 : Nat.primeCounting' 941 = 159 :=
  pairedStep (c839) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c971 : Nat.primeCounting' 971 = 163 :=
  pairedStep (c941) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1011 : Nat.primeCounting' 1011 = 169 :=
  pairedStep (c971) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1013 : Nat.primeCounting' 1013 = 169 :=
  pairedStep (c1011) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1021 : Nat.primeCounting' 1021 = 171 :=
  pairedStep (c1013) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1195 : Nat.primeCounting' 1195 = 196 :=
  pairedStep (c1021) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1196 : Nat.primeCounting' 1196 = 196 :=
  pairedStep (c1195) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1198 : Nat.primeCounting' 1198 = 196 :=
  pairedStep (c1196) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1201 : Nat.primeCounting' 1201 = 196 :=
  pairedStep (c1198) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1303 : Nat.primeCounting' 1303 = 212 :=
  pairedStep (c1201) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1429 : Nat.primeCounting' 1429 = 225 :=
  pairedStep (c1303) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1567 : Nat.primeCounting' 1567 = 246 :=
  pairedStep (c1429) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1621 : Nat.primeCounting' 1621 = 256 :=
  pairedStep (c1567) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1881 : Nat.primeCounting' 1881 = 289 :=
  pairedStep (c1621) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1882 : Nat.primeCounting' 1882 = 289 :=
  pairedStep (c1881) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1885 : Nat.primeCounting' 1885 = 289 :=
  pairedStep (c1882) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1886 : Nat.primeCounting' 1886 = 289 :=
  pairedStep (c1885) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1887 : Nat.primeCounting' 1887 = 289 :=
  pairedStep (c1886) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1889 : Nat.primeCounting' 1889 = 289 :=
  pairedStep (c1887) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2146 : Nat.primeCounting' 2146 = 324 :=
  pairedStep (c1889) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2148 : Nat.primeCounting' 2148 = 324 :=
  pairedStep (c2146) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2149 : Nat.primeCounting' 2149 = 324 :=
  pairedStep (c2148) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2151 : Nat.primeCounting' 2151 = 324 :=
  pairedStep (c2149) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2439 : Nat.primeCounting' 2439 = 361 :=
  pairedStep (c2151) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2441 : Nat.primeCounting' 2441 = 361 :=
  pairedStep (c2439) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2744 : Nat.primeCounting' 2744 = 400 :=
  pairedStep (c2441) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2745 : Nat.primeCounting' 2745 = 400 :=
  pairedStep (c2744) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2746 : Nat.primeCounting' 2746 = 400 :=
  pairedStep (c2745) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2749 : Nat.primeCounting' 2749 = 400 :=
  pairedStep (c2746) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3000 : Nat.primeCounting' 3000 = 430 :=
  pairedStep (c2749) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3088 : Nat.primeCounting' 3088 = 441 :=
  pairedStep (c3000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3089 : Nat.primeCounting' 3089 = 441 :=
  pairedStep (c3088) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3807 : Nat.primeCounting' 3807 = 529 :=
  pairedStep (c3089) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3808 : Nat.primeCounting' 3808 = 529 :=
  pairedStep (c3807) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3811 : Nat.primeCounting' 3811 = 529 :=
  pairedStep (c3808) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3812 : Nat.primeCounting' 3812 = 529 :=
  pairedStep (c3811) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3814 : Nat.primeCounting' 3814 = 529 :=
  pairedStep (c3812) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3817 : Nat.primeCounting' 3817 = 529 :=
  pairedStep (c3814) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3820 : Nat.primeCounting' 3820 = 529 :=
  pairedStep (c3817) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3821 : Nat.primeCounting' 3821 = 529 :=
  pairedStep (c3820) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4213 : Nat.primeCounting' 4213 = 576 :=
  pairedStep (c3821) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4217 : Nat.primeCounting' 4217 = 576 :=
  pairedStep (c4213) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5054 : Nat.primeCounting' 5054 = 676 :=
  pairedStep (c4217) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5057 : Nat.primeCounting' 5057 = 676 :=
  pairedStep (c5054) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5521 : Nat.primeCounting' 5521 = 729 :=
  pairedStep (c5057) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  pairedStep (c5521) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6491 : Nat.primeCounting' 6491 = 841 :=
  pairedStep (c6000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7001 : Nat.primeCounting' 7001 = 900 :=
  pairedStep (c6491) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8166 : Nat.primeCounting' 8166 = 1024 :=
  pairedStep (c7001) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8741 : Nat.primeCounting' 8741 = 1089 :=
  pairedStep (c8166) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9000 : Nat.primeCounting' 9000 = 1117 :=
  pairedStep (c8741) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9934 : Nat.primeCounting' 9934 = 1225 :=
  pairedStep (c9000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9937 : Nat.primeCounting' 9937 = 1225 :=
  pairedStep (c9934) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9941 : Nat.primeCounting' 9941 = 1225 :=
  pairedStep (c9937) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11324 : Nat.primeCounting' 11324 = 1369 :=
  pairedStep (c9941) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11325 : Nat.primeCounting' 11325 = 1369 :=
  pairedStep (c11324) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11328 : Nat.primeCounting' 11328 = 1369 :=
  pairedStep (c11325) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11329 : Nat.primeCounting' 11329 = 1369 :=
  pairedStep (c11328) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12000 : Nat.primeCounting' 12000 = 1438 :=
  pairedStep (c11329) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12053 : Nat.primeCounting' 12053 = 1444 :=
  pairedStep (c12000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12055 : Nat.primeCounting' 12055 = 1444 :=
  pairedStep (c12053) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12057 : Nat.primeCounting' 12057 = 1444 :=
  pairedStep (c12055) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12065 : Nat.primeCounting' 12065 = 1444 :=
  pairedStep (c12057) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12071 : Nat.primeCounting' 12071 = 1444 :=
  pairedStep (c12065) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13501 : Nat.primeCounting' 13501 = 1600 :=
  pairedStep (c12071) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13506 : Nat.primeCounting' 13506 = 1600 :=
  pairedStep (c13501) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13510 : Nat.primeCounting' 13510 = 1600 :=
  pairedStep (c13506) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14330 : Nat.primeCounting' 14330 = 1681 :=
  pairedStep (c13510) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14337 : Nat.primeCounting' 14337 = 1681 :=
  pairedStep (c14330) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14338 : Nat.primeCounting' 14338 = 1681 :=
  pairedStep (c14337) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14339 : Nat.primeCounting' 14339 = 1681 :=
  pairedStep (c14338) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15000 : Nat.primeCounting' 15000 = 1754 :=
  pairedStep (c14339) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16759 : Nat.primeCounting' 16759 = 1936 :=
  pairedStep (c15000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17613 : Nat.primeCounting' 17613 = 2025 :=
  pairedStep (c16759) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17623 : Nat.primeCounting' 17623 = 2025 :=
  pairedStep (c17613) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18000 : Nat.primeCounting' 18000 = 2064 :=
  pairedStep (c17623) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18474 : Nat.primeCounting' 18474 = 2116 :=
  pairedStep (c18000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18481 : Nat.primeCounting' 18481 = 2116 :=
  pairedStep (c18474) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19476 : Nat.primeCounting' 19476 = 2209 :=
  pairedStep (c18481) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20395 : Nat.primeCounting' 20395 = 2304 :=
  pairedStep (c19476) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20399 : Nat.primeCounting' 20399 = 2304 :=
  pairedStep (c20395) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21000 : Nat.primeCounting' 21000 = 2360 :=
  pairedStep (c20399) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22311 : Nat.primeCounting' 22311 = 2500 :=
  pairedStep (c21000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22321 : Nat.primeCounting' 22321 = 2500 :=
  pairedStep (c22311) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22339 : Nat.primeCounting' 22339 = 2500 :=
  pairedStep (c22321) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24000 : Nat.primeCounting' 24000 = 2668 :=
  pairedStep (c22339) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24361 : Nat.primeCounting' 24361 = 2704 :=
  pairedStep (c24000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27000 : Nat.primeCounting' 27000 = 2961 :=
  pairedStep (c24361) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28799 : Nat.primeCounting' 28799 = 3136 :=
  pairedStep (c27000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28801 : Nat.primeCounting' 28801 = 3136 :=
  pairedStep (c28799) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30000 : Nat.primeCounting' 30000 = 3245 :=
  pairedStep (c28801) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30052 : Nat.primeCounting' 30052 = 3249 :=
  pairedStep (c30000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30058 : Nat.primeCounting' 30058 = 3249 :=
  pairedStep (c30052) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30059 : Nat.primeCounting' 30059 = 3249 :=
  pairedStep (c30058) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33000 : Nat.primeCounting' 33000 = 3538 :=
  pairedStep (c30059) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33616 : Nat.primeCounting' 33616 = 3600 :=
  pairedStep (c33000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34870 : Nat.primeCounting' 34870 = 3721 :=
  pairedStep (c33616) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36000 : Nat.primeCounting' 36000 = 3824 :=
  pairedStep (c34870) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39000 : Nat.primeCounting' 39000 = 4107 :=
  wheelStep (c36000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42000 : Nat.primeCounting' 42000 = 4392 :=
  wheelStep (c39000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42947 : Nat.primeCounting' 42947 = 4489 :=
  pairedStep (c42000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42952 : Nat.primeCounting' 42952 = 4489 :=
  pairedStep (c42947) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45000 : Nat.primeCounting' 45000 = 4675 :=
  pairedStep (c42952) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46009 : Nat.primeCounting' 46009 = 4761 :=
  pairedStep (c45000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46021 : Nat.primeCounting' 46021 = 4761 :=
  pairedStep (c46009) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47531 : Nat.primeCounting' 47531 = 4900 :=
  pairedStep (c46021) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48000 : Nat.primeCounting' 48000 = 4946 :=
  pairedStep (c47531) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51000 : Nat.primeCounting' 51000 = 5222 :=
  wheelStep (c48000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54000 : Nat.primeCounting' 54000 = 5500 :=
  wheelStep (c51000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55385 : Nat.primeCounting' 55385 = 5625 :=
  pairedStep (c54000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57000 : Nat.primeCounting' 57000 = 5782 :=
  pairedStep (c55385) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60000 : Nat.primeCounting' 60000 = 6057 :=
  wheelStep (c57000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63000 : Nat.primeCounting' 63000 = 6320 :=
  wheelStep (c60000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66000 : Nat.primeCounting' 66000 = 6591 :=
  wheelStep (c63000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69000 : Nat.primeCounting' 69000 = 6854 :=
  wheelStep (c66000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72000 : Nat.primeCounting' 72000 = 7128 :=
  wheelStep (c69000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75000 : Nat.primeCounting' 75000 = 7393 :=
  wheelStep (c72000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78000 : Nat.primeCounting' 78000 = 7662 :=
  wheelStep (c75000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81000 : Nat.primeCounting' 81000 = 7925 :=
  wheelStep (c78000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84000 : Nat.primeCounting' 84000 = 8190 :=
  wheelStep (c81000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87000 : Nat.primeCounting' 87000 = 8450 :=
  wheelStep (c84000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90000 : Nat.primeCounting' 90000 = 8713 :=
  wheelStep (c87000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93000 : Nat.primeCounting' 93000 = 8984 :=
  wheelStep (c90000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93481 : Nat.primeCounting' 93481 = 9025 :=
  pairedStep (c93000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96000 : Nat.primeCounting' 96000 = 9252 :=
  pairedStep (c93481) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99000 : Nat.primeCounting' 99000 = 9505 :=
  wheelStep (c96000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102000 : Nat.primeCounting' 102000 = 9766 :=
  wheelStep (c99000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105000 : Nat.primeCounting' 105000 = 10024 :=
  wheelStep (c102000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108000 : Nat.primeCounting' 108000 = 10274 :=
  wheelStep (c105000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111000 : Nat.primeCounting' 111000 = 10536 :=
  wheelStep (c108000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114000 : Nat.primeCounting' 114000 = 10789 :=
  wheelStep (c111000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117000 : Nat.primeCounting' 117000 = 11045 :=
  wheelStep (c114000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120000 : Nat.primeCounting' 120000 = 11301 :=
  wheelStep (c117000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123000 : Nat.primeCounting' 123000 = 11563 :=
  wheelStep (c120000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126000 : Nat.primeCounting' 126000 = 11818 :=
  wheelStep (c123000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129000 : Nat.primeCounting' 129000 = 12076 :=
  wheelStep (c126000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132000 : Nat.primeCounting' 132000 = 12327 :=
  wheelStep (c129000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135000 : Nat.primeCounting' 135000 = 12576 :=
  wheelStep (c132000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138000 : Nat.primeCounting' 138000 = 12841 :=
  wheelStep (c135000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141000 : Nat.primeCounting' 141000 = 13097 :=
  wheelStep (c138000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144000 : Nat.primeCounting' 144000 = 13343 :=
  wheelStep (c141000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147000 : Nat.primeCounting' 147000 = 13591 :=
  wheelStep (c144000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150000 : Nat.primeCounting' 150000 = 13848 :=
  wheelStep (c147000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153000 : Nat.primeCounting' 153000 = 14111 :=
  wheelStep (c150000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156000 : Nat.primeCounting' 156000 = 14357 :=
  wheelStep (c153000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156599 : Nat.primeCounting' 156599 = 14400 :=
  pairedStep (c156000) (by decide)

private def eligible (n : ℕ) : Prop := n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) ∧ n ≠ 938

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 25) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 1 1 0 c2 (by decide)
  · intro _; exact wLower 2 1 1 c3 (by decide)
  · intro _; exact wLower 3 3 2 c10 (by decide)
  · intro _; exact wLower 4 2 2 c9 (by decide)
  · intro _; exact wLower 5 2 2 c11 (by decide)
  · intro _; exact wLower 6 4 3 c25 (by decide)
  · intro _; exact wLower 7 1 2 c8 (by decide)
  · intro _; exact wLower 8 1 2 c9 (by decide)
  · intro _; exact wLower 9 1 2 c10 (by decide)
  · intro _; exact wLower 10 1 2 c11 (by decide)
  · intro _; exact wLower 11 5 4 c56 (by decide)
  · intro _; exact wLower 12 2 3 c25 (by decide)
  · intro _; exact wLower 13 2 3 c27 (by decide)
  · intro _; exact wLower 14 2 3 c29 (by decide)
  · intro _; exact w 15 28 9 c47 c421 (by decide)
  · intro _; exact w 16 34 10 c53 c545 (by decide)
  · intro _; exact wLower 17 9 6 c154 (by decide)
  · intro _; exact wLower 18 3 4 c55 (by decide)
  · intro _; exact wLower 19 3 4 c58 (by decide)
  · intro _; exact wLower 20 5 5 c101 (by decide)
  · intro _; exact wLower 21 20 9 c421 (by decide)
  · intro _; exact wLower 22 7 6 c155 (by decide)
  · intro _; exact wLower 23 1 3 c24 (by decide)
  · intro _; exact wLower 24 1 3 c25 (by decide)
  · intro _; exact wLower 25 1 3 c26 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 (n : ℕ) (hl : 26 ≤ n) (hu : n ≤ 50) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 26 1 3 c27 (by decide)
  · intro _; exact wLower 27 1 3 c28 (by decide)
  · intro _; exact wLower 28 1 3 c29 (by decide)
  · intro _; exact wLower 29 2 4 c59 (by decide)
  · intro _; exact wLower 30 14 9 c421 (by decide)
  · intro _; exact wLower 31 5 6 c156 (by decide)
  · intro _; exact wLower 32 17 10 c545 (by decide)
  · intro _; exact wLower 33 3 5 c100 (by decide)
  · intro _; exact wLower 34 16 10 c545 (by decide)
  · intro _; exact wLower 35 12 9 c421 (by decide)
  · intro _; exact wLower 36 23 12 c829 (by decide)
  · intro _; exact wLower 37 18 11 c667 (by decide)
  · intro _; exact wLower 38 4 6 c153 (by decide)
  · intro _; exact wLower 39 4 6 c157 (by decide)
  · intro _; exact wLower 40 30 14 c1201 (by decide)
  · intro _; exact w 41 46 17 c179 c1887 (by decide)
  · intro _; exact wLower 42 10 9 c421 (by decide)
  · intro _; exact w 43 50 18 c191 c2151 (by decide)
  · intro _; exact wLower 44 23 13 c1013 (by decide)
  · intro _; exact wLower 45 36 16 c1621 (by decide)
  · intro _; exact wLower 46 18 12 c829 (by decide)
  · intro _; exact wLower 47 40 17 c1881 (by decide)
  · intro _; exact wLower 48 14 11 c673 (by decide)
  · intro _; exact wLower 49 2 5 c99 (by decide)
  · intro _; exact wLower 50 2 5 c101 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 75) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 51 3 6 c154 (by decide)
  · intro _; exact wLower 52 3 6 c157 (by decide)
  · intro _; exact wLower 53 1 4 c54 (by decide)
  · intro _; exact wLower 54 1 4 c55 (by decide)
  · intro _; exact wLower 55 1 4 c56 (by decide)
  · intro _; exact wLower 56 1 4 c57 (by decide)
  · intro _; exact wLower 57 1 4 c58 (by decide)
  · intro _; exact wLower 58 1 4 c59 (by decide)
  · intro _; exact wLower 59 32 17 c1889 (by decide)
  · intro _; exact wLower 60 7 9 c421 (by decide)
  · intro _; exact wLower 61 11 11 c672 (by decide)
  · intro _; exact w 62 68 24 c293 c4217 (by decide)
  · intro _; exact wLower 63 19 14 c1198 (by decide)
  · intro _; exact w 64 79 26 c311 c5057 (by decide)
  · intro _; exact wLower 65 29 17 c1886 (by decide)
  · intro _; exact w 66 267 45 c317 c17623 (by decide)
  · intro _; exact wLower 67 10 11 c671 (by decide)
  · intro _; exact wLower 68 8 10 c545 (by decide)
  · intro _; exact wLower 69 12 12 c829 (by decide)
  · intro _; exact wLower 70 6 9 c421 (by decide)
  · intro _; exact w 71 115 32 c353 c8166 (by decide)
  · intro _; exact wLower 72 53 23 c3817 (by decide)
  · intro _; exact w 73 185 40 c367 c13506 (by decide)
  · intro _; exact wLower 74 9 11 c667 (by decide)
  · intro _; exact wLower 75 16 14 c1201 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 (n : ℕ) (hl : 76 ≤ n) (hu : n ≤ 100) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 76 2 6 c153 (by decide)
  · intro _; exact wLower 77 2 6 c155 (by decide)
  · intro _; exact wLower 78 2 6 c157 (by decide)
  · intro _; exact wLower 79 64 26 c5057 (by decide)
  · intro _; exact wLower 80 15 14 c1201 (by decide)
  · intro _; exact wLower 81 20 16 c1621 (by decide)
  · intro _; exact wLower 82 23 17 c1887 (by decide)
  · intro _; exact wLower 83 8 11 c665 (by decide)
  · intro _; exact wLower 84 5 9 c421 (by decide)
  · intro _; exact w 85 142 38 c439 c12071 (by decide)
  · intro _; exact wLower 86 25 18 c2151 (by decide)
  · intro _; exact w 87 280 52 c449 c24361 (by decide)
  · intro _; exact w 88 137 38 c457 c12057 (by decide)
  · intro _; exact w 89 161 41 c461 c14330 (by decide)
  · intro _; exact wLower 90 18 16 c1621 (by decide)
  · intro _; exact wLower 91 6 10 c547 (by decide)
  · intro _; exact wLower 92 9 12 c829 (by decide)
  · intro _; exact wLower 93 41 23 c3814 (by decide)
  · intro _; exact wLower 94 20 17 c1881 (by decide)
  · intro _; exact wLower 95 7 11 c666 (by decide)
  · intro _; exact wLower 96 7 11 c673 (by decide)
  · intro _; exact wLower 97 1 5 c98 (by decide)
  · intro _; exact wLower 98 1 5 c99 (by decide)
  · intro _; exact wLower 99 1 5 c100 (by decide)
  · intro _; exact wLower 100 1 5 c101 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 125) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 101 10 13 c1011 (by decide)
  · intro _; exact wLower 102 14 15 c1429 (by decide)
  · intro _; exact wLower 103 37 23 c3812 (by decide)
  · intro _; exact wLower 104 3 8 c313 (by decide)
  · intro _; exact wLower 105 4 9 c421 (by decide)
  · intro _; exact wLower 106 23 19 c2439 (by decide)
  · intro _; exact w 107 134 41 c587 c14339 (by decide)
  · intro _; exact wLower 108 15 16 c1621 (by decide)
  · intro _; exact wLower 109 5 10 c546 (by decide)
  · intro _; exact wLower 110 59 29 c6491 (by decide)
  · intro _; exact wLower 111 6 11 c667 (by decide)
  · intro _; exact wLower 112 6 11 c673 (by decide)
  · intro _; exact wLower 113 19 18 c2148 (by decide)
  · intro _; exact wLower 114 2 7 c229 (by decide)
  · intro _; exact wLower 115 48 27 c5521 (by decide)
  · intro _; exact wLower 116 104 38 c12065 (by decide)
  · intro _; exact wLower 117 36 24 c4213 (by decide)
  · intro _; exact wLower 118 16 17 c1889 (by decide)
  · intro _; exact wLower 119 12 15 c1429 (by decide)
  · intro _; exact wLower 120 10 14 c1201 (by decide)
  · intro _; exact w 121 238 56 c661 c28799 (by decide)
  · intro _; exact wLower 122 20 19 c2441 (by decide)
  · intro _; exact wLower 123 31 23 c3814 (by decide)
  · intro _; exact wLower 124 34 24 c4217 (by decide)
  · intro _; exact wLower 125 56 30 c7001 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 (n : ℕ) (hl : 126 ≤ n) (hu : n ≤ 150) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact w 126 133 44 c701 c16759 (by decide)
  · intro _; exact wLower 127 30 23 c3811 (by decide)
  · intro _; exact wLower 128 112 41 c14337 (by decide)
  · intro _; exact wLower 129 77 35 c9934 (by decide)
  · intro _; exact w 130 354 69 c733 c46021 (by decide)
  · intro _; exact wLower 131 92 38 c12053 (by decide)
  · intro _; exact w 132 140 46 c743 c18481 (by decide)
  · intro _; exact wLower 133 5 11 c666 (by decide)
  · intro _; exact wLower 134 5 11 c671 (by decide)
  · intro _; exact wLower 135 12 16 c1621 (by decide)
  · intro _; exact wLower 136 4 10 c545 (by decide)
  · intro _; exact wLower 137 88 38 c12057 (by decide)
  · intro _; exact wLower 138 6 12 c829 (by decide)
  · intro _; exact w 139 309 67 c797 c42952 (by decide)
  · intro _; exact wLower 140 3 9 c421 (by decide)
  · intro _; exact wLower 141 27 23 c3808 (by decide)
  · intro _; exact wLower 142 70 35 c9941 (by decide)
  · intro _; exact wLower 143 15 18 c2146 (by decide)
  · intro _; exact wLower 144 69 35 c9937 (by decide)
  · intro _; exact wLower 145 13 17 c1886 (by decide)
  · intro _; exact w 146 153 50 c839 c22339 (by decide)
  · intro _; exact wLower 147 21 21 c3088 (by decide)
  · intro _; exact wLower 148 119 45 c17613 (by decide)
  · intro _; exact wLower 149 76 37 c11325 (by decide)
  · intro _; exact wLower 150 8 14 c1201 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 (n : ℕ) (hl : 151 ≤ n) (hu : n ≤ 175) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 151 1 6 c152 (by decide)
  · intro _; exact wLower 152 1 6 c153 (by decide)
  · intro _; exact wLower 153 1 6 c154 (by decide)
  · intro _; exact wLower 154 1 6 c155 (by decide)
  · intro _; exact wLower 155 1 6 c156 (by decide)
  · intro _; exact wLower 156 1 6 c157 (by decide)
  · intro _; exact wLower 157 12 17 c1885 (by decide)
  · intro _; exact wLower 158 32 26 c5057 (by decide)
  · intro _; exact wLower 159 24 23 c3817 (by decide)
  · intro _; exact w 160 180 56 c941 c28801 (by decide)
  · intro _; exact wLower 161 89 41 c14330 (by decide)
  · intro _; exact wLower 162 10 16 c1621 (by decide)
  · intro _; exact wLower 163 31 26 c5054 (by decide)
  · intro _; exact w 164 570 95 c971 c93481 (by decide)
  · intro _; exact wLower 165 13 18 c2146 (by decide)
  · intro _; exact wLower 166 4 11 c665 (by decide)
  · intro _; exact wLower 167 4 11 c669 (by decide)
  · intro _; exact wLower 168 4 11 c673 (by decide)
  · intro _; exact wLower 169 67 37 c11324 (by decide)
  · intro _; exact wLower 170 71 38 c12071 (by decide)
  · intro _; exact wLower 171 7 14 c1198 (by decide)
  · intro _; exact w 172 322 75 c1021 c55385 (by decide)
  · intro _; exact wLower 173 22 23 c3807 (by decide)
  · intro _; exact wLower 174 140 52 c24361 (by decide)
  · intro _; exact wLower 175 40 30 c7001 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 (n : ℕ) (hl : 176 ≤ n) (hu : n ≤ 200) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 176 105 46 c18481 (by decide)
  · intro _; exact wLower 177 64 37 c11329 (by decide)
  · intro _; exact wLower 178 99 45 c17623 (by decide)
  · intro _; exact wLower 179 12 18 c2149 (by decide)
  · intro _; exact wLower 180 9 16 c1621 (by decide)
  · intro _; exact wLower 181 3 10 c544 (by decide)
  · intro _; exact wLower 182 3 10 c547 (by decide)
  · intro _; exact wLower 183 15 20 c2746 (by decide)
  · intro _; exact wLower 184 30 27 c5521 (by decide)
  · intro _; exact wLower 185 73 40 c13506 (by decide)
  · intro _; exact wLower 186 120 50 c22321 (by decide)
  · intro _; exact wLower 187 154 56 c28799 (by decide)
  · intro _; exact wLower 188 10 17 c1881 (by decide)
  · intro _; exact wLower 189 159 57 c30052 (by decide)
  · intro _; exact wLower 190 46 33 c8741 (by decide)
  · intro _; exact wLower 191 20 23 c3821 (by decide)
  · intro _; exact wLower 192 59 37 c11329 (by decide)
  · intro _; exact wLower 193 16 21 c3089 (by decide)
  · intro _; exact wLower 194 115 50 c22311 (by decide)
  · intro _; exact wLower 195 11 18 c2146 (by decide)
  · intro _; exact wLower 196 14 20 c2745 (by decide)
  · intro _; exact wLower 197 177 61 c34870 (by decide)
  · intro _; exact wLower 198 89 45 c17623 (by decide)
  · intro _; exact wLower 199 6 14 c1195 (by decide)
  · intro _; exact wLower 200 6 14 c1201 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 225) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 201 19 23 c3820 (by decide)
  · intro _; exact wLower 202 5 13 c1011 (by decide)
  · intro _; exact wLower 203 91 46 c18474 (by decide)
  · intro _; exact wLower 204 7 15 c1429 (by decide)
  · intro _; exact wLower 205 95 47 c19476 (by decide)
  · intro _; exact wLower 206 99 48 c20395 (by decide)
  · intro _; exact wLower 207 4 12 c829 (by decide)
  · intro _; exact wLower 208 58 38 c12065 (by decide)
  · intro _; exact wLower 209 9 17 c1882 (by decide)
  · intro _; exact wLower 210 2 9 c421 (by decide)
  · intro _; exact wLower 211 13 20 c2744 (by decide)
  · intro _; exact wLower 212 18 23 c3817 (by decide)
  · intro _; exact w 213 216 69 c1303 c46009 (by decide)
  · intro _; exact wLower 214 67 41 c14339 (by decide)
  · intro _; exact wLower 215 10 18 c2151 (by decide)
  · intro _; exact wLower 216 46 35 c9937 (by decide)
  · intro _; exact wLower 217 94 48 c20399 (by decide)
  · intro _; exact wLower 218 197 67 c42947 (by decide)
  · intro _; exact wLower 219 102 50 c22339 (by decide)
  · intro _; exact wLower 220 84 46 c18481 (by decide)
  · intro _; exact wLower 221 3 11 c664 (by decide)
  · intro _; exact wLower 222 3 11 c667 (by decide)
  · intro _; exact wLower 223 3 11 c670 (by decide)
  · intro _; exact wLower 224 3 11 c673 (by decide)
  · intro _; exact wLower 225 60 40 c13501 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 (n : ℕ) (hl : 226 ≤ n) (hu : n ≤ 250) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 226 133 57 c30059 (by decide)
  · intro _; exact wLower 227 1 7 c228 (by decide)
  · intro _; exact wLower 228 1 7 c229 (by decide)
  · intro _; exact wLower 229 12 20 c2749 (by decide)
  · intro _; exact wLower 230 24 27 c5521 (by decide)
  · intro _; exact wLower 231 43 35 c9934 (by decide)
  · intro _; exact wLower 232 52 38 c12065 (by decide)
  · intro _; exact wLower 233 129 57 c30058 (by decide)
  · intro _; exact wLower 234 18 24 c4213 (by decide)
  · intro _; exact wLower 235 8 17 c1881 (by decide)
  · intro _; exact wLower 236 8 17 c1889 (by decide)
  · intro _; exact wLower 237 57 40 c13510 (by decide)
  · intro _; exact wLower 238 6 15 c1429 (by decide)
  · intro _; exact wLower 239 5 14 c1196 (by decide)
  · intro _; exact wLower 240 5 14 c1201 (by decide)
  · intro _; exact wLower 241 47 37 c11328 (by decide)
  · intro _; exact wLower 242 119 56 c28799 (by decide)
  · intro _; exact wLower 243 59 41 c14338 (by decide)
  · intro _; exact wLower 244 10 19 c2441 (by decide)
  · intro _; exact wLower 245 194 70 c47531 (by decide)
  · intro _; exact wLower 246 49 38 c12055 (by decide)
  · intro _; exact w 247 634 120 c1567 c156599 (by decide)
  · intro _; exact wLower 248 17 24 c4217 (by decide)
  · intro _; exact wLower 249 135 60 c33616 (by decide)
  · intro _; exact wLower 250 28 30 c7001 (by decide)

private theorem g0 (n b : ℕ) (hb : 0 ≤ b) (hu : b ≤ 9)
    (hl : 25 * b + 1 ≤ n) (hh : n ≤ 25 * b + 25) :
    eligible n → claim n := by
  interval_cases b
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
  · exact block7 n (by omega) (by omega)
  · exact block8 n (by omega) (by omega)
  · exact block9 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a237612_R1_H1_R1_H1_R1.H1 := by
  intro n hn hmax hm he
  change claim n
  let b := (n - 1) / 25
  let g := b / 10
  have hlo : 25 * b + 1 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ 25 * b + 25 := by dsimp [b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hb₃ : b < 10 := by dsimp [b]; omega
  have hg : g < 1 := by dsimp [g]; omega
  clear_value g b
  interval_cases g
  · exact g0 n b (by omega) (by omega) hlo hhi ⟨hm, he⟩
