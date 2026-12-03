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
private theorem c828 : Nat.primeCounting' 828 = 144 :=
  pairedStep (c0) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c829 : Nat.primeCounting' 829 = 144 :=
  pairedStep (c828) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1621 : Nat.primeCounting' 1621 = 256 :=
  pairedStep (c829) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1881 : Nat.primeCounting' 1881 = 289 :=
  pairedStep (c1621) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1883 : Nat.primeCounting' 1883 = 289 :=
  pairedStep (c1881) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1885 : Nat.primeCounting' 1885 = 289 :=
  pairedStep (c1883) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1887 : Nat.primeCounting' 1887 = 289 :=
  pairedStep (c1885) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1889 : Nat.primeCounting' 1889 = 289 :=
  pairedStep (c1887) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2440 : Nat.primeCounting' 2440 = 361 :=
  pairedStep (c1889) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2743 : Nat.primeCounting' 2743 = 400 :=
  pairedStep (c2440) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2746 : Nat.primeCounting' 2746 = 400 :=
  pairedStep (c2743) (by decide)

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
private theorem c3085 : Nat.primeCounting' 3085 = 441 :=
  pairedStep (c3000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3089 : Nat.primeCounting' 3089 = 441 :=
  pairedStep (c3085) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3805 : Nat.primeCounting' 3805 = 529 :=
  pairedStep (c3089) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3806 : Nat.primeCounting' 3806 = 529 :=
  pairedStep (c3805) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3809 : Nat.primeCounting' 3809 = 529 :=
  pairedStep (c3806) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3811 : Nat.primeCounting' 3811 = 529 :=
  pairedStep (c3809) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3813 : Nat.primeCounting' 3813 = 529 :=
  pairedStep (c3811) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3816 : Nat.primeCounting' 3816 = 529 :=
  pairedStep (c3813) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3817 : Nat.primeCounting' 3817 = 529 :=
  pairedStep (c3816) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3821 : Nat.primeCounting' 3821 = 529 :=
  pairedStep (c3817) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4216 : Nat.primeCounting' 4216 = 576 :=
  pairedStep (c3821) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4639 : Nat.primeCounting' 4639 = 625 :=
  pairedStep (c4216) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5053 : Nat.primeCounting' 5053 = 676 :=
  pairedStep (c4639) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5521 : Nat.primeCounting' 5521 = 729 :=
  pairedStep (c5053) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5897 : Nat.primeCounting' 5897 = 775 :=
  pairedStep (c5521) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  pairedStep (c5897) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6009 : Nat.primeCounting' 6009 = 784 :=
  pairedStep (c6000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6047 : Nat.primeCounting' 6047 = 788 :=
  pairedStep (c6009) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6271 : Nat.primeCounting' 6271 = 815 :=
  pairedStep (c6047) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6481 : Nat.primeCounting' 6481 = 840 :=
  pairedStep (c6271) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6483 : Nat.primeCounting' 6483 = 841 :=
  pairedStep (c6481) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6489 : Nat.primeCounting' 6489 = 841 :=
  pairedStep (c6483) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6490 : Nat.primeCounting' 6490 = 841 :=
  pairedStep (c6489) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6737 : Nat.primeCounting' 6737 = 868 :=
  pairedStep (c6490) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6781 : Nat.primeCounting' 6781 = 872 :=
  pairedStep (c6737) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7001 : Nat.primeCounting' 7001 = 900 :=
  pairedStep (c6781) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7577 : Nat.primeCounting' 7577 = 961 :=
  pairedStep (c7001) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8164 : Nat.primeCounting' 8164 = 1024 :=
  pairedStep (c7577) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8740 : Nat.primeCounting' 8740 = 1089 :=
  pairedStep (c8164) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8741 : Nat.primeCounting' 8741 = 1089 :=
  pairedStep (c8740) (by decide)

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
private theorem c9941 : Nat.primeCounting' 9941 = 1225 :=
  pairedStep (c9934) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11324 : Nat.primeCounting' 11324 = 1369 :=
  pairedStep (c9941) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11326 : Nat.primeCounting' 11326 = 1369 :=
  pairedStep (c11324) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11327 : Nat.primeCounting' 11327 = 1369 :=
  pairedStep (c11326) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12000 : Nat.primeCounting' 12000 = 1438 :=
  pairedStep (c11327) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12055 : Nat.primeCounting' 12055 = 1444 :=
  pairedStep (c12000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12061 : Nat.primeCounting' 12061 = 1444 :=
  pairedStep (c12055) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12065 : Nat.primeCounting' 12065 = 1444 :=
  pairedStep (c12061) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12069 : Nat.primeCounting' 12069 = 1444 :=
  pairedStep (c12065) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12751 : Nat.primeCounting' 12751 = 1521 :=
  pairedStep (c12069) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12753 : Nat.primeCounting' 12753 = 1521 :=
  pairedStep (c12751) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12754 : Nat.primeCounting' 12754 = 1521 :=
  pairedStep (c12753) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12755 : Nat.primeCounting' 12755 = 1521 :=
  pairedStep (c12754) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13501 : Nat.primeCounting' 13501 = 1600 :=
  pairedStep (c12755) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13505 : Nat.primeCounting' 13505 = 1600 :=
  pairedStep (c13501) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13511 : Nat.primeCounting' 13511 = 1600 :=
  pairedStep (c13505) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14329 : Nat.primeCounting' 14329 = 1681 :=
  pairedStep (c13511) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14337 : Nat.primeCounting' 14337 = 1681 :=
  pairedStep (c14329) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14341 : Nat.primeCounting' 14341 = 1681 :=
  pairedStep (c14337) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15000 : Nat.primeCounting' 15000 = 1754 :=
  pairedStep (c14341) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15103 : Nat.primeCounting' 15103 = 1764 :=
  pairedStep (c15000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15106 : Nat.primeCounting' 15106 = 1764 :=
  pairedStep (c15103) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15879 : Nat.primeCounting' 15879 = 1849 :=
  pairedStep (c15106) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15881 : Nat.primeCounting' 15881 = 1849 :=
  pairedStep (c15879) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16759 : Nat.primeCounting' 16759 = 1936 :=
  pairedStep (c15881) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17619 : Nat.primeCounting' 17619 = 2025 :=
  pairedStep (c16759) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17621 : Nat.primeCounting' 17621 = 2025 :=
  pairedStep (c17619) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17623 : Nat.primeCounting' 17623 = 2025 :=
  pairedStep (c17621) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18000 : Nat.primeCounting' 18000 = 2064 :=
  pairedStep (c17623) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18469 : Nat.primeCounting' 18469 = 2116 :=
  pairedStep (c18000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18470 : Nat.primeCounting' 18470 = 2116 :=
  pairedStep (c18469) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18481 : Nat.primeCounting' 18481 = 2116 :=
  pairedStep (c18470) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19476 : Nat.primeCounting' 19476 = 2209 :=
  pairedStep (c18481) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21000 : Nat.primeCounting' 21000 = 2360 :=
  pairedStep (c19476) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22309 : Nat.primeCounting' 22309 = 2500 :=
  pairedStep (c21000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22311 : Nat.primeCounting' 22311 = 2500 :=
  pairedStep (c22309) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22321 : Nat.primeCounting' 22321 = 2500 :=
  pairedStep (c22311) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22326 : Nat.primeCounting' 22326 = 2500 :=
  pairedStep (c22321) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22335 : Nat.primeCounting' 22335 = 2500 :=
  pairedStep (c22326) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23329 : Nat.primeCounting' 23329 = 2601 :=
  pairedStep (c22335) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24000 : Nat.primeCounting' 24000 = 2668 :=
  pairedStep (c23329) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24361 : Nat.primeCounting' 24361 = 2704 :=
  pairedStep (c24000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24363 : Nat.primeCounting' 24363 = 2704 :=
  pairedStep (c24361) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24367 : Nat.primeCounting' 24367 = 2704 :=
  pairedStep (c24363) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25471 : Nat.primeCounting' 25471 = 2809 :=
  pairedStep (c24367) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26581 : Nat.primeCounting' 26581 = 2916 :=
  pairedStep (c25471) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26589 : Nat.primeCounting' 26589 = 2916 :=
  pairedStep (c26581) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27000 : Nat.primeCounting' 27000 = 2961 :=
  pairedStep (c26589) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28798 : Nat.primeCounting' 28798 = 3136 :=
  pairedStep (c27000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28799 : Nat.primeCounting' 28799 = 3136 :=
  pairedStep (c28798) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28800 : Nat.primeCounting' 28800 = 3136 :=
  pairedStep (c28799) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28801 : Nat.primeCounting' 28801 = 3136 :=
  pairedStep (c28800) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28805 : Nat.primeCounting' 28805 = 3136 :=
  pairedStep (c28801) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28806 : Nat.primeCounting' 28806 = 3136 :=
  pairedStep (c28805) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30000 : Nat.primeCounting' 30000 = 3245 :=
  pairedStep (c28806) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30049 : Nat.primeCounting' 30049 = 3249 :=
  pairedStep (c30000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30057 : Nat.primeCounting' 30057 = 3249 :=
  pairedStep (c30049) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30059 : Nat.primeCounting' 30059 = 3249 :=
  pairedStep (c30057) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32437 : Nat.primeCounting' 32437 = 3481 :=
  pairedStep (c30059) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32440 : Nat.primeCounting' 32440 = 3481 :=
  pairedStep (c32437) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33000 : Nat.primeCounting' 33000 = 3538 :=
  pairedStep (c32440) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34861 : Nat.primeCounting' 34861 = 3721 :=
  pairedStep (c33000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34867 : Nat.primeCounting' 34867 = 3721 :=
  pairedStep (c34861) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36000 : Nat.primeCounting' 36000 = 3824 :=
  pairedStep (c34867) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36226 : Nat.primeCounting' 36226 = 3844 :=
  pairedStep (c36000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37507 : Nat.primeCounting' 37507 = 3969 :=
  pairedStep (c36226) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38884 : Nat.primeCounting' 38884 = 4096 :=
  pairedStep (c37507) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39000 : Nat.primeCounting' 39000 = 4107 :=
  pairedStep (c38884) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40233 : Nat.primeCounting' 40233 = 4225 :=
  pairedStep (c39000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40237 : Nat.primeCounting' 40237 = 4225 :=
  pairedStep (c40233) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42000 : Nat.primeCounting' 42000 = 4392 :=
  pairedStep (c40237) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42945 : Nat.primeCounting' 42945 = 4489 :=
  pairedStep (c42000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42953 : Nat.primeCounting' 42953 = 4489 :=
  pairedStep (c42945) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44501 : Nat.primeCounting' 44501 = 4624 :=
  pairedStep (c42953) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45000 : Nat.primeCounting' 45000 = 4675 :=
  pairedStep (c44501) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45995 : Nat.primeCounting' 45995 = 4761 :=
  pairedStep (c45000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46000 : Nat.primeCounting' 46000 = 4761 :=
  pairedStep (c45995) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46003 : Nat.primeCounting' 46003 = 4761 :=
  pairedStep (c46000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46005 : Nat.primeCounting' 46005 = 4761 :=
  pairedStep (c46003) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46009 : Nat.primeCounting' 46009 = 4761 :=
  pairedStep (c46005) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46021 : Nat.primeCounting' 46021 = 4761 :=
  pairedStep (c46009) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47533 : Nat.primeCounting' 47533 = 4900 :=
  pairedStep (c46021) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48000 : Nat.primeCounting' 48000 = 4946 :=
  pairedStep (c47533) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50545 : Nat.primeCounting' 50545 = 5184 :=
  pairedStep (c48000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50546 : Nat.primeCounting' 50546 = 5184 :=
  pairedStep (c50545) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51000 : Nat.primeCounting' 51000 = 5222 :=
  pairedStep (c50546) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52127 : Nat.primeCounting' 52127 = 5329 :=
  pairedStep (c51000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53735 : Nat.primeCounting' 53735 = 5476 :=
  pairedStep (c52127) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53736 : Nat.primeCounting' 53736 = 5476 :=
  pairedStep (c53735) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53740 : Nat.primeCounting' 53740 = 5476 :=
  pairedStep (c53736) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53748 : Nat.primeCounting' 53748 = 5476 :=
  pairedStep (c53740) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53755 : Nat.primeCounting' 53755 = 5476 :=
  pairedStep (c53748) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54000 : Nat.primeCounting' 54000 = 5500 :=
  pairedStep (c53755) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55385 : Nat.primeCounting' 55385 = 5625 :=
  pairedStep (c54000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55389 : Nat.primeCounting' 55389 = 5625 :=
  pairedStep (c55385) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56953 : Nat.primeCounting' 56953 = 5776 :=
  pairedStep (c55389) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56957 : Nat.primeCounting' 56957 = 5776 :=
  pairedStep (c56953) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57000 : Nat.primeCounting' 57000 = 5782 :=
  pairedStep (c56957) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58591 : Nat.primeCounting' 58591 = 5929 :=
  pairedStep (c57000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60000 : Nat.primeCounting' 60000 = 6057 :=
  pairedStep (c58591) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60292 : Nat.primeCounting' 60292 = 6084 :=
  pairedStep (c60000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62085 : Nat.primeCounting' 62085 = 6241 :=
  pairedStep (c60292) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62091 : Nat.primeCounting' 62091 = 6241 :=
  pairedStep (c62085) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62093 : Nat.primeCounting' 62093 = 6241 :=
  pairedStep (c62091) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63000 : Nat.primeCounting' 63000 = 6320 :=
  pairedStep (c62093) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63823 : Nat.primeCounting' 63823 = 6400 :=
  pairedStep (c63000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65689 : Nat.primeCounting' 65689 = 6561 :=
  pairedStep (c63823) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66000 : Nat.primeCounting' 66000 = 6591 :=
  pairedStep (c65689) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69000 : Nat.primeCounting' 69000 = 6854 :=
  wheelStep (c66000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71281 : Nat.primeCounting' 71281 = 7056 :=
  pairedStep (c69000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72000 : Nat.primeCounting' 72000 = 7128 :=
  pairedStep (c71281) (by decide)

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
private theorem c82901 : Nat.primeCounting' 82901 = 8100 :=
  pairedStep (c81000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84000 : Nat.primeCounting' 84000 = 8190 :=
  pairedStep (c82901) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87000 : Nat.primeCounting' 87000 = 8450 :=
  wheelStep (c84000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87153 : Nat.primeCounting' 87153 = 8464 :=
  pairedStep (c87000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87164 : Nat.primeCounting' 87164 = 8464 :=
  pairedStep (c87153) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90000 : Nat.primeCounting' 90000 = 8713 :=
  pairedStep (c87164) (by decide)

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
private theorem c97883 : Nat.primeCounting' 97883 = 9409 :=
  pairedStep (c96000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99000 : Nat.primeCounting' 99000 = 9505 :=
  pairedStep (c97883) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102000 : Nat.primeCounting' 102000 = 9766 :=
  wheelStep (c99000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102337 : Nat.primeCounting' 102337 = 9801 :=
  pairedStep (c102000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104743 : Nat.primeCounting' 104743 = 10000 :=
  pairedStep (c102337) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105000 : Nat.primeCounting' 105000 = 10024 :=
  pairedStep (c104743) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108000 : Nat.primeCounting' 108000 = 10274 :=
  wheelStep (c105000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109447 : Nat.primeCounting' 109447 = 10404 :=
  pairedStep (c108000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109451 : Nat.primeCounting' 109451 = 10404 :=
  pairedStep (c109447) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111000 : Nat.primeCounting' 111000 = 10536 :=
  pairedStep (c109451) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111865 : Nat.primeCounting' 111865 = 10609 :=
  pairedStep (c111000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114000 : Nat.primeCounting' 114000 = 10789 :=
  pairedStep (c111865) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114305 : Nat.primeCounting' 114305 = 10816 :=
  pairedStep (c114000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117000 : Nat.primeCounting' 117000 = 11045 :=
  pairedStep (c114305) (by decide)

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
private theorem c126721 : Nat.primeCounting' 126721 = 11881 :=
  pairedStep (c126000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126726 : Nat.primeCounting' 126726 = 11881 :=
  pairedStep (c126721) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129000 : Nat.primeCounting' 129000 = 12076 :=
  pairedStep (c126726) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129286 : Nat.primeCounting' 129286 = 12100 :=
  pairedStep (c129000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131931 : Nat.primeCounting' 131931 = 12321 :=
  pairedStep (c129286) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131932 : Nat.primeCounting' 131932 = 12321 :=
  pairedStep (c131931) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132000 : Nat.primeCounting' 132000 = 12327 :=
  pairedStep (c131932) (by decide)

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
private theorem c139871 : Nat.primeCounting' 139871 = 12996 :=
  pairedStep (c138000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141000 : Nat.primeCounting' 141000 = 13097 :=
  pairedStep (c139871) (by decide)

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
private theorem c153613 : Nat.primeCounting' 153613 = 14161 :=
  pairedStep (c153000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153622 : Nat.primeCounting' 153622 = 14161 :=
  pairedStep (c153613) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c156000 : Nat.primeCounting' 156000 = 14357 :=
  pairedStep (c153622) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159000 : Nat.primeCounting' 159000 = 14598 :=
  wheelStep (c156000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c159527 : Nat.primeCounting' 159527 = 14641 :=
  pairedStep (c159000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162000 : Nat.primeCounting' 162000 = 14852 :=
  pairedStep (c159527) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c162496 : Nat.primeCounting' 162496 = 14884 :=
  pairedStep (c162000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c165000 : Nat.primeCounting' 165000 = 15093 :=
  pairedStep (c162496) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c168000 : Nat.primeCounting' 168000 = 15337 :=
  wheelStep (c165000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c171000 : Nat.primeCounting' 171000 = 15584 :=
  wheelStep (c168000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c174000 : Nat.primeCounting' 174000 = 15833 :=
  wheelStep (c171000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177000 : Nat.primeCounting' 177000 = 16086 :=
  wheelStep (c174000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c177601 : Nat.primeCounting' 177601 = 16129 :=
  pairedStep (c177000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180000 : Nat.primeCounting' 180000 = 16342 :=
  pairedStep (c177601) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c180505 : Nat.primeCounting' 180505 = 16384 :=
  pairedStep (c180000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c183000 : Nat.primeCounting' 183000 = 16583 :=
  pairedStep (c180505) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c186000 : Nat.primeCounting' 186000 = 16836 :=
  wheelStep (c183000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189000 : Nat.primeCounting' 189000 = 17082 :=
  wheelStep (c186000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c189925 : Nat.primeCounting' 189925 = 17161 :=
  pairedStep (c189000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c192000 : Nat.primeCounting' 192000 = 17326 :=
  pairedStep (c189925) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193113 : Nat.primeCounting' 193113 = 17424 :=
  pairedStep (c192000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193117 : Nat.primeCounting' 193117 = 17424 :=
  pairedStep (c193113) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193119 : Nat.primeCounting' 193119 = 17424 :=
  pairedStep (c193117) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c193132 : Nat.primeCounting' 193132 = 17424 :=
  pairedStep (c193119) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c195000 : Nat.primeCounting' 195000 = 17573 :=
  pairedStep (c193132) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c198000 : Nat.primeCounting' 198000 = 17821 :=
  wheelStep (c195000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c199676 : Nat.primeCounting' 199676 = 17956 :=
  pairedStep (c198000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c201000 : Nat.primeCounting' 201000 = 18061 :=
  pairedStep (c199676) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c204000 : Nat.primeCounting' 204000 = 18304 :=
  wheelStep (c201000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206305 : Nat.primeCounting' 206305 = 18496 :=
  pairedStep (c204000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206311 : Nat.primeCounting' 206311 = 18496 :=
  pairedStep (c206305) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206323 : Nat.primeCounting' 206323 = 18496 :=
  pairedStep (c206311) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206326 : Nat.primeCounting' 206326 = 18496 :=
  pairedStep (c206323) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206331 : Nat.primeCounting' 206331 = 18496 :=
  pairedStep (c206326) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206337 : Nat.primeCounting' 206337 = 18496 :=
  pairedStep (c206331) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c206341 : Nat.primeCounting' 206341 = 18496 :=
  pairedStep (c206337) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c207000 : Nat.primeCounting' 207000 = 18547 :=
  pairedStep (c206341) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c210000 : Nat.primeCounting' 210000 = 18807 :=
  wheelStep (c207000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c212983 : Nat.primeCounting' 212983 = 19044 :=
  pairedStep (c210000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c213000 : Nat.primeCounting' 213000 = 19046 :=
  pairedStep (c212983) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c216000 : Nat.primeCounting' 216000 = 19287 :=
  wheelStep (c213000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c219000 : Nat.primeCounting' 219000 = 19527 :=
  wheelStep (c216000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c222000 : Nat.primeCounting' 222000 = 19776 :=
  wheelStep (c219000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c223267 : Nat.primeCounting' 223267 = 19881 :=
  pairedStep (c222000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c225000 : Nat.primeCounting' 225000 = 20020 :=
  pairedStep (c223267) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c226783 : Nat.primeCounting' 226783 = 20164 :=
  pairedStep (c225000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c228000 : Nat.primeCounting' 228000 = 20260 :=
  pairedStep (c226783) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c230125 : Nat.primeCounting' 230125 = 20449 :=
  pairedStep (c228000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c230137 : Nat.primeCounting' 230137 = 20449 :=
  pairedStep (c230125) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c231000 : Nat.primeCounting' 231000 = 20521 :=
  pairedStep (c230137) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c234000 : Nat.primeCounting' 234000 = 20746 :=
  wheelStep (c231000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c237000 : Nat.primeCounting' 237000 = 20982 :=
  wheelStep (c234000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c237615 : Nat.primeCounting' 237615 = 21025 :=
  pairedStep (c237000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c240000 : Nat.primeCounting' 240000 = 21221 :=
  pairedStep (c237615) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c243000 : Nat.primeCounting' 243000 = 21468 :=
  wheelStep (c240000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c246000 : Nat.primeCounting' 246000 = 21713 :=
  wheelStep (c243000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c249000 : Nat.primeCounting' 249000 = 21964 :=
  wheelStep (c246000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c252000 : Nat.primeCounting' 252000 = 22203 :=
  wheelStep (c249000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c255000 : Nat.primeCounting' 255000 = 22438 :=
  wheelStep (c252000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c255711 : Nat.primeCounting' 255711 = 22500 :=
  pairedStep (c255000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c258000 : Nat.primeCounting' 258000 = 22675 :=
  pairedStep (c255711) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259551 : Nat.primeCounting' 259551 = 22801 :=
  pairedStep (c258000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259556 : Nat.primeCounting' 259556 = 22801 :=
  pairedStep (c259551) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c259561 : Nat.primeCounting' 259561 = 22801 :=
  pairedStep (c259556) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c261000 : Nat.primeCounting' 261000 = 22914 :=
  pairedStep (c259561) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c264000 : Nat.primeCounting' 264000 = 23150 :=
  wheelStep (c261000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c267000 : Nat.primeCounting' 267000 = 23395 :=
  wheelStep (c264000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c270000 : Nat.primeCounting' 270000 = 23642 :=
  wheelStep (c267000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c273000 : Nat.primeCounting' 273000 = 23887 :=
  wheelStep (c270000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c274849 : Nat.primeCounting' 274849 = 24025 :=
  pairedStep (c273000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c276000 : Nat.primeCounting' 276000 = 24121 :=
  pairedStep (c274849) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c279000 : Nat.primeCounting' 279000 = 24359 :=
  wheelStep (c276000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c282000 : Nat.primeCounting' 282000 = 24604 :=
  wheelStep (c279000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c285000 : Nat.primeCounting' 285000 = 24843 :=
  wheelStep (c282000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c288000 : Nat.primeCounting' 288000 = 25062 :=
  wheelStep (c285000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c291000 : Nat.primeCounting' 291000 = 25308 :=
  wheelStep (c288000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c294000 : Nat.primeCounting' 294000 = 25531 :=
  wheelStep (c291000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c294820 : Nat.primeCounting' 294820 = 25600 :=
  pairedStep (c294000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c297000 : Nat.primeCounting' 297000 = 25773 :=
  pairedStep (c294820) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c299019 : Nat.primeCounting' 299019 = 25921 :=
  pairedStep (c297000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c300000 : Nat.primeCounting' 300000 = 25997 :=
  pairedStep (c299019) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c303000 : Nat.primeCounting' 303000 = 26237 :=
  wheelStep (c300000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c306000 : Nat.primeCounting' 306000 = 26489 :=
  wheelStep (c303000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c306951 : Nat.primeCounting' 306951 = 26569 :=
  pairedStep (c306000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c309000 : Nat.primeCounting' 309000 = 26720 :=
  pairedStep (c306951) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c311249 : Nat.primeCounting' 311249 = 26896 :=
  pairedStep (c309000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c311261 : Nat.primeCounting' 311261 = 26896 :=
  pairedStep (c311249) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c311273 : Nat.primeCounting' 311273 = 26896 :=
  pairedStep (c311261) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c312000 : Nat.primeCounting' 312000 = 26948 :=
  pairedStep (c311273) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c315000 : Nat.primeCounting' 315000 = 27196 :=
  wheelStep (c312000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c318000 : Nat.primeCounting' 318000 = 27441 :=
  wheelStep (c315000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c319397 : Nat.primeCounting' 319397 = 27556 :=
  pairedStep (c318000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c321000 : Nat.primeCounting' 321000 = 27687 :=
  pairedStep (c319397) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c323569 : Nat.primeCounting' 323569 = 27889 :=
  pairedStep (c321000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c324000 : Nat.primeCounting' 324000 = 27919 :=
  pairedStep (c323569) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c327000 : Nat.primeCounting' 327000 = 28164 :=
  wheelStep (c324000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c330000 : Nat.primeCounting' 330000 = 28404 :=
  wheelStep (c327000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c333000 : Nat.primeCounting' 333000 = 28638 :=
  wheelStep (c330000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c336000 : Nat.primeCounting' 336000 = 28873 :=
  wheelStep (c333000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c336327 : Nat.primeCounting' 336327 = 28900 :=
  pairedStep (c336000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c336351 : Nat.primeCounting' 336351 = 28900 :=
  pairedStep (c336327) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c339000 : Nat.primeCounting' 339000 = 29114 :=
  pairedStep (c336351) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c340726 : Nat.primeCounting' 340726 = 29241 :=
  pairedStep (c339000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c340737 : Nat.primeCounting' 340737 = 29241 :=
  pairedStep (c340726) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c342000 : Nat.primeCounting' 342000 = 29343 :=
  pairedStep (c340737) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c345000 : Nat.primeCounting' 345000 = 29580 :=
  wheelStep (c342000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c348000 : Nat.primeCounting' 348000 = 29818 :=
  wheelStep (c345000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c351000 : Nat.primeCounting' 351000 = 30051 :=
  wheelStep (c348000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c353809 : Nat.primeCounting' 353809 = 30276 :=
  pairedStep (c351000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c354000 : Nat.primeCounting' 354000 = 30290 :=
  pairedStep (c353809) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c357000 : Nat.primeCounting' 357000 = 30523 :=
  wheelStep (c354000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c360000 : Nat.primeCounting' 360000 = 30757 :=
  wheelStep (c357000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c362969 : Nat.primeCounting' 362969 = 30976 :=
  pairedStep (c360000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c363000 : Nat.primeCounting' 363000 = 30980 :=
  pairedStep (c362969) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c366000 : Nat.primeCounting' 366000 = 31218 :=
  wheelStep (c363000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c367285 : Nat.primeCounting' 367285 = 31329 :=
  pairedStep (c366000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c367298 : Nat.primeCounting' 367298 = 31329 :=
  pairedStep (c367285) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c367303 : Nat.primeCounting' 367303 = 31329 :=
  pairedStep (c367298) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c369000 : Nat.primeCounting' 369000 = 31454 :=
  pairedStep (c367303) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c372000 : Nat.primeCounting' 372000 = 31668 :=
  wheelStep (c369000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c372241 : Nat.primeCounting' 372241 = 31684 :=
  pairedStep (c372000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c375000 : Nat.primeCounting' 375000 = 31904 :=
  pairedStep (c372241) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c378000 : Nat.primeCounting' 378000 = 32140 :=
  wheelStep (c375000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c381000 : Nat.primeCounting' 381000 = 32372 :=
  wheelStep (c378000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c384000 : Nat.primeCounting' 384000 = 32603 :=
  wheelStep (c381000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c387000 : Nat.primeCounting' 387000 = 32839 :=
  wheelStep (c384000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c390000 : Nat.primeCounting' 390000 = 33067 :=
  wheelStep (c387000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c390712 : Nat.primeCounting' 390712 = 33124 :=
  pairedStep (c390000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c390721 : Nat.primeCounting' 390721 = 33124 :=
  pairedStep (c390712) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c393000 : Nat.primeCounting' 393000 = 33313 :=
  pairedStep (c390721) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c396000 : Nat.primeCounting' 396000 = 33547 :=
  wheelStep (c393000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c399000 : Nat.primeCounting' 399000 = 33779 :=
  wheelStep (c396000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c399951 : Nat.primeCounting' 399951 = 33856 :=
  pairedStep (c399000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c402000 : Nat.primeCounting' 402000 = 34001 :=
  pairedStep (c399951) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c405000 : Nat.primeCounting' 405000 = 34222 :=
  wheelStep (c402000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c408000 : Nat.primeCounting' 408000 = 34453 :=
  wheelStep (c405000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c409830 : Nat.primeCounting' 409830 = 34596 :=
  wheelStep (c408000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c411000 : Nat.primeCounting' 411000 = 34687 :=
  wheelStep (c409830) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c414000 : Nat.primeCounting' 414000 = 34911 :=
  wheelStep (c411000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c417000 : Nat.primeCounting' 417000 = 35148 :=
  wheelStep (c414000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c419441 : Nat.primeCounting' 419441 = 35344 :=
  pairedStep (c417000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c420000 : Nat.primeCounting' 420000 = 35390 :=
  pairedStep (c419441) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c423000 : Nat.primeCounting' 423000 = 35615 :=
  wheelStep (c420000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c426000 : Nat.primeCounting' 426000 = 35853 :=
  wheelStep (c423000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c429000 : Nat.primeCounting' 429000 = 36073 :=
  wheelStep (c426000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c432000 : Nat.primeCounting' 432000 = 36317 :=
  wheelStep (c429000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c435000 : Nat.primeCounting' 435000 = 36566 :=
  wheelStep (c432000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c438000 : Nat.primeCounting' 438000 = 36791 :=
  wheelStep (c435000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c441000 : Nat.primeCounting' 441000 = 37020 :=
  wheelStep (c438000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c444000 : Nat.primeCounting' 444000 = 37265 :=
  wheelStep (c441000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c447000 : Nat.primeCounting' 447000 = 37483 :=
  wheelStep (c444000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c450000 : Nat.primeCounting' 450000 = 37706 :=
  wheelStep (c447000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c453000 : Nat.primeCounting' 453000 = 37937 :=
  wheelStep (c450000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c456000 : Nat.primeCounting' 456000 = 38165 :=
  wheelStep (c453000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c459000 : Nat.primeCounting' 459000 = 38390 :=
  wheelStep (c456000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c462000 : Nat.primeCounting' 462000 = 38604 :=
  wheelStep (c459000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c464687 : Nat.primeCounting' 464687 = 38809 :=
  pairedStep (c462000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c465000 : Nat.primeCounting' 465000 = 38840 :=
  pairedStep (c464687) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c468000 : Nat.primeCounting' 468000 = 39066 :=
  wheelStep (c465000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c469757 : Nat.primeCounting' 469757 = 39204 :=
  pairedStep (c468000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c471000 : Nat.primeCounting' 471000 = 39310 :=
  pairedStep (c469757) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c474000 : Nat.primeCounting' 474000 = 39539 :=
  wheelStep (c471000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c477000 : Nat.primeCounting' 477000 = 39780 :=
  wheelStep (c474000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c479921 : Nat.primeCounting' 479921 = 40000 :=
  pairedStep (c477000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c480000 : Nat.primeCounting' 480000 = 40005 :=
  pairedStep (c479921) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c483000 : Nat.primeCounting' 483000 = 40242 :=
  wheelStep (c480000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c485266 : Nat.primeCounting' 485266 = 40401 :=
  pairedStep (c483000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c485299 : Nat.primeCounting' 485299 = 40401 :=
  pairedStep (c485266) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c485305 : Nat.primeCounting' 485305 = 40401 :=
  pairedStep (c485299) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c486000 : Nat.primeCounting' 486000 = 40445 :=
  pairedStep (c485305) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c489000 : Nat.primeCounting' 489000 = 40688 :=
  wheelStep (c486000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c490510 : Nat.primeCounting' 490510 = 40804 :=
  pairedStep (c489000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c492000 : Nat.primeCounting' 492000 = 40920 :=
  pairedStep (c490510) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c495000 : Nat.primeCounting' 495000 = 41149 :=
  wheelStep (c492000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c498000 : Nat.primeCounting' 498000 = 41385 :=
  wheelStep (c495000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c501000 : Nat.primeCounting' 501000 = 41617 :=
  wheelStep (c498000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c504000 : Nat.primeCounting' 504000 = 41834 :=
  wheelStep (c501000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c507000 : Nat.primeCounting' 507000 = 42069 :=
  wheelStep (c504000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c510000 : Nat.primeCounting' 510000 = 42291 :=
  wheelStep (c507000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c511876 : Nat.primeCounting' 511876 = 42436 :=
  pairedStep (c510000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c513000 : Nat.primeCounting' 513000 = 42515 :=
  pairedStep (c511876) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c516000 : Nat.primeCounting' 516000 = 42739 :=
  wheelStep (c513000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c517281 : Nat.primeCounting' 517281 = 42849 :=
  pairedStep (c516000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c519000 : Nat.primeCounting' 519000 = 42983 :=
  pairedStep (c517281) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c522000 : Nat.primeCounting' 522000 = 43217 :=
  wheelStep (c519000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c525000 : Nat.primeCounting' 525000 = 43442 :=
  wheelStep (c522000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c528000 : Nat.primeCounting' 528000 = 43677 :=
  wheelStep (c525000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c528049 : Nat.primeCounting' 528049 = 43681 :=
  pairedStep (c528000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c531000 : Nat.primeCounting' 531000 = 43905 :=
  pairedStep (c528049) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c534000 : Nat.primeCounting' 534000 = 44126 :=
  wheelStep (c531000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c537000 : Nat.primeCounting' 537000 = 44356 :=
  wheelStep (c534000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c539239 : Nat.primeCounting' 539239 = 44521 :=
  pairedStep (c537000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c540000 : Nat.primeCounting' 540000 = 44572 :=
  pairedStep (c539239) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c543000 : Nat.primeCounting' 543000 = 44800 :=
  wheelStep (c540000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c546000 : Nat.primeCounting' 546000 = 45018 :=
  wheelStep (c543000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c549000 : Nat.primeCounting' 549000 = 45244 :=
  wheelStep (c546000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c552000 : Nat.primeCounting' 552000 = 45476 :=
  wheelStep (c549000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c555000 : Nat.primeCounting' 555000 = 45704 :=
  wheelStep (c552000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c558000 : Nat.primeCounting' 558000 = 45921 :=
  wheelStep (c555000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c561000 : Nat.primeCounting' 561000 = 46158 :=
  wheelStep (c558000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c562108 : Nat.primeCounting' 562108 = 46225 :=
  pairedStep (c561000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c562117 : Nat.primeCounting' 562117 = 46225 :=
  pairedStep (c562108) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c564000 : Nat.primeCounting' 564000 = 46369 :=
  pairedStep (c562117) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c567000 : Nat.primeCounting' 567000 = 46596 :=
  wheelStep (c564000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c570000 : Nat.primeCounting' 570000 = 46819 :=
  wheelStep (c567000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c573000 : Nat.primeCounting' 573000 = 47061 :=
  wheelStep (c570000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c576000 : Nat.primeCounting' 576000 = 47280 :=
  wheelStep (c573000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c579000 : Nat.primeCounting' 579000 = 47511 :=
  wheelStep (c576000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c579233 : Nat.primeCounting' 579233 = 47524 :=
  pairedStep (c579000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c582000 : Nat.primeCounting' 582000 = 47740 :=
  pairedStep (c579233) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c585000 : Nat.primeCounting' 585000 = 47963 :=
  wheelStep (c582000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c588000 : Nat.primeCounting' 588000 = 48210 :=
  wheelStep (c585000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c591000 : Nat.primeCounting' 591000 = 48422 :=
  wheelStep (c588000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c594000 : Nat.primeCounting' 594000 = 48646 :=
  wheelStep (c591000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c597000 : Nat.primeCounting' 597000 = 48880 :=
  wheelStep (c594000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c600000 : Nat.primeCounting' 600000 = 49098 :=
  wheelStep (c597000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c603000 : Nat.primeCounting' 603000 = 49330 :=
  wheelStep (c600000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c606000 : Nat.primeCounting' 606000 = 49553 :=
  wheelStep (c603000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c609000 : Nat.primeCounting' 609000 = 49781 :=
  wheelStep (c606000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c612000 : Nat.primeCounting' 612000 = 50005 :=
  wheelStep (c609000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c615000 : Nat.primeCounting' 615000 = 50231 :=
  wheelStep (c612000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c618000 : Nat.primeCounting' 618000 = 50472 :=
  wheelStep (c615000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c621000 : Nat.primeCounting' 621000 = 50689 :=
  wheelStep (c618000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c624000 : Nat.primeCounting' 624000 = 50908 :=
  wheelStep (c621000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c627000 : Nat.primeCounting' 627000 = 51125 :=
  wheelStep (c624000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c630000 : Nat.primeCounting' 630000 = 51341 :=
  wheelStep (c627000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c633000 : Nat.primeCounting' 633000 = 51566 :=
  wheelStep (c630000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c636000 : Nat.primeCounting' 636000 = 51796 :=
  wheelStep (c633000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c638686 : Nat.primeCounting' 638686 = 51984 :=
  pairedStep (c636000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c639000 : Nat.primeCounting' 639000 = 52002 :=
  pairedStep (c638686) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c642000 : Nat.primeCounting' 642000 = 52222 :=
  wheelStep (c639000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c645000 : Nat.primeCounting' 645000 = 52446 :=
  wheelStep (c642000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c648000 : Nat.primeCounting' 648000 = 52674 :=
  wheelStep (c645000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c651000 : Nat.primeCounting' 651000 = 52892 :=
  wheelStep (c648000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c654000 : Nat.primeCounting' 654000 = 53120 :=
  wheelStep (c651000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c657000 : Nat.primeCounting' 657000 = 53342 :=
  wheelStep (c654000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c657273 : Nat.primeCounting' 657273 = 53361 :=
  pairedStep (c657000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c660000 : Nat.primeCounting' 660000 = 53564 :=
  pairedStep (c657273) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c663000 : Nat.primeCounting' 663000 = 53791 :=
  wheelStep (c660000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c666000 : Nat.primeCounting' 666000 = 54022 :=
  wheelStep (c663000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c669000 : Nat.primeCounting' 669000 = 54235 :=
  wheelStep (c666000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c669756 : Nat.primeCounting' 669756 = 54289 :=
  pairedStep (c669000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c672000 : Nat.primeCounting' 672000 = 54460 :=
  pairedStep (c669756) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c675000 : Nat.primeCounting' 675000 = 54686 :=
  wheelStep (c672000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c678000 : Nat.primeCounting' 678000 = 54898 :=
  wheelStep (c675000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c681000 : Nat.primeCounting' 681000 = 55138 :=
  wheelStep (c678000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c684000 : Nat.primeCounting' 684000 = 55360 :=
  wheelStep (c681000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c687000 : Nat.primeCounting' 687000 = 55580 :=
  wheelStep (c684000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c690000 : Nat.primeCounting' 690000 = 55815 :=
  wheelStep (c687000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c693000 : Nat.primeCounting' 693000 = 56031 :=
  wheelStep (c690000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c696000 : Nat.primeCounting' 696000 = 56257 :=
  wheelStep (c693000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c699000 : Nat.primeCounting' 699000 = 56471 :=
  wheelStep (c696000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c702000 : Nat.primeCounting' 702000 = 56689 :=
  wheelStep (c699000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c705000 : Nat.primeCounting' 705000 = 56928 :=
  wheelStep (c702000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c708000 : Nat.primeCounting' 708000 = 57152 :=
  wheelStep (c705000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c711000 : Nat.primeCounting' 711000 = 57384 :=
  wheelStep (c708000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c714000 : Nat.primeCounting' 714000 = 57605 :=
  wheelStep (c711000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c717000 : Nat.primeCounting' 717000 = 57823 :=
  wheelStep (c714000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c720000 : Nat.primeCounting' 720000 = 58029 :=
  wheelStep (c717000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c723000 : Nat.primeCounting' 723000 = 58257 :=
  wheelStep (c720000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c726000 : Nat.primeCounting' 726000 = 58487 :=
  wheelStep (c723000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c729000 : Nat.primeCounting' 729000 = 58714 :=
  wheelStep (c726000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c732000 : Nat.primeCounting' 732000 = 58934 :=
  wheelStep (c729000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c733581 : Nat.primeCounting' 733581 = 59049 :=
  pairedStep (c732000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c733585 : Nat.primeCounting' 733585 = 59049 :=
  pairedStep (c733581) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c735000 : Nat.primeCounting' 735000 = 59154 :=
  pairedStep (c733585) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c738000 : Nat.primeCounting' 738000 = 59380 :=
  wheelStep (c735000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c741000 : Nat.primeCounting' 741000 = 59598 :=
  wheelStep (c738000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c744000 : Nat.primeCounting' 744000 = 59812 :=
  wheelStep (c741000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c747000 : Nat.primeCounting' 747000 = 60019 :=
  wheelStep (c744000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c750000 : Nat.primeCounting' 750000 = 60238 :=
  wheelStep (c747000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c753000 : Nat.primeCounting' 753000 = 60464 :=
  wheelStep (c750000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c756000 : Nat.primeCounting' 756000 = 60688 :=
  wheelStep (c753000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c759000 : Nat.primeCounting' 759000 = 60901 :=
  wheelStep (c756000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c762000 : Nat.primeCounting' 762000 = 61135 :=
  wheelStep (c759000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c765000 : Nat.primeCounting' 765000 = 61354 :=
  wheelStep (c762000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c768000 : Nat.primeCounting' 768000 = 61582 :=
  wheelStep (c765000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c771000 : Nat.primeCounting' 771000 = 61810 :=
  wheelStep (c768000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c774000 : Nat.primeCounting' 774000 = 62031 :=
  wheelStep (c771000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c777000 : Nat.primeCounting' 777000 = 62240 :=
  wheelStep (c774000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c780000 : Nat.primeCounting' 780000 = 62468 :=
  wheelStep (c777000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c783000 : Nat.primeCounting' 783000 = 62688 :=
  wheelStep (c780000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c786000 : Nat.primeCounting' 786000 = 62915 :=
  wheelStep (c783000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c789000 : Nat.primeCounting' 789000 = 63138 :=
  wheelStep (c786000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c792000 : Nat.primeCounting' 792000 = 63355 :=
  wheelStep (c789000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c795000 : Nat.primeCounting' 795000 = 63581 :=
  wheelStep (c792000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c798000 : Nat.primeCounting' 798000 = 63809 :=
  wheelStep (c795000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c801000 : Nat.primeCounting' 801000 = 64036 :=
  wheelStep (c798000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c804000 : Nat.primeCounting' 804000 = 64241 :=
  wheelStep (c801000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c807000 : Nat.primeCounting' 807000 = 64466 :=
  wheelStep (c804000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c810000 : Nat.primeCounting' 810000 = 64683 :=
  wheelStep (c807000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c813000 : Nat.primeCounting' 813000 = 64902 :=
  wheelStep (c810000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c816000 : Nat.primeCounting' 816000 = 65121 :=
  wheelStep (c813000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c819000 : Nat.primeCounting' 819000 = 65333 :=
  wheelStep (c816000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c822000 : Nat.primeCounting' 822000 = 65563 :=
  wheelStep (c819000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c825000 : Nat.primeCounting' 825000 = 65796 :=
  wheelStep (c822000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c828000 : Nat.primeCounting' 828000 = 66024 :=
  wheelStep (c825000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c828386 : Nat.primeCounting' 828386 = 66049 :=
  pairedStep (c828000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c831000 : Nat.primeCounting' 831000 = 66237 :=
  pairedStep (c828386) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c834000 : Nat.primeCounting' 834000 = 66466 :=
  wheelStep (c831000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c835462 : Nat.primeCounting' 835462 = 66564 :=
  pairedStep (c834000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c837000 : Nat.primeCounting' 837000 = 66677 :=
  pairedStep (c835462) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c840000 : Nat.primeCounting' 840000 = 66890 :=
  wheelStep (c837000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c843000 : Nat.primeCounting' 843000 = 67112 :=
  wheelStep (c840000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c846000 : Nat.primeCounting' 846000 = 67328 :=
  wheelStep (c843000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c849000 : Nat.primeCounting' 849000 = 67549 :=
  wheelStep (c846000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c849754 : Nat.primeCounting' 849754 = 67600 :=
  pairedStep (c849000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c852000 : Nat.primeCounting' 852000 = 67764 :=
  pairedStep (c849754) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c855000 : Nat.primeCounting' 855000 = 67975 :=
  wheelStep (c852000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c858000 : Nat.primeCounting' 858000 = 68202 :=
  wheelStep (c855000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c861000 : Nat.primeCounting' 861000 = 68419 :=
  wheelStep (c858000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c864000 : Nat.primeCounting' 864000 = 68636 :=
  wheelStep (c861000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c867000 : Nat.primeCounting' 867000 = 68864 :=
  wheelStep (c864000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c870000 : Nat.primeCounting' 870000 = 69095 :=
  wheelStep (c867000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c873000 : Nat.primeCounting' 873000 = 69308 :=
  wheelStep (c870000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c876000 : Nat.primeCounting' 876000 = 69528 :=
  wheelStep (c873000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c879000 : Nat.primeCounting' 879000 = 69748 :=
  wheelStep (c876000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c882000 : Nat.primeCounting' 882000 = 69972 :=
  wheelStep (c879000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c885000 : Nat.primeCounting' 885000 = 70186 :=
  wheelStep (c882000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c885512 : Nat.primeCounting' 885512 = 70225 :=
  pairedStep (c885000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c888000 : Nat.primeCounting' 888000 = 70410 :=
  pairedStep (c885512) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c891000 : Nat.primeCounting' 891000 = 70623 :=
  wheelStep (c888000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c894000 : Nat.primeCounting' 894000 = 70844 :=
  wheelStep (c891000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c897000 : Nat.primeCounting' 897000 = 71062 :=
  wheelStep (c894000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c900000 : Nat.primeCounting' 900000 = 71274 :=
  wheelStep (c897000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c903000 : Nat.primeCounting' 903000 = 71491 :=
  wheelStep (c900000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c906000 : Nat.primeCounting' 906000 = 71705 :=
  wheelStep (c903000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c909000 : Nat.primeCounting' 909000 = 71944 :=
  wheelStep (c906000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c912000 : Nat.primeCounting' 912000 = 72169 :=
  wheelStep (c909000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c914889 : Nat.primeCounting' 914889 = 72361 :=
  pairedStep (c912000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c915000 : Nat.primeCounting' 915000 = 72367 :=
  pairedStep (c914889) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c918000 : Nat.primeCounting' 918000 = 72588 :=
  wheelStep (c915000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c921000 : Nat.primeCounting' 921000 = 72806 :=
  wheelStep (c918000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c924000 : Nat.primeCounting' 924000 = 73031 :=
  wheelStep (c921000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c927000 : Nat.primeCounting' 927000 = 73261 :=
  wheelStep (c924000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c930000 : Nat.primeCounting' 930000 = 73474 :=
  wheelStep (c927000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c933000 : Nat.primeCounting' 933000 = 73688 :=
  wheelStep (c930000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c936000 : Nat.primeCounting' 936000 = 73905 :=
  wheelStep (c933000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c939000 : Nat.primeCounting' 939000 = 74119 :=
  wheelStep (c936000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c942000 : Nat.primeCounting' 942000 = 74340 :=
  wheelStep (c939000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c945000 : Nat.primeCounting' 945000 = 74561 :=
  wheelStep (c942000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c948000 : Nat.primeCounting' 948000 = 74765 :=
  wheelStep (c945000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c951000 : Nat.primeCounting' 951000 = 74983 :=
  wheelStep (c948000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c954000 : Nat.primeCounting' 954000 = 75196 :=
  wheelStep (c951000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c957000 : Nat.primeCounting' 957000 = 75403 :=
  wheelStep (c954000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c960000 : Nat.primeCounting' 960000 = 75618 :=
  wheelStep (c957000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c963000 : Nat.primeCounting' 963000 = 75845 :=
  wheelStep (c960000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c966000 : Nat.primeCounting' 966000 = 76063 :=
  wheelStep (c963000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c969000 : Nat.primeCounting' 969000 = 76277 :=
  wheelStep (c966000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c972000 : Nat.primeCounting' 972000 = 76504 :=
  wheelStep (c969000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c975000 : Nat.primeCounting' 975000 = 76726 :=
  wheelStep (c972000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c978000 : Nat.primeCounting' 978000 = 76922 :=
  wheelStep (c975000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c981000 : Nat.primeCounting' 981000 = 77134 :=
  wheelStep (c978000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c984000 : Nat.primeCounting' 984000 = 77349 :=
  wheelStep (c981000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c987000 : Nat.primeCounting' 987000 = 77571 :=
  wheelStep (c984000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c990000 : Nat.primeCounting' 990000 = 77777 :=
  wheelStep (c987000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c993000 : Nat.primeCounting' 993000 = 77992 :=
  wheelStep (c990000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c996000 : Nat.primeCounting' 996000 = 78207 :=
  wheelStep (c993000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c999000 : Nat.primeCounting' 999000 = 78433 :=
  wheelStep (c996000) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1000000 : Nat.primeCounting' 1000000 = 78498 :=
  pairedStep (c999000) (by decide)

private def eligible (n : ℕ) : Prop := n ∉ ({459, 652, 688, 781, 918, 978, 991} : Finset ℕ) ∧ n ≠ 938

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 (n : ℕ) (hl : 751 ≤ n) (hu : n ≤ 775) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 751 8 28 c6009 (by decide)
  · intro _; exact wLower 752 152 104 c114305 (by decide)
  · intro _; exact wLower 753 204 119 c153613 (by decide)
  · intro _; exact wLower 754 16 38 c12065 (by decide)
  · intro _; exact wLower 755 15 37 c11326 (by decide)
  · intro _; exact wLower 756 428 167 c323569 (by decide)
  · intro _; exact wLower 757 71 74 c53748 (by decide)
  · intro _; exact wLower 758 38 56 c28805 (by decide)
  · intro _; exact wLower 759 138 100 c104743 (by decide)
  · intro _; exact wLower 760 123 95 c93481 (by decide)
  · intro _; exact wLower 761 5 23 c3806 (by decide)
  · intro _; exact wLower 762 5 23 c3811 (by decide)
  · intro _; exact wLower 763 5 23 c3816 (by decide)
  · intro _; exact wLower 764 5 23 c3821 (by decide)
  · intro _; exact wLower 765 169 110 c129286 (by decide)
  · intro _; exact wLower 766 23 45 c17619 (by decide)
  · intro _; exact wLower 767 56 67 c42953 (by decide)
  · intro _; exact wLower 768 165 109 c126721 (by decide)
  · intro _; exact wLower 769 472 176 c362969 (by decide)
  · intro _; exact wLower 770 24 46 c18481 (by decide)
  · intro _; exact wLower 771 4 21 c3085 (by decide)
  · intro _; exact wLower 772 4 21 c3089 (by decide)
  · intro _; exact wLower 773 6 25 c4639 (by decide)
  · intro _; exact wLower 774 293 142 c226783 (by decide)
  · intro _; exact wLower 775 434 170 c336351 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 (n : ℕ) (hl : 776 ≤ n) (hu : n ≤ 800) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact w 776 847 231 c5897 c657273 (by decide)
  · intro _; exact wLower 777 694 211 c539239 (by decide)
  · intro _; exact wLower 778 67 73 c52127 (by decide)
  · intro _; exact wLower 779 25 47 c19476 (by decide)
  · intro _; exact wLower 780 59 69 c46021 (by decide)
  · simp [eligible]
  · intro _; exact wLower 782 34 54 c26589 (by decide)
  · intro _; exact wLower 783 77 78 c60292 (by decide)
  · intro _; exact wLower 784 397 164 c311249 (by decide)
  · intro _; exact wLower 785 207 122 c162496 (by decide)
  · intro _; exact wLower 786 31 52 c24367 (by decide)
  · intro _; exact wLower 787 736 218 c579233 (by decide)
  · intro _; exact wLower 788 395 164 c311261 (by decide)
  · intro _; exact w 789 1077 260 c6047 c849754 (by decide)
  · intro _; exact wLower 790 167 111 c131931 (by decide)
  · intro _; exact wLower 791 38 57 c30059 (by decide)
  · intro _; exact wLower 792 90 84 c71281 (by decide)
  · intro _; exact wLower 793 58 69 c45995 (by decide)
  · intro _; exact wLower 794 20 43 c15881 (by decide)
  · intro _; exact wLower 795 19 42 c15106 (by decide)
  · intro _; exact wLower 796 18 41 c14329 (by decide)
  · intro _; exact wLower 797 16 39 c12753 (by decide)
  · intro _; exact wLower 798 21 44 c16759 (by decide)
  · intro _; exact wLower 799 489 182 c390712 (by decide)
  · intro _; exact wLower 800 36 56 c28801 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 (n : ℕ) (hl : 801 ≤ n) (hu : n ≤ 825) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 801 22 45 c17623 (by decide)
  · intro _; exact wLower 802 67 74 c53735 (by decide)
  · intro _; exact wLower 803 23 46 c18470 (by decide)
  · intro _; exact wLower 804 15 38 c12061 (by decide)
  · intro _; exact wLower 805 45 62 c36226 (by decide)
  · intro _; exact wLower 806 256 136 c206337 (by decide)
  · intro _; exact wLower 807 57 69 c46000 (by decide)
  · intro _; exact wLower 808 239 132 c193113 (by decide)
  · intro _; exact wLower 809 14 37 c11327 (by decide)
  · intro _; exact wLower 810 2 16 c1621 (by decide)
  · intro _; exact wLower 811 8 29 c6489 (by decide)
  · intro _; exact wLower 812 30 52 c24361 (by decide)
  · intro _; exact wLower 813 3 19 c2440 (by decide)
  · intro _; exact wLower 814 480 182 c390721 (by decide)
  · intro _; exact wLower 815 245 134 c199676 (by decide)
  · intro _; exact w 816 899 243 c6271 c733585 (by decide)
  · intro _; exact wLower 817 76 79 c62093 (by decide)
  · intro _; exact wLower 818 336 155 c274849 (by decide)
  · intro _; exact wLower 819 432 174 c353809 (by decide)
  · intro _; exact wLower 820 114 95 c93481 (by decide)
  · intro _; exact wLower 821 566 197 c464687 (by decide)
  · intro _; exact wLower 822 251 136 c206323 (by decide)
  · intro _; exact wLower 823 35 56 c28806 (by decide)
  · intro _; exact wLower 824 315 151 c259561 (by decide)
  · intro _; exact wLower 825 413 171 c340726 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 (n : ℕ) (hl : 826 ≤ n) (hu : n ≤ 850) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 826 52 67 c42953 (by decide)
  · intro _; exact wLower 827 1 12 c828 (by decide)
  · intro _; exact wLower 828 1 12 c829 (by decide)
  · intro _; exact wLower 829 100 90 c82901 (by decide)
  · intro _; exact wLower 830 42 61 c34861 (by decide)
  · intro _; exact wLower 831 442 177 c367303 (by decide)
  · intro _; exact wLower 832 123 99 c102337 (by decide)
  · intro _; exact wLower 833 228 131 c189925 (by decide)
  · intro _; exact wLower 834 674 215 c562117 (by decide)
  · intro _; exact wLower 835 158 111 c131931 (by decide)
  · intro _; exact wLower 836 231 132 c193117 (by decide)
  · intro _; exact wLower 837 70 77 c58591 (by decide)
  · intro _; exact wLower 838 104 92 c87153 (by decide)
  · intro _; exact wLower 839 18 42 c15103 (by decide)
  · intro _; exact wLower 840 22 46 c18481 (by decide)
  · intro _; exact w 841 985 257 c6481 c828386 (by decide)
  · intro _; exact wLower 842 6 26 c5053 (by decide)
  · intro _; exact wLower 843 5 24 c4216 (by decide)
  · intro _; exact wLower 844 16 40 c13505 (by decide)
  · intro _; exact wLower 845 153 110 c129286 (by decide)
  · intro _; exact wLower 846 440 178 c372241 (by decide)
  · intro _; exact wLower 847 34 56 c28799 (by decide)
  · intro _; exact wLower 848 610 207 c517281 (by decide)
  · intro _; exact wLower 849 30 53 c25471 (by decide)
  · intro _; exact wLower 850 15 39 c12751 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 (n : ℕ) (hl : 851 ≤ n) (hu : n ≤ 875) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 851 305 151 c259556 (by decide)
  · intro _; exact wLower 852 54 69 c46009 (by decide)
  · intro _; exact wLower 853 63 74 c53740 (by decide)
  · intro _; exact wLower 854 374 166 c319397 (by decide)
  · intro _; exact wLower 855 747 228 c638686 (by decide)
  · intro _; exact wLower 856 47 65 c40233 (by decide)
  · intro _; exact wLower 857 560 200 c479921 (by decide)
  · intro _; exact wLower 858 26 50 c22309 (by decide)
  · intro _; exact wLower 859 26 50 c22335 (by decide)
  · intro _; exact wLower 860 853 243 c733581 (by decide)
  · intro _; exact wLower 861 14 38 c12055 (by decide)
  · intro _; exact wLower 862 14 38 c12069 (by decide)
  · intro _; exact wLower 863 101 92 c87164 (by decide)
  · intro _; exact wLower 864 27 51 c23329 (by decide)
  · intro _; exact wLower 865 561 201 c485266 (by decide)
  · intro _; exact wLower 866 223 132 c193119 (by decide)
  · intro _; exact wLower 867 62 74 c53755 (by decide)
  · intro _; exact wLower 868 53 69 c46005 (by decide)
  · intro _; exact w 869 1019 265 c6737 c885512 (by decide)
  · intro _; exact wLower 870 28 52 c24361 (by decide)
  · intro _; exact wLower 871 13 37 c11324 (by decide)
  · intro _; exact wLower 872 207 128 c180505 (by decide)
  · intro _; exact w 873 957 258 c6781 c835462 (by decide)
  · intro _; exact wLower 874 10 33 c8741 (by decide)
  · intro _; exact wLower 875 8 30 c7001 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 (n : ℕ) (hl : 876 ≤ n) (hu : n ≤ 900) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 876 554 201 c485305 (by decide)
  · intro _; exact wLower 877 350 163 c306951 (by decide)
  · intro _; exact wLower 878 235 136 c206331 (by decide)
  · intro _; exact wLower 879 254 141 c223267 (by decide)
  · intro _; exact wLower 880 21 46 c18481 (by decide)
  · intro _; exact wLower 881 20 45 c17621 (by decide)
  · intro _; exact wLower 882 19 44 c16759 (by decide)
  · intro _; exact wLower 883 532 198 c469757 (by decide)
  · intro _; exact wLower 884 34 57 c30057 (by decide)
  · intro _; exact wLower 885 52 69 c46021 (by decide)
  · intro _; exact wLower 886 30 54 c26581 (by decide)
  · intro _; exact wLower 887 70 79 c62091 (by decide)
  · intro _; exact wLower 888 200 127 c177601 (by decide)
  · intro _; exact wLower 889 461 186 c409830 (by decide)
  · intro _; exact wLower 890 50 68 c44501 (by decide)
  · intro _; exact wLower 891 80 84 c71281 (by decide)
  · intro _; exact wLower 892 258 143 c230137 (by decide)
  · intro _; exact wLower 893 25 50 c22326 (by decide)
  · intro _; exact wLower 894 39 61 c34867 (by decide)
  · intro _; exact wLower 895 290 151 c259551 (by decide)
  · intro _; exact wLower 896 16 41 c14337 (by decide)
  · intro _; exact wLower 897 230 136 c206311 (by decide)
  · intro _; exact wLower 898 109 97 c97883 (by decide)
  · intro _; exact wLower 899 745 233 c669756 (by decide)
  · intro _; exact wLower 900 15 40 c13501 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 (n : ℕ) (hl : 901 ≤ n) (hu : n ≤ 925) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 901 36 59 c32437 (by decide)
  · intro _; exact wLower 902 51 69 c46003 (by decide)
  · intro _; exact wLower 903 11 35 c9934 (by decide)
  · intro _; exact wLower 904 63 76 c56953 (by decide)
  · intro _; exact wLower 905 228 136 c206341 (by decide)
  · intro _; exact wLower 906 254 143 c230125 (by decide)
  · intro _; exact wLower 907 9 32 c8164 (by decide)
  · intro _; exact wLower 908 61 75 c55389 (by decide)
  · intro _; exact wLower 909 169 119 c153622 (by decide)
  · intro _; exact wLower 910 281 150 c255711 (by decide)
  · intro _; exact wLower 911 14 39 c12755 (by decide)
  · intro _; exact wLower 912 579 209 c528049 (by decide)
  · intro _; exact wLower 913 68 79 c62085 (by decide)
  · intro _; exact wLower 914 3 20 c2743 (by decide)
  · intro _; exact wLower 915 3 20 c2746 (by decide)
  · intro _; exact wLower 916 3 20 c2749 (by decide)
  · intro _; exact wLower 917 225 136 c206326 (by decide)
  · simp [eligible]
  · intro _; exact wLower 919 55 72 c50546 (by decide)
  · intro _; exact wLower 920 6 27 c5521 (by decide)
  · intro _; exact wLower 921 224 136 c206305 (by decide)
  · intro _; exact wLower 922 231 138 c212983 (by decide)
  · intro _; exact wLower 923 609 215 c562108 (by decide)
  · intro _; exact wLower 924 20 46 c18481 (by decide)
  · intro _; exact wLower 925 137 109 c126726 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 (n : ℕ) (hl : 926 ≤ n) (hu : n ≤ 950) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 926 7 29 c6483 (by decide)
  · intro _; exact wLower 927 7 29 c6490 (by decide)
  · intro _; exact wLower 928 13 38 c12065 (by decide)
  · intro _; exact wLower 929 31 56 c28800 (by decide)
  · intro _; exact wLower 930 24 50 c22321 (by decide)
  · intro _; exact wLower 931 18 44 c16759 (by decide)
  · intro _; exact wLower 932 51 70 c47533 (by decide)
  · intro _; exact wLower 933 207 132 c193132 (by decide)
  · intro _; exact wLower 934 17 43 c15879 (by decide)
  · intro _; exact wLower 935 519 201 c485266 (by decide)
  · intro _; exact wLower 936 54 72 c50545 (by decide)
  · intro _; exact wLower 937 26 52 c24363 (by decide)
  · simp [eligible]
  · intro _; exact wLower 939 32 57 c30049 (by decide)
  · intro _; exact wLower 940 2 17 c1881 (by decide)
  · intro _; exact wLower 941 2 17 c1883 (by decide)
  · intro _; exact wLower 942 2 17 c1885 (by decide)
  · intro _; exact wLower 943 2 17 c1887 (by decide)
  · intro _; exact wLower 944 2 17 c1889 (by decide)
  · intro _; exact wLower 945 62 77 c58591 (by decide)
  · intro _; exact wLower 946 513 201 c485299 (by decide)
  · intro _; exact wLower 947 8 31 c7577 (by decide)
  · intro _; exact wLower 948 118 103 c111865 (by decide)
  · intro _; exact wLower 949 328 164 c311273 (by decide)
  · intro _; exact wLower 950 421 184 c399951 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 (n : ℕ) (hl : 951 ≤ n) (hu : n ≤ 975) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 951 4 23 c3805 (by decide)
  · intro _; exact wLower 952 4 23 c3809 (by decide)
  · intro _; exact wLower 953 4 23 c3813 (by decide)
  · intro _; exact wLower 954 4 23 c3817 (by decide)
  · intro _; exact wLower 955 4 23 c3821 (by decide)
  · intro _; exact wLower 956 15 41 c14341 (by decide)
  · intro _; exact wLower 957 63 78 c60292 (by decide)
  · intro _; exact wLower 958 42 65 c40237 (by decide)
  · intro _; exact wLower 959 383 177 c367298 (by decide)
  · intro _; exact wLower 960 30 56 c28801 (by decide)
  · intro _; exact wLower 961 166 121 c159527 (by decide)
  · intro _; exact wLower 962 247 145 c237615 (by decide)
  · intro _; exact wLower 963 137 111 c131932 (by decide)
  · intro _; exact wLower 964 381 177 c367285 (by decide)
  · intro _; exact wLower 965 14 40 c13511 (by decide)
  · intro _; exact wLower 966 68 81 c65689 (by decide)
  · intro _; exact wLower 967 66 80 c63823 (by decide)
  · intro _; exact wLower 968 352 171 c340737 (by decide)
  · intro _; exact wLower 969 196 131 c189925 (by decide)
  · intro _; exact wLower 970 23 50 c22311 (by decide)
  · intro _; exact wLower 971 9 33 c8740 (by decide)
  · intro _; exact wLower 972 19 46 c18469 (by decide)
  · intro _; exact wLower 973 303 160 c294820 (by decide)
  · intro _; exact wLower 974 307 161 c299019 (by decide)
  · intro _; exact wLower 975 525 206 c511876 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 (n : ℕ) (hl : 976 ≤ n) (hu : n ≤ 1000) :
    eligible n → claim n := by
  interval_cases n
  · intro _; exact wLower 976 44 67 c42945 (by decide)
  · intro _; exact wLower 977 55 74 c53736 (by decide)
  · simp [eligible]
  · intro _; exact wLower 979 18 45 c17623 (by decide)
  · intro _; exact wLower 980 428 188 c419441 (by decide)
  · intro _; exact wLower 981 13 39 c12754 (by decide)
  · intro _; exact wLower 982 58 76 c56957 (by decide)
  · intro _; exact wLower 983 33 59 c32440 (by decide)
  · intro _; exact wLower 984 95 95 c93481 (by decide)
  · intro _; exact wLower 985 142 114 c139871 (by decide)
  · intro _; exact wLower 986 111 102 c109447 (by decide)
  · intro _; exact wLower 987 38 63 c37507 (by decide)
  · intro _; exact wLower 988 926 269 c914889 (by decide)
  · intro _; exact wLower 989 56 75 c55385 (by decide)
  · intro _; exact wLower 990 72 84 c71281 (by decide)
  · simp [eligible]
  · intro _; exact wLower 992 208 136 c206337 (by decide)
  · intro _; exact wLower 993 29 56 c28798 (by decide)
  · intro _; exact wLower 994 10 35 c9941 (by decide)
  · intro _; exact wLower 995 110 102 c109451 (by decide)
  · intro _; exact wLower 996 35 61 c34861 (by decide)
  · intro _; exact wLower 997 39 64 c38884 (by decide)
  · intro _; exact wLower 998 337 170 c336327 (by decide)
  · intro _; exact wLower 999 491 202 c490510 (by decide)
  · intro _; exact wLower 1000 7 30 c7001 (by decide)

private theorem g0 (n b : ℕ) (hb : 0 ≤ b) (hu : b ≤ 9)
    (hl : 25 * b + 751 ≤ n) (hh : n ≤ 25 * b + 775) :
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

theorem OMA.solution : OMA.R_oeis_a237612_R1_H1_R1_H1_R1.H4 := by
  refine ⟨c1000000, ?_⟩
  intro n hn hmax hm he
  change claim n
  let b := (n - 751) / 25
  let g := b / 10
  have hlo : 25 * b + 751 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ 25 * b + 775 := by dsimp [b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hb₃ : b < 10 := by dsimp [b]; omega
  have hg : g < 1 := by dsimp [g]; omega
  clear_value g b
  interval_cases g
  · exact g0 n b (by omega) (by omega) hlo hhi ⟨hm, he⟩
