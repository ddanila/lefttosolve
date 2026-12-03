import OMAReductions.R_oeis_a237612_R1_H1_R1_H4_R1


private def fastFactorial : ℕ := 1718416206065652067076935516028757015578050363242258250108498808062029984590968912810635577616431264640765110174719468067875959399161535685232624254411483819753388056262209356853883573896798429287304672707021245336475663325505739542167331239909623981693799690073039785047249838400246603604586960598570921486151139193363199485906389464342910880987407828470655367577414565098910974416546518716501088312360454485834313418321066961647707659460238725336958728216735316526173227123374007918271220215441268963266727869435903740556121924010315136929159078387712765193951267919469104927006865415541174963007443224747264193301330909336973892063062794441152572208584263058221982577320318872644096441224960870368448939305673663858445079288717458036357164300420081438852573886959678807543063001429069632098156941772669143860905077422460946282827007328726816055861353291244989976102011533744788916494020042610693948520089664696454742550043804965375937967970794832392397858389337588672172798404333234973016356637842892051504792516782742409826957595510989018644921719450917927670974445171355797493218525898687322188199867485144940972607226412692023676514664588985396386207180557300822739542097964899121604744677813016759105049788649241242164061114268526380425415216090532828062535176281499231541528539812230405047356002189810418810661717678465166862189811564503482823608795587605902277607126192473114076675558869908245169974438711755965987678401390867145490882833566090514195875181302797393366240357608737884975726407061440713957725255433188873086155117647914305379269506755787257972591730190116872134113205531788787983886032919895970043949776304395280883341130518117221175565694535861983632588713287552255503300879970302243415154296880787045026993870459495676090394168112882481979228282968311923567753843132650875082319542122967248025204256535118064283088842288561999983757473764321984831587233102695330969882179549419879176853191833007495991612538848836967670810392159906577059678396726815609471123116875042891392145516519397869515360024007354941443930265230081239515266030145596423887351874052894094593454116151000599966462668163024780697483353396904617725050667075779360138288012073847957335705887563354284137834140144904663230957786628951431634782396646177748659649103766567529267971415358897384173335078838086090317877186326525886990283224026561951680713137305417336462459195808767520340805151268527118617529110724896290599546474505648800437278947438615221943095088850757065191811432455433017217672301239908371721597630502994111381769188637216175894676415230817938217084112962341141091204788566543919419318049221003224607319301772737229433713097064862229097722727176634227347313421060859135748329781285272889706672255187830116229909911781251855779497698196404537131600780856416932009832937508180011456384733275557244497092991921690386695313535274386802856167561197474727220383759334517855661212930760088413557949176082919360966623452394472419473664272254300313411576010250880934372420928869056768103984819966833736568884059695758897155774352738489808482582610181436803787285810592409896711771614568154658743511500726266969859620733029362220244119539630381338959435093540049241322985571700145087649386780308442223203100194271497206617465000823144336087072985860330762680236167775049318361279875559127577301797060002561513308893824837889369604643343093944075930380704405799521855860518887160061190664793624166762327182846756096234423513502426223740909158801443858866417293104764473714420564895586490615478467869191469157127254231794906387798113328824338469038015560944897499768465081260734036769293225378385332631192899336784742274794097101528203881877445959021474395899335826736240566104569363070800943478812813082447893181974405237392002291561794221120061006047394639895633118518623469173407032458051537532141291189003539076714452982561772125842867743439071278345109852416219458803617722984357582468720352565082441354097259423736471243688372827887245696743097631285366223045592697965157614334980884160941316147047997478158703288644680208094158083876633263380172550857335932732573377088063960038346946890436572315648717801626100039278620100666897332885245205320076699437555227109884132784250384268050387959273254799376399823110235092630186898691015761195420652861775204651332310646525583985135123368168533268527024201219305688930110637865622981461778278972193524365015123994125208690397977966043439811136199400368330504831593016888339891171209919325769202131423359679062829624392932568963792650373526556484895702465337475170674625789048868367535087645048846549706572583478436556343002966975059238571635299068490802094171207570131589928427548170564532353714839599330169535044328449460572681701928193955362601205900709862351909399680494825526819056982740057513439903589918669871095772421709523315436664961764509937583430845059505618967354085195582778969199440980212312080966843509032602106005577426932452979137063428443334173196166493663107281306252067034185193969083601771274215025618986775289454103527051639729552063010954129617545442553804949684781486527166740604560914691268086480467313646320809529162727845900016085012862533527142400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def smallPrimorial : ℕ := 6469693230

private def quickPrime (x : ℕ) : Bool :=
  if x < 1963 then decide x.Prime else (Nat.gcd x smallPrimorial == 1) && (Nat.gcd x fastFactorial == 1)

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
  · rfl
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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3003000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3003000 = 217016 :=
  wheelStep (h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3006000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3006000 = 217227 :=
  wheelStep (c3003000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3009000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3009000 = 217419 :=
  wheelStep (c3006000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3012000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3012000 = 217626 :=
  wheelStep (c3009000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3015000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3015000 = 217830 :=
  wheelStep (c3012000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3018000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3018000 = 218022 :=
  wheelStep (c3015000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3021000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3021000 = 218220 :=
  wheelStep (c3018000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3024000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3024000 = 218412 :=
  wheelStep (c3021000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3027000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3027000 = 218618 :=
  wheelStep (c3024000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3030000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3030000 = 218808 :=
  wheelStep (c3027000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3033000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3033000 = 219012 :=
  wheelStep (c3030000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3036000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3036000 = 219207 :=
  wheelStep (c3033000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3039000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3039000 = 219405 :=
  wheelStep (c3036000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3042000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3042000 = 219605 :=
  wheelStep (c3039000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3045000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3045000 = 219810 :=
  wheelStep (c3042000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3048000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3048000 = 220011 :=
  wheelStep (c3045000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3051000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3051000 = 220202 :=
  wheelStep (c3048000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3054000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3054000 = 220406 :=
  wheelStep (c3051000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3057000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3057000 = 220599 :=
  wheelStep (c3054000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3060000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3060000 = 220793 :=
  wheelStep (c3057000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3063000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3063000 = 221001 :=
  wheelStep (c3060000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3066000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3066000 = 221186 :=
  wheelStep (c3063000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3069000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3069000 = 221387 :=
  wheelStep (c3066000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3072000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3072000 = 221603 :=
  wheelStep (c3069000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3075000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3075000 = 221812 :=
  wheelStep (c3072000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3078000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3078000 = 222020 :=
  wheelStep (c3075000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3081000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3081000 = 222224 :=
  wheelStep (c3078000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3084000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3084000 = 222417 :=
  wheelStep (c3081000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3087000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3087000 = 222618 :=
  wheelStep (c3084000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3090000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3090000 = 222838 :=
  wheelStep (c3087000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3093000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3093000 = 223044 :=
  wheelStep (c3090000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3096000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3096000 = 223238 :=
  wheelStep (c3093000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3099000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3099000 = 223435 :=
  wheelStep (c3096000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3102000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3102000 = 223610 :=
  wheelStep (c3099000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3105000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3105000 = 223825 :=
  wheelStep (c3102000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3108000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3108000 = 224029 :=
  wheelStep (c3105000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3111000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3111000 = 224236 :=
  wheelStep (c3108000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3114000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3114000 = 224432 :=
  wheelStep (c3111000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3117000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3117000 = 224636 :=
  wheelStep (c3114000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3120000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3120000 = 224845 :=
  wheelStep (c3117000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3123000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3123000 = 225045 :=
  wheelStep (c3120000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3126000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3126000 = 225238 :=
  wheelStep (c3123000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3129000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3129000 = 225442 :=
  wheelStep (c3126000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3132000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3132000 = 225651 :=
  wheelStep (c3129000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3135000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3135000 = 225844 :=
  wheelStep (c3132000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3138000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3138000 = 226038 :=
  wheelStep (c3135000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3141000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3141000 = 226234 :=
  wheelStep (c3138000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3144000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3144000 = 226428 :=
  wheelStep (c3141000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3147000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3147000 = 226631 :=
  wheelStep (c3144000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3150000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3150000 = 226835 :=
  wheelStep (c3147000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3153000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3153000 = 227044 :=
  wheelStep (c3150000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3156000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3156000 = 227247 :=
  wheelStep (c3153000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3159000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3159000 = 227444 :=
  wheelStep (c3156000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3162000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3162000 = 227635 :=
  wheelStep (c3159000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3165000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3165000 = 227840 :=
  wheelStep (c3162000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3168000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3168000 = 228056 :=
  wheelStep (c3165000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3171000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3171000 = 228246 :=
  wheelStep (c3168000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3174000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3174000 = 228459 :=
  wheelStep (c3171000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3177000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3177000 = 228653 :=
  wheelStep (c3174000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3180000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3180000 = 228843 :=
  wheelStep (c3177000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3183000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3183000 = 229051 :=
  wheelStep (c3180000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3186000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3186000 = 229256 :=
  wheelStep (c3183000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3189000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3189000 = 229460 :=
  wheelStep (c3186000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3192000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3192000 = 229664 :=
  wheelStep (c3189000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3195000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3195000 = 229868 :=
  wheelStep (c3192000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3198000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3198000 = 230071 :=
  wheelStep (c3195000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3201000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3201000 = 230285 :=
  wheelStep (c3198000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3204000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3204000 = 230499 :=
  wheelStep (c3201000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3207000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3207000 = 230689 :=
  wheelStep (c3204000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3210000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3210000 = 230895 :=
  wheelStep (c3207000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3213000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3213000 = 231103 :=
  wheelStep (c3210000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3216000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3216000 = 231301 :=
  wheelStep (c3213000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3219000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3219000 = 231511 :=
  wheelStep (c3216000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3222000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3222000 = 231705 :=
  wheelStep (c3219000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3225000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3225000 = 231905 :=
  wheelStep (c3222000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3228000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3228000 = 232108 :=
  wheelStep (c3225000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3231000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3231000 = 232304 :=
  wheelStep (c3228000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3234000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3234000 = 232515 :=
  wheelStep (c3231000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3237000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3237000 = 232723 :=
  wheelStep (c3234000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3240000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3240000 = 232928 :=
  wheelStep (c3237000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3243000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3243000 = 233115 :=
  wheelStep (c3240000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3246000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3246000 = 233311 :=
  wheelStep (c3243000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3249000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3249000 = 233512 :=
  wheelStep (c3246000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3252000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3252000 = 233714 :=
  wheelStep (c3249000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3255000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3255000 = 233905 :=
  wheelStep (c3252000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3258000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3258000 = 234104 :=
  wheelStep (c3255000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3261000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3261000 = 234320 :=
  wheelStep (c3258000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3264000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3264000 = 234512 :=
  wheelStep (c3261000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3267000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3267000 = 234715 :=
  wheelStep (c3264000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3270000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3270000 = 234916 :=
  wheelStep (c3267000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3273000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3273000 = 235110 :=
  wheelStep (c3270000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3276000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3276000 = 235316 :=
  wheelStep (c3273000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3279000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3279000 = 235536 :=
  wheelStep (c3276000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3282000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3282000 = 235715 :=
  wheelStep (c3279000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3285000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3285000 = 235917 :=
  wheelStep (c3282000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3288000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3288000 = 236116 :=
  wheelStep (c3285000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3291000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3291000 = 236324 :=
  wheelStep (c3288000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3294000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3294000 = 236515 :=
  wheelStep (c3291000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3297000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3297000 = 236709 :=
  wheelStep (c3294000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3300000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3300000 = 236900 :=
  wheelStep (c3297000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3303000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3303000 = 237090 :=
  wheelStep (c3300000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3306000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3306000 = 237296 :=
  wheelStep (c3303000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3309000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3309000 = 237501 :=
  wheelStep (c3306000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3312000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3312000 = 237709 :=
  wheelStep (c3309000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3315000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3315000 = 237906 :=
  wheelStep (c3312000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3318000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3318000 = 238102 :=
  wheelStep (c3315000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3321000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3321000 = 238293 :=
  wheelStep (c3318000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3324000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3324000 = 238491 :=
  wheelStep (c3321000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3327000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3327000 = 238705 :=
  wheelStep (c3324000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3330000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3330000 = 238910 :=
  wheelStep (c3327000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3333000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3333000 = 239092 :=
  wheelStep (c3330000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3336000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3336000 = 239290 :=
  wheelStep (c3333000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3339000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3339000 = 239489 :=
  wheelStep (c3336000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3342000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3342000 = 239699 :=
  wheelStep (c3339000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3345000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3345000 = 239898 :=
  wheelStep (c3342000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3348000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3348000 = 240092 :=
  wheelStep (c3345000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3351000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3351000 = 240299 :=
  wheelStep (c3348000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3354000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3354000 = 240480 :=
  wheelStep (c3351000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3357000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3357000 = 240673 :=
  wheelStep (c3354000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3360000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3360000 = 240853 :=
  wheelStep (c3357000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3363000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3363000 = 241041 :=
  wheelStep (c3360000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3366000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3366000 = 241263 :=
  wheelStep (c3363000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3369000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3369000 = 241468 :=
  wheelStep (c3366000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3372000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3372000 = 241673 :=
  wheelStep (c3369000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3375000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3375000 = 241867 :=
  wheelStep (c3372000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3378000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3378000 = 242075 :=
  wheelStep (c3375000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3381000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3381000 = 242274 :=
  wheelStep (c3378000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3384000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3384000 = 242469 :=
  wheelStep (c3381000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3387000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3387000 = 242676 :=
  wheelStep (c3384000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3390000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3390000 = 242877 :=
  wheelStep (c3387000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3393000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3393000 = 243067 :=
  wheelStep (c3390000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3396000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3396000 = 243274 :=
  wheelStep (c3393000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3399000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3399000 = 243474 :=
  wheelStep (c3396000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3402000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3402000 = 243674 :=
  wheelStep (c3399000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3405000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3405000 = 243892 :=
  wheelStep (c3402000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3408000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3408000 = 244077 :=
  wheelStep (c3405000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3411000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3411000 = 244287 :=
  wheelStep (c3408000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3414000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3414000 = 244493 :=
  wheelStep (c3411000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3417000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3417000 = 244688 :=
  wheelStep (c3414000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3420000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3420000 = 244882 :=
  wheelStep (c3417000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3423000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3423000 = 245082 :=
  wheelStep (c3420000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3426000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3426000 = 245285 :=
  wheelStep (c3423000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3429000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3429000 = 245490 :=
  wheelStep (c3426000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3432000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3432000 = 245684 :=
  wheelStep (c3429000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3435000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3435000 = 245886 :=
  wheelStep (c3432000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3438000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3438000 = 246102 :=
  wheelStep (c3435000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3441000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3441000 = 246301 :=
  wheelStep (c3438000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3444000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3444000 = 246509 :=
  wheelStep (c3441000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3447000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3447000 = 246706 :=
  wheelStep (c3444000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3450000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3450000 = 246909 :=
  wheelStep (c3447000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3453000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3453000 = 247099 :=
  wheelStep (c3450000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3456000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3456000 = 247302 :=
  wheelStep (c3453000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3459000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3459000 = 247498 :=
  wheelStep (c3456000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3462000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3462000 = 247685 :=
  wheelStep (c3459000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3465000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3465000 = 247872 :=
  wheelStep (c3462000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3468000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3468000 = 248073 :=
  wheelStep (c3465000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3471000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3471000 = 248270 :=
  wheelStep (c3468000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3474000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3474000 = 248471 :=
  wheelStep (c3471000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3477000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3477000 = 248652 :=
  wheelStep (c3474000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3480000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3480000 = 248846 :=
  wheelStep (c3477000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3483000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3483000 = 249033 :=
  wheelStep (c3480000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3486000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3486000 = 249224 :=
  wheelStep (c3483000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3489000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3489000 = 249417 :=
  wheelStep (c3486000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3492000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3492000 = 249620 :=
  wheelStep (c3489000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3495000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3495000 = 249827 :=
  wheelStep (c3492000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3498000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3498000 = 250010 :=
  wheelStep (c3495000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3501000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3501000 = 250206 :=
  wheelStep (c3498000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3504000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3504000 = 250411 :=
  wheelStep (c3501000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3507000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3507000 = 250603 :=
  wheelStep (c3504000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3510000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3510000 = 250801 :=
  wheelStep (c3507000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3513000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3513000 = 251009 :=
  wheelStep (c3510000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3516000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3516000 = 251207 :=
  wheelStep (c3513000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3519000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3519000 = 251391 :=
  wheelStep (c3516000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3522000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3522000 = 251592 :=
  wheelStep (c3519000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3525000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3525000 = 251783 :=
  wheelStep (c3522000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3528000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3528000 = 251964 :=
  wheelStep (c3525000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3531000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3531000 = 252159 :=
  wheelStep (c3528000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3534000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3534000 = 252370 :=
  wheelStep (c3531000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3537000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3537000 = 252572 :=
  wheelStep (c3534000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3540000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3540000 = 252757 :=
  wheelStep (c3537000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3543000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3543000 = 252950 :=
  wheelStep (c3540000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3546000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3546000 = 253145 :=
  wheelStep (c3543000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3549000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3549000 = 253351 :=
  wheelStep (c3546000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3552000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3552000 = 253541 :=
  wheelStep (c3549000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3555000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3555000 = 253732 :=
  wheelStep (c3552000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3558000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3558000 = 253941 :=
  wheelStep (c3555000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3561000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3561000 = 254142 :=
  wheelStep (c3558000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3564000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3564000 = 254340 :=
  wheelStep (c3561000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3567000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3567000 = 254541 :=
  wheelStep (c3564000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3570000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3570000 = 254750 :=
  wheelStep (c3567000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3573000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3573000 = 254940 :=
  wheelStep (c3570000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3576000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3576000 = 255136 :=
  wheelStep (c3573000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3579000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3579000 = 255333 :=
  wheelStep (c3576000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3582000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3582000 = 255527 :=
  wheelStep (c3579000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3585000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3585000 = 255726 :=
  wheelStep (c3582000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3588000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3588000 = 255937 :=
  wheelStep (c3585000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3591000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3591000 = 256131 :=
  wheelStep (c3588000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3594000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3594000 = 256314 :=
  wheelStep (c3591000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3597000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3597000 = 256518 :=
  wheelStep (c3594000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3600000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3600000 = 256726 :=
  wheelStep (c3597000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3603000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3603000 = 256932 :=
  wheelStep (c3600000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3606000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3606000 = 257134 :=
  wheelStep (c3603000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3609000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3609000 = 257342 :=
  wheelStep (c3606000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3612000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3612000 = 257545 :=
  wheelStep (c3609000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3615000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3615000 = 257765 :=
  wheelStep (c3612000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3618000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3618000 = 257964 :=
  wheelStep (c3615000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3621000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3621000 = 258154 :=
  wheelStep (c3618000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3624000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3624000 = 258369 :=
  wheelStep (c3621000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3627000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3627000 = 258573 :=
  wheelStep (c3624000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3630000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3630000 = 258774 :=
  wheelStep (c3627000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3633000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3633000 = 258973 :=
  wheelStep (c3630000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3636000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3636000 = 259165 :=
  wheelStep (c3633000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3639000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3639000 = 259355 :=
  wheelStep (c3636000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3642000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3642000 = 259564 :=
  wheelStep (c3639000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3645000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3645000 = 259745 :=
  wheelStep (c3642000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3648000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3648000 = 259943 :=
  wheelStep (c3645000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3651000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3651000 = 260132 :=
  wheelStep (c3648000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3654000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3654000 = 260307 :=
  wheelStep (c3651000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3657000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3657000 = 260516 :=
  wheelStep (c3654000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3660000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3660000 = 260714 :=
  wheelStep (c3657000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3663000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3663000 = 260909 :=
  wheelStep (c3660000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3666000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3666000 = 261111 :=
  wheelStep (c3663000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3669000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3669000 = 261307 :=
  wheelStep (c3666000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3672000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3672000 = 261507 :=
  wheelStep (c3669000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3675000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3675000 = 261714 :=
  wheelStep (c3672000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3678000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3678000 = 261928 :=
  wheelStep (c3675000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3681000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3681000 = 262134 :=
  wheelStep (c3678000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3684000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3684000 = 262320 :=
  wheelStep (c3681000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3687000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3687000 = 262522 :=
  wheelStep (c3684000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3690000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3690000 = 262716 :=
  wheelStep (c3687000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3693000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3693000 = 262917 :=
  wheelStep (c3690000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3696000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3696000 = 263125 :=
  wheelStep (c3693000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3699000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3699000 = 263327 :=
  wheelStep (c3696000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3702000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3702000 = 263531 :=
  wheelStep (c3699000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3705000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3705000 = 263730 :=
  wheelStep (c3702000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3708000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3708000 = 263921 :=
  wheelStep (c3705000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3711000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3711000 = 264106 :=
  wheelStep (c3708000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3714000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3714000 = 264317 :=
  wheelStep (c3711000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3717000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3717000 = 264512 :=
  wheelStep (c3714000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3720000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3720000 = 264723 :=
  wheelStep (c3717000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3723000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3723000 = 264917 :=
  wheelStep (c3720000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3726000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3726000 = 265122 :=
  wheelStep (c3723000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3729000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3729000 = 265332 :=
  wheelStep (c3726000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3732000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3732000 = 265548 :=
  wheelStep (c3729000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3735000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3735000 = 265734 :=
  wheelStep (c3732000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3738000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3738000 = 265943 :=
  wheelStep (c3735000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3741000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3741000 = 266126 :=
  wheelStep (c3738000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3744000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3744000 = 266321 :=
  wheelStep (c3741000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3747000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3747000 = 266515 :=
  wheelStep (c3744000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3750000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3750000 = 266717 :=
  wheelStep (c3747000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3753000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3753000 = 266925 :=
  wheelStep (c3750000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3756000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3756000 = 267118 :=
  wheelStep (c3753000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3759000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3759000 = 267322 :=
  wheelStep (c3756000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3762000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3762000 = 267497 :=
  wheelStep (c3759000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3765000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3765000 = 267682 :=
  wheelStep (c3762000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3768000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3768000 = 267889 :=
  wheelStep (c3765000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3771000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3771000 = 268078 :=
  wheelStep (c3768000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3774000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3774000 = 268268 :=
  wheelStep (c3771000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3777000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3777000 = 268466 :=
  wheelStep (c3774000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3780000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3780000 = 268671 :=
  wheelStep (c3777000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3783000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3783000 = 268870 :=
  wheelStep (c3780000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3786000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3786000 = 269068 :=
  wheelStep (c3783000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3789000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3789000 = 269263 :=
  wheelStep (c3786000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3792000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3792000 = 269457 :=
  wheelStep (c3789000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3795000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3795000 = 269645 :=
  wheelStep (c3792000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3798000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3798000 = 269845 :=
  wheelStep (c3795000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3801000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3801000 = 270048 :=
  wheelStep (c3798000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3804000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3804000 = 270246 :=
  wheelStep (c3801000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3807000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3807000 = 270453 :=
  wheelStep (c3804000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3810000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3810000 = 270643 :=
  wheelStep (c3807000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3813000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3813000 = 270850 :=
  wheelStep (c3810000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3816000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3816000 = 271058 :=
  wheelStep (c3813000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3819000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3819000 = 271263 :=
  wheelStep (c3816000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3822000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3822000 = 271467 :=
  wheelStep (c3819000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3825000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3825000 = 271664 :=
  wheelStep (c3822000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3828000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3828000 = 271853 :=
  wheelStep (c3825000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3831000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3831000 = 272070 :=
  wheelStep (c3828000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3834000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3834000 = 272253 :=
  wheelStep (c3831000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3837000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3837000 = 272445 :=
  wheelStep (c3834000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3840000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3840000 = 272645 :=
  wheelStep (c3837000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3843000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3843000 = 272858 :=
  wheelStep (c3840000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3846000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3846000 = 273052 :=
  wheelStep (c3843000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3849000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3849000 = 273256 :=
  wheelStep (c3846000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3852000 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3852000 = 273443 :=
  wheelStep (c3849000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3853305 (h : Nat.primeCounting' 3000000 = 216816) : Nat.primeCounting' 3853305 = 273529 :=
  pairedStep (c3852000 h) (by decide)

theorem OMA.solution : OMA.R_oeis_a237612_R1_H1_R1_H4_R1.H1 := fun h => c3853305 h
