import OMAReductions.R_oeis_a237612_R1_H1_R1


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


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2001000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2001000 = 149002 :=
  step (h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2004000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2004000 = 149206 :=
  step (c2001000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2007000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2007000 = 149413 :=
  step (c2004000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2010000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2010000 = 149638 :=
  step (c2007000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2013000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2013000 = 149832 :=
  step (c2010000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2016000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2016000 = 150058 :=
  step (c2013000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2019000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2019000 = 150258 :=
  step (c2016000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2022000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2022000 = 150471 :=
  step (c2019000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2025000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2025000 = 150669 :=
  step (c2022000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2028000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2028000 = 150878 :=
  step (c2025000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2031000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2031000 = 151085 :=
  step (c2028000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2034000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2034000 = 151307 :=
  step (c2031000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2037000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2037000 = 151509 :=
  step (c2034000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2040000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2040000 = 151711 :=
  step (c2037000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2043000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2043000 = 151915 :=
  step (c2040000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2046000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2046000 = 152118 :=
  step (c2043000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2049000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2049000 = 152315 :=
  step (c2046000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2052000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2052000 = 152521 :=
  step (c2049000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2055000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2055000 = 152726 :=
  step (c2052000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2058000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2058000 = 152933 :=
  step (c2055000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2061000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2061000 = 153140 :=
  step (c2058000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2064000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2064000 = 153354 :=
  step (c2061000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2067000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2067000 = 153566 :=
  step (c2064000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2070000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2070000 = 153772 :=
  step (c2067000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2073000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2073000 = 153972 :=
  step (c2070000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2076000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2076000 = 154174 :=
  step (c2073000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2079000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2079000 = 154370 :=
  step (c2076000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2082000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2082000 = 154576 :=
  step (c2079000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2085000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2085000 = 154775 :=
  step (c2082000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2088000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2088000 = 154992 :=
  step (c2085000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2091000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2091000 = 155196 :=
  step (c2088000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2094000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2094000 = 155405 :=
  step (c2091000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2097000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2097000 = 155600 :=
  step (c2094000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2100000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2100000 = 155805 :=
  step (c2097000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2103000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2103000 = 156020 :=
  step (c2100000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2106000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2106000 = 156230 :=
  step (c2103000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2109000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2109000 = 156440 :=
  step (c2106000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2112000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2112000 = 156644 :=
  step (c2109000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2115000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2115000 = 156841 :=
  step (c2112000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2118000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2118000 = 157057 :=
  step (c2115000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2121000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2121000 = 157256 :=
  step (c2118000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2124000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2124000 = 157458 :=
  step (c2121000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2127000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2127000 = 157668 :=
  step (c2124000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2130000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2130000 = 157884 :=
  step (c2127000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2133000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2133000 = 158085 :=
  step (c2130000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2136000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2136000 = 158279 :=
  step (c2133000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2139000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2139000 = 158493 :=
  step (c2136000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2142000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2142000 = 158699 :=
  step (c2139000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2145000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2145000 = 158919 :=
  step (c2142000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2148000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2148000 = 159118 :=
  step (c2145000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2151000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2151000 = 159314 :=
  step (c2148000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2154000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2154000 = 159526 :=
  step (c2151000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2157000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2157000 = 159734 :=
  step (c2154000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2160000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2160000 = 159962 :=
  step (c2157000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2163000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2163000 = 160162 :=
  step (c2160000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2166000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2166000 = 160363 :=
  step (c2163000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2169000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2169000 = 160567 :=
  step (c2166000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2172000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2172000 = 160764 :=
  step (c2169000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2175000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2175000 = 160973 :=
  step (c2172000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2178000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2178000 = 161188 :=
  step (c2175000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2181000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2181000 = 161387 :=
  step (c2178000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2184000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2184000 = 161583 :=
  step (c2181000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2187000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2187000 = 161791 :=
  step (c2184000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2190000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2190000 = 161998 :=
  step (c2187000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2193000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2193000 = 162206 :=
  step (c2190000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2196000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2196000 = 162409 :=
  step (c2193000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2199000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2199000 = 162604 :=
  step (c2196000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2202000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2202000 = 162800 :=
  step (c2199000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2205000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2205000 = 163009 :=
  step (c2202000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2208000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2208000 = 163223 :=
  step (c2205000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2211000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2211000 = 163444 :=
  step (c2208000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2214000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2214000 = 163630 :=
  step (c2211000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2217000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2217000 = 163829 :=
  step (c2214000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2220000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2220000 = 164023 :=
  step (c2217000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2223000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2223000 = 164221 :=
  step (c2220000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2226000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2226000 = 164430 :=
  step (c2223000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2229000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2229000 = 164650 :=
  step (c2226000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2232000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2232000 = 164852 :=
  step (c2229000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2235000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2235000 = 165060 :=
  step (c2232000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2238000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2238000 = 165264 :=
  step (c2235000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2241000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2241000 = 165468 :=
  step (c2238000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2244000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2244000 = 165668 :=
  step (c2241000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2247000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2247000 = 165873 :=
  step (c2244000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2250000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2250000 = 166081 :=
  step (c2247000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2253000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2253000 = 166268 :=
  step (c2250000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2256000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2256000 = 166485 :=
  step (c2253000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2259000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2259000 = 166708 :=
  step (c2256000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2262000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2262000 = 166913 :=
  step (c2259000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2265000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2265000 = 167123 :=
  step (c2262000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2268000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2268000 = 167329 :=
  step (c2265000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2271000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2271000 = 167544 :=
  step (c2268000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2274000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2274000 = 167762 :=
  step (c2271000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2277000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2277000 = 167964 :=
  step (c2274000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2280000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2280000 = 168164 :=
  step (c2277000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2283000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2283000 = 168356 :=
  step (c2280000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2286000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2286000 = 168554 :=
  step (c2283000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2289000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2289000 = 168758 :=
  step (c2286000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2292000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2292000 = 168965 :=
  step (c2289000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2295000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2295000 = 169165 :=
  step (c2292000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2298000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2298000 = 169370 :=
  step (c2295000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2301000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2301000 = 169584 :=
  step (c2298000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2304000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2304000 = 169789 :=
  step (c2301000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2307000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2307000 = 169980 :=
  step (c2304000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2310000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2310000 = 170201 :=
  step (c2307000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2313000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2313000 = 170397 :=
  step (c2310000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2316000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2316000 = 170596 :=
  step (c2313000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2319000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2319000 = 170793 :=
  step (c2316000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2322000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2322000 = 170986 :=
  step (c2319000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2325000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2325000 = 171189 :=
  step (c2322000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2328000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2328000 = 171406 :=
  step (c2325000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2331000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2331000 = 171597 :=
  step (c2328000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2334000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2334000 = 171806 :=
  step (c2331000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2337000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2337000 = 172011 :=
  step (c2334000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2340000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2340000 = 172206 :=
  step (c2337000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2343000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2343000 = 172417 :=
  step (c2340000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2346000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2346000 = 172619 :=
  step (c2343000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2349000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2349000 = 172813 :=
  step (c2346000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2352000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2352000 = 173011 :=
  step (c2349000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2355000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2355000 = 173215 :=
  step (c2352000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2358000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2358000 = 173421 :=
  step (c2355000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2361000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2361000 = 173627 :=
  step (c2358000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2364000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2364000 = 173837 :=
  step (c2361000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2367000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2367000 = 174047 :=
  step (c2364000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2370000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2370000 = 174254 :=
  step (c2367000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2373000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2373000 = 174457 :=
  step (c2370000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2376000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2376000 = 174646 :=
  step (c2373000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2379000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2379000 = 174850 :=
  step (c2376000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2382000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2382000 = 175066 :=
  step (c2379000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2385000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2385000 = 175265 :=
  step (c2382000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2388000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2388000 = 175477 :=
  step (c2385000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2391000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2391000 = 175689 :=
  step (c2388000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2394000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2394000 = 175884 :=
  step (c2391000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2397000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2397000 = 176080 :=
  step (c2394000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2400000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2400000 = 176302 :=
  step (c2397000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2403000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2403000 = 176493 :=
  step (c2400000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2406000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2406000 = 176704 :=
  step (c2403000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2409000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2409000 = 176896 :=
  step (c2406000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2412000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2412000 = 177090 :=
  step (c2409000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2415000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2415000 = 177309 :=
  step (c2412000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2418000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2418000 = 177519 :=
  step (c2415000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2421000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2421000 = 177719 :=
  step (c2418000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2424000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2424000 = 177927 :=
  step (c2421000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2427000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2427000 = 178128 :=
  step (c2424000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2430000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2430000 = 178326 :=
  step (c2427000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2433000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2433000 = 178522 :=
  step (c2430000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2436000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2436000 = 178732 :=
  step (c2433000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2439000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2439000 = 178919 :=
  step (c2436000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2442000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2442000 = 179131 :=
  step (c2439000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2445000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2445000 = 179337 :=
  step (c2442000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2448000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2448000 = 179536 :=
  step (c2445000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2451000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2451000 = 179744 :=
  step (c2448000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2454000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2454000 = 179961 :=
  step (c2451000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2457000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2457000 = 180159 :=
  step (c2454000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2460000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2460000 = 180371 :=
  step (c2457000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2463000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2463000 = 180572 :=
  step (c2460000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2466000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2466000 = 180784 :=
  step (c2463000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2469000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2469000 = 180977 :=
  step (c2466000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2472000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2472000 = 181178 :=
  step (c2469000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2475000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2475000 = 181378 :=
  step (c2472000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2478000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2478000 = 181577 :=
  step (c2475000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2481000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2481000 = 181778 :=
  step (c2478000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2484000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2484000 = 181974 :=
  step (c2481000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2487000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2487000 = 182191 :=
  step (c2484000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2490000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2490000 = 182398 :=
  step (c2487000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2493000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2493000 = 182587 :=
  step (c2490000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2496000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2496000 = 182792 :=
  step (c2493000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2499000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2499000 = 182999 :=
  step (c2496000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2502000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2502000 = 183201 :=
  step (c2499000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2505000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2505000 = 183415 :=
  step (c2502000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2508000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2508000 = 183613 :=
  step (c2505000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2511000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2511000 = 183815 :=
  step (c2508000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2514000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2514000 = 184023 :=
  step (c2511000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2517000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2517000 = 184223 :=
  step (c2514000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2520000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2520000 = 184423 :=
  step (c2517000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2523000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2523000 = 184625 :=
  step (c2520000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2526000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2526000 = 184848 :=
  step (c2523000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2529000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2529000 = 185042 :=
  step (c2526000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2532000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2532000 = 185265 :=
  step (c2529000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2535000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2535000 = 185461 :=
  step (c2532000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2538000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2538000 = 185651 :=
  step (c2535000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2541000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2541000 = 185858 :=
  step (c2538000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2544000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2544000 = 186053 :=
  step (c2541000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2547000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2547000 = 186258 :=
  step (c2544000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2550000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2550000 = 186462 :=
  step (c2547000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2553000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2553000 = 186662 :=
  step (c2550000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2556000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2556000 = 186870 :=
  step (c2553000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2559000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2559000 = 187062 :=
  step (c2556000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2562000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2562000 = 187280 :=
  step (c2559000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2565000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2565000 = 187478 :=
  step (c2562000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2568000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2568000 = 187680 :=
  step (c2565000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2571000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2571000 = 187886 :=
  step (c2568000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2574000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2574000 = 188085 :=
  step (c2571000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2577000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2577000 = 188303 :=
  step (c2574000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2580000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2580000 = 188511 :=
  step (c2577000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2583000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2583000 = 188726 :=
  step (c2580000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2586000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2586000 = 188931 :=
  step (c2583000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2589000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2589000 = 189130 :=
  step (c2586000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2592000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2592000 = 189335 :=
  step (c2589000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2595000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2595000 = 189540 :=
  step (c2592000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2598000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2598000 = 189747 :=
  step (c2595000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2601000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2601000 = 189943 :=
  step (c2598000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2604000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2604000 = 190138 :=
  step (c2601000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2607000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2607000 = 190335 :=
  step (c2604000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2610000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2610000 = 190533 :=
  step (c2607000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2613000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2613000 = 190740 :=
  step (c2610000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2616000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2616000 = 190957 :=
  step (c2613000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2619000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2619000 = 191158 :=
  step (c2616000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2622000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2622000 = 191346 :=
  step (c2619000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2625000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2625000 = 191557 :=
  step (c2622000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2628000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2628000 = 191751 :=
  step (c2625000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2631000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2631000 = 191955 :=
  step (c2628000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2634000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2634000 = 192179 :=
  step (c2631000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2637000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2637000 = 192370 :=
  step (c2634000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2640000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2640000 = 192567 :=
  step (c2637000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2643000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2643000 = 192771 :=
  step (c2640000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2646000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2646000 = 192990 :=
  step (c2643000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2649000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2649000 = 193190 :=
  step (c2646000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2652000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2652000 = 193397 :=
  step (c2649000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2655000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2655000 = 193598 :=
  step (c2652000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2658000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2658000 = 193812 :=
  step (c2655000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2661000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2661000 = 194015 :=
  step (c2658000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2664000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2664000 = 194204 :=
  step (c2661000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2667000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2667000 = 194419 :=
  step (c2664000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2670000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2670000 = 194613 :=
  step (c2667000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2673000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2673000 = 194795 :=
  step (c2670000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2676000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2676000 = 195007 :=
  step (c2673000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2679000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2679000 = 195201 :=
  step (c2676000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2682000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2682000 = 195412 :=
  step (c2679000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2685000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2685000 = 195615 :=
  step (c2682000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2688000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2688000 = 195822 :=
  step (c2685000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2691000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2691000 = 196027 :=
  step (c2688000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2694000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2694000 = 196229 :=
  step (c2691000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2697000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2697000 = 196436 :=
  step (c2694000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2700000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2700000 = 196645 :=
  step (c2697000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2703000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2703000 = 196841 :=
  step (c2700000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2706000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2706000 = 197051 :=
  step (c2703000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2709000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2709000 = 197260 :=
  step (c2706000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2712000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2712000 = 197453 :=
  step (c2709000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2715000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2715000 = 197663 :=
  step (c2712000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2718000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2718000 = 197869 :=
  step (c2715000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2721000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2721000 = 198079 :=
  step (c2718000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2724000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2724000 = 198279 :=
  step (c2721000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2727000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2727000 = 198464 :=
  step (c2724000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2730000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2730000 = 198664 :=
  step (c2727000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2733000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2733000 = 198868 :=
  step (c2730000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2736000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2736000 = 199056 :=
  step (c2733000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2739000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2739000 = 199246 :=
  step (c2736000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2742000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2742000 = 199461 :=
  step (c2739000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2745000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2745000 = 199667 :=
  step (c2742000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2748000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2748000 = 199871 :=
  step (c2745000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2751000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2751000 = 200064 :=
  step (c2748000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2754000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2754000 = 200262 :=
  step (c2751000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2757000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2757000 = 200463 :=
  step (c2754000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2760000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2760000 = 200664 :=
  step (c2757000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2763000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2763000 = 200879 :=
  step (c2760000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2766000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2766000 = 201080 :=
  step (c2763000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2769000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2769000 = 201285 :=
  step (c2766000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2772000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2772000 = 201484 :=
  step (c2769000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2775000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2775000 = 201687 :=
  step (c2772000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2778000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2778000 = 201884 :=
  step (c2775000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2781000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2781000 = 202078 :=
  step (c2778000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2784000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2784000 = 202281 :=
  step (c2781000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2787000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2787000 = 202490 :=
  step (c2784000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2790000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2790000 = 202678 :=
  step (c2787000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2793000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2793000 = 202883 :=
  step (c2790000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2796000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2796000 = 203084 :=
  step (c2793000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2799000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2799000 = 203284 :=
  step (c2796000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2802000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2802000 = 203492 :=
  step (c2799000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2805000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2805000 = 203709 :=
  step (c2802000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2808000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2808000 = 203899 :=
  step (c2805000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2811000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2811000 = 204123 :=
  step (c2808000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2814000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2814000 = 204344 :=
  step (c2811000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2817000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2817000 = 204535 :=
  step (c2814000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2820000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2820000 = 204747 :=
  step (c2817000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2823000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2823000 = 204962 :=
  step (c2820000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2826000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2826000 = 205161 :=
  step (c2823000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2829000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2829000 = 205340 :=
  step (c2826000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2832000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2832000 = 205551 :=
  step (c2829000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2835000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2835000 = 205774 :=
  step (c2832000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2838000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2838000 = 205983 :=
  step (c2835000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2841000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2841000 = 206178 :=
  step (c2838000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2844000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2844000 = 206389 :=
  step (c2841000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2847000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2847000 = 206577 :=
  step (c2844000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2850000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2850000 = 206789 :=
  step (c2847000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2853000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2853000 = 206987 :=
  step (c2850000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2856000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2856000 = 207192 :=
  step (c2853000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2859000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2859000 = 207380 :=
  step (c2856000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2862000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2862000 = 207581 :=
  step (c2859000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2865000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2865000 = 207780 :=
  step (c2862000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2868000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2868000 = 207993 :=
  step (c2865000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2871000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2871000 = 208182 :=
  step (c2868000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2874000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2874000 = 208392 :=
  step (c2871000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2877000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2877000 = 208580 :=
  step (c2874000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2880000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2880000 = 208769 :=
  step (c2877000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2883000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2883000 = 208974 :=
  step (c2880000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2886000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2886000 = 209175 :=
  step (c2883000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2889000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2889000 = 209376 :=
  step (c2886000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2892000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2892000 = 209578 :=
  step (c2889000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2895000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2895000 = 209778 :=
  step (c2892000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2898000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2898000 = 209970 :=
  step (c2895000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2901000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2901000 = 210179 :=
  step (c2898000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2904000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2904000 = 210374 :=
  step (c2901000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2907000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2907000 = 210579 :=
  step (c2904000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2910000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2910000 = 210790 :=
  step (c2907000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2913000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2913000 = 210982 :=
  step (c2910000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2916000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2916000 = 211178 :=
  step (c2913000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2919000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2919000 = 211384 :=
  step (c2916000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2922000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2922000 = 211590 :=
  step (c2919000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2925000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2925000 = 211793 :=
  step (c2922000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2928000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2928000 = 211989 :=
  step (c2925000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2931000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2931000 = 212195 :=
  step (c2928000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2934000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2934000 = 212384 :=
  step (c2931000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2937000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2937000 = 212594 :=
  step (c2934000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2940000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2940000 = 212804 :=
  step (c2937000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2943000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2943000 = 212984 :=
  step (c2940000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2946000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2946000 = 213182 :=
  step (c2943000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2949000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2949000 = 213380 :=
  step (c2946000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2952000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2952000 = 213595 :=
  step (c2949000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2955000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2955000 = 213787 :=
  step (c2952000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2958000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2958000 = 213972 :=
  step (c2955000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2961000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2961000 = 214181 :=
  step (c2958000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2964000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2964000 = 214387 :=
  step (c2961000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2967000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2967000 = 214593 :=
  step (c2964000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2970000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2970000 = 214799 :=
  step (c2967000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2973000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2973000 = 214992 :=
  step (c2970000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2976000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2976000 = 215194 :=
  step (c2973000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2979000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2979000 = 215386 :=
  step (c2976000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2982000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2982000 = 215604 :=
  step (c2979000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2985000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2985000 = 215808 :=
  step (c2982000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2988000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2988000 = 216009 :=
  step (c2985000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2991000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2991000 = 216198 :=
  step (c2988000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2994000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2994000 = 216408 :=
  step (c2991000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2997000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 2997000 = 216601 :=
  step (c2994000 h) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3000000 (h : Nat.primeCounting' 2000000 = 148933) :
    Nat.primeCounting' 3000000 = 216816 :=
  step (c2997000 h) (by decide)


theorem OMA.solution : OMA.R_oeis_a237612_R1_H1_R1.H3 := by
  intro h
  exact c3000000 h
