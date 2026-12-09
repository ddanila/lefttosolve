import OMAReductions.R_oeis_a059958_R1_H2_R1

private def witness : ℕ := 567969628457303709
private def cap : ℕ := witness*(witness+1)


private def allowed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201]

private def nonsquare (value : ℕ) : Bool :=
  decide ((4*value+1).sqrt^2 ≠ 4*value+1)

private def search (test : ℕ → Bool) (bound : ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => test (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else search test bound ps k (acc*p) && search test bound ps (k+1) acc

private abbrev reject := search nonsquare

private theorem filterSound {p mask value : ℕ} (hp : 0 < p)
    (accepted : ∀ r : Fin p, mask.testBit (r.val ^ 2 % p) = true)
    (excluded : mask.testBit (value % p) = false) :
    value.sqrt ^ 2 ≠ value := by
  intro equality
  have observed := accepted ⟨value.sqrt % p, Nat.mod_lt _ hp⟩
  have same : (value.sqrt % p) ^ 2 % p = value % p := by
    rw [← Nat.pow_mod, equality]
  change mask.testBit ((value.sqrt % p) ^ 2 % p) = true at observed
  rw [same, excluded] at observed
  contradiction

set_option maxHeartbeats 50000 in
set_option maxRecDepth 8192 in
private theorem bridge (verified : reject cap allowed 24 1 = true) : OMA.R_oeis_a059958_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a059958_R1_H2_R1.H2
  conv_lhs =>
    arg 0
    tactic =>
      refine show _ = reject from ?_
      funext bound xs k acc
      induction xs generalizing k acc with
      | nil => cases k <;> rfl
      | cons p ps ih =>
        cases k with
        | zero => rfl
        | succ k =>
          change (if bound < acc * (List.take (k + 1) (p :: ps)).prod then true
              else _ && _) = _
          rw [ih, ih]
          simp only [reject, search]
  change reject cap allowed 24 1 = true
  exact verified

private def mask1213 : ℕ := 98612726722087898337929594097478254639453494441963269800663001703357452711832559835622253556718224401946285802596696939142597435079585780331548492546230704251278864741891991333542314396890266492472136888801034199697088257246267962416869494469913723257183761296075747833142202415233992463540290026225481513153976732560021237782188652544566808488563484216813588922011
set_option maxRecDepth 8192 in
private theorem valid1213 : ∀ r : Fin 1213, mask1213.testBit (r.val ^ 2 % 1213) = true := by decide +kernel

private def mask1217 : ℕ := 1847040356833524904207437502148937874101839432295346936559642243007869834265468761103587078912708528393707627896830376122245730248882640972688832126244852371771081683148649511085517802553930697740854125798285592540099281985861613928741701105765529488244604678181155920561994948690983244242276664741824967753036849233358814483092842714773272310387852133394556841198359
set_option maxRecDepth 8192 in
private theorem valid1217 : ∀ r : Fin 1217, mask1217.testBit (r.val ^ 2 % 1217) = true := by decide +kernel

private def mask1223 : ℕ := 4659613462812167158706272175508304897469954207822335884402495522913561392423329263539260740306467467421140663131686901905633264715469360890717367286866123549177147577466755507139578021119330061026478925507027445774462375863772798414050692464850486742959708832234567362266036567686517436183984318023542149330911913276350273731756690262983886394992781233502624800013279
set_option maxRecDepth 8192 in
private theorem valid1223 : ∀ r : Fin 1223, mask1223.testBit (r.val ^ 2 % 1223) = true := by decide +kernel

private def mask1229 : ℕ := 5723551414955849595665103315045150070952901364274844694901439769519773590528609768504345834959797555628080965573535099812630660570377661563707003277510717326390026015465153540394764893313766813729705991347542303798964224201452594149818102587701735302372851707884514222462983216221449472699482943033415399984783203434760018061905341043772120119298084840743409916184691443
set_option maxRecDepth 8192 in
private theorem valid1229 : ∀ r : Fin 1229, mask1229.testBit (r.val ^ 2 % 1229) = true := by decide +kernel

private def mask1231 : ℕ := 5210269222643758248874259075317387097467996923606860910174739800958700950098899617372023182532587151964526075880766191068480761996195529649387020302506731044910918365134660540807190197721229902658730295999304351015676615870470645352354227528010991304983555484814769163530281530560828119577014341760163247451906695917491188993673264172976840032240170706418270416546918327
set_option maxRecDepth 8192 in
private theorem valid1231 : ∀ r : Fin 1231, mask1231.testBit (r.val ^ 2 % 1231) = true := by decide +kernel

private def mask1237 : ℕ := 1635827092785990993867510412577836554453971236224757439484746527596224711028971059984151106061601085331645648365107526882111658201352589714347891149284182414039216028400921537329285760542674312122516669883920226319839783570229352435535497715491294409974090959461838584028040171791266544992222306346290619534975542924434091545512631057400487241973466708780749411474586426907
set_option maxRecDepth 8192 in
private theorem valid1237 : ∀ r : Fin 1237, mask1237.testBit (r.val ^ 2 % 1237) = true := by decide +kernel

private def mask1249 : ℕ := 9612063300006987521571830310992437929024783199387417972294689294986047291791013072985881018206373586154993516768486087818544640510891269893438847207958000548986477544814096223855564625772824248617761726015319218849952487477689487842656734650897338378462007781529193493315816672288290131165186073691120781876457935478327600981516260735084972630248155095692221212663584692615039
set_option maxRecDepth 8192 in
private theorem valid1249 : ∀ r : Fin 1249, mask1249.testBit (r.val ^ 2 % 1249) = true := by decide +kernel

private def mask1259 : ℕ := 2691721850683247487273459729200524875764579020198370808168371901448330416856762487263947694715751048578920078790126956182317820568085133198114401730106780090358144360078779019553079015823440912416780348198590867458098258484792558237306571260846305833630046300980911181233563446547776101457863034260878161827097021270580321598452009202388460639944872069013646489950910191274005179
set_option maxRecDepth 8192 in
private theorem valid1259 : ∀ r : Fin 1259, mask1259.testBit (r.val ^ 2 % 1259) = true := by decide +kernel

private def mask1277 : ℕ := 1513787096360635857917450090449159855211648476774805726561936628202614382193470817196540148774714795846145278261303172196988509441808375928788576922597795064203016936841924912242289490149682849002737901894456464361156162034675434493616775624576577885352549137718183074910653867774889657586587451182055589918451457225653977588434212050185269914184937015312903919496256717301088393096787
set_option maxRecDepth 8192 in
private theorem valid1277 : ∀ r : Fin 1277, mask1277.testBit (r.val ^ 2 % 1277) = true := by decide +kernel

private def mask1279 : ℕ := 1472854769358758368391092232726157628668317827899201107518189053466373235584628580357195087417480059432066936355855207899136055177283044499051200024913112952852732058682528623936216139479847383180908656434056448922644039836839290873980715623141430582422686206457378651139515896062751451114929380050479084868065503954436900738171413531654985619113420717921018074178536891523097842632631
set_option maxRecDepth 8192 in
private theorem valid1279 : ∀ r : Fin 1279, mask1279.testBit (r.val ^ 2 % 1279) = true := by decide +kernel

private def mask1283 : ℕ := 51395193309149164034040242155251206394194956425484998336176846457351412938539865636687078571801886560507269574937132361594839173618603955725815052948702610596870225633258941282661676186803544011744304290720340831272874851301657390975783312807289846136660292514373412546398936102934486811294099770983446749599279375911830574402036076938837476130230862167017827404662045655950774357425691
set_option maxRecDepth 8192 in
private theorem valid1283 : ∀ r : Fin 1283, mask1283.testBit (r.val ^ 2 % 1283) = true := by decide +kernel

private def mask1289 : ℕ := 9149458323689300670589577265116574254546733640829218920679250355904548473250689658066842721614565295078323105012478578938770952600877525358516915624852656826068070845450451283444300210335443464292608837676660372537049594858036644691837443935768618582013842886298400186737077406258354809237206547355984020487240857886071397133995703402432621741565031585656984654835844753888334268621211575
set_option maxRecDepth 8192 in
private theorem valid1289 : ∀ r : Fin 1289, mask1289.testBit (r.val ^ 2 % 1289) = true := by decide +kernel

private def fast (v : ℕ) : Bool :=
  Bool.not (mask1213.testBit ((4 * v + 1) % 1213)) ||
  Bool.not (mask1217.testBit ((4 * v + 1) % 1217)) ||
  Bool.not (mask1223.testBit ((4 * v + 1) % 1223)) ||
  Bool.not (mask1229.testBit ((4 * v + 1) % 1229)) ||
  Bool.not (mask1231.testBit ((4 * v + 1) % 1231)) ||
  Bool.not (mask1237.testBit ((4 * v + 1) % 1237)) ||
  Bool.not (mask1249.testBit ((4 * v + 1) % 1249)) ||
  Bool.not (mask1259.testBit ((4 * v + 1) % 1259)) ||
  Bool.not (mask1277.testBit ((4 * v + 1) % 1277)) ||
  Bool.not (mask1279.testBit ((4 * v + 1) % 1279)) ||
  Bool.not (mask1283.testBit ((4 * v + 1) % 1283)) ||
  Bool.not (mask1289.testBit ((4 * v + 1) % 1289)) ||
  nonsquare v

private theorem fast_sound {v : ℕ} (h : fast v = true) : nonsquare v = true := by
  simp only [fast, Bool.or_eq_true] at h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact decide_eq_true (filterSound (by decide) valid1213 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1217 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1223 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1229 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1231 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1237 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1249 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1259 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1277 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1279 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1283 (by simpa using h))
  · exact decide_eq_true (filterSound (by decide) valid1289 (by simpa using h))
  · exact h

private theorem search_sound {bound : ℕ} {xs : List ℕ} {k acc : ℕ}
    (h : search fast bound xs k acc = true) : reject bound xs k acc = true := by
  induction xs generalizing k acc with
  | nil =>
    cases k with
    | zero =>
      simp only [search, List.all_eq_true] at h ⊢
      exact fun i hi => fast_sound (h i hi)
    | succ k => rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      simp only [search, List.all_eq_true] at h ⊢
      exact fun i hi => fast_sound (h i hi)
    | succ k =>
      simp only [search] at h ⊢
      split_ifs at h ⊢ with hp
      · rfl
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih hl, ih hr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard0 : search fast cap (allowed.drop 22) 2 3217644767340672907899084554130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard1 : search fast cap (allowed.drop 23) 2 3380563489737669004501569848010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard2 : search fast cap (allowed.drop 24) 2 3624941573333163149405297788830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard3 : search fast cap (allowed.drop 25) 2 3950779018127155342610268376590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard4 : search fast cap (allowed.drop 26) 2 4113697740524151439212753670470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard5 : search fast cap (allowed.drop 27) 2 4195157101722649487513996317410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard6 : search fast cap (allowed.drop 28) 2 4358075824119645584116481611290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard7 : search fast cap (allowed.drop 28) 3 40729680599249024150621323470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard8 : search fast cap (allowed.drop 23) 2 3658418023140765087063342712230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard9 : search fast cap (allowed.drop 24) 2 3922881976620820394561897607090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard10 : search fast cap (allowed.drop 25) 2 4275500581260894137893304133570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard11 : search fast cap (allowed.drop 26) 2 4451809883580931009559007396810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard12 : search fast cap (allowed.drop 27) 2 4539964534740949445391859028430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard13 : search fast cap (allowed.drop 27) 3 44077325580009217916425815810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard14 : search fast cap (allowed.drop 24) 2 4121508912145925224666297485930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard15 : search fast cap (allowed.drop 25) 2 4491981623350053334748661304890 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard16 : search fast cap (allowed.drop 26) 2 4677217978952117389789843214370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard17 : search fast cap (allowed.drop 27) 2 4769836156753149417310434169110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard18 : search fast cap (allowed.drop 27) 3 46309088900516013760295477370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard19 : search fast cap (allowed.drop 25) 2 4816703186483792130031697061870 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard20 : search fast cap (allowed.drop 26) 2 5015330122008896960136096940710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard21 : search fast cap (allowed.drop 26) 3 49656733881276207526099969710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard22 : search fast cap (allowed.drop 25) 3 54120260522289799213839292830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard23 : search fast cap (allowed.drop 26) 3 56352023842796595057708954390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard24 : search fast cap (allowed.drop 27) 3 57467905503049992979643785170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard25 : search fast cap (allowed.drop 27) 4 557940830126698960967415390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard26 : search fast cap (allowed.drop 23) 2 3761472051961631709234141098490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard27 : search fast cap (allowed.drop 24) 2 4033385694272111109901669370670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard28 : search fast cap (allowed.drop 25) 2 4395937217352750310791707066910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard29 : search fast cap (allowed.drop 26) 2 4577212978893069911236725915030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard30 : search fast cap (allowed.drop 27) 2 4667850859663229711459235339090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard31 : search fast cap (allowed.drop 27) 3 45318940385079900111254712030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard32 : search fast cap (allowed.drop 24) 2 4237607754741585090149855161590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard33 : search fast cap (allowed.drop 25) 2 4618516316965547794882426412070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard34 : search fast cap (allowed.drop 26) 2 4808970598077529147248712037310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard35 : search fast cap (allowed.drop 26) 3 47613570277995338091571406310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard36 : search fast cap (allowed.drop 25) 2 4952384966384744021018505429810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard37 : search fast cap (allowed.drop 26) 2 5156607026854218001266691220730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard38 : search fast cap (allowed.drop 26) 3 51055515117368495062046447730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard39 : search fast cap (allowed.drop 25) 3 55644774903199371022679836290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard40 : search fast cap (allowed.drop 26) 3 57939404796114809002996530570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard41 : search fast cap (allowed.drop 27) 3 59086719742572527993154877710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard42 : search fast cap (allowed.drop 27) 4 573657473228859495079173570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard43 : search fast cap (allowed.drop 24) 2 4585904282528564686600528188570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard44 : search fast cap (allowed.drop 25) 2 4998120397812031175283721733610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard45 : search fast cap (allowed.drop 25) 3 51527014410433311085399193130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard46 : search fast cap (allowed.drop 25) 2 5359430306087599693978930533630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard47 : search fast cap (allowed.drop 25) 3 55251858825645357669885881790 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard48 : search fast cap (allowed.drop 25) 3 60218318045928086449201466670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard49 : search fast cap (allowed.drop 26) 3 62701547656069450838859259110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard50 : search fast cap (allowed.drop 26) 4 620807402535341097414448110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard51 : search fast cap (allowed.drop 24) 3 58049421297829932741778837830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard52 : search fast cap (allowed.drop 25) 3 63267346807747230066882553590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard53 : search fast cap (allowed.drop 26) 3 65876309562705878729434411470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard54 : search fast cap (allowed.drop 26) 4 652240688739662165637964470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard55 : search fast cap (allowed.drop 25) 3 67840889950475945493404183970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard56 : search fast cap (allowed.drop 25) 4 699390618046143767973239010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard57 : search fast cap (allowed.drop 25) 4 762257190454785904420271730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard58 : search fast cap (allowed.drop 25) 5 7858321551080267055879090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard59 : search fast cap (allowed.drop 23) 2 3986037547601132109785433104370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard60 : search fast cap (allowed.drop 24) 2 4274184840198804310492813810710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard61 : search fast cap (allowed.drop 25) 2 4658381230329033911435988085830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard62 : search fast cap (allowed.drop 26) 2 4850479425394148711907575223390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard63 : search fast cap (allowed.drop 26) 3 48024548766278700117896784390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard64 : search fast cap (allowed.drop 24) 2 4490599262487351364188652484670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard65 : search fast cap (allowed.drop 25) 2 4894248634396326767711227988910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard66 : search fast cap (allowed.drop 26) 2 5096073320350814469472515741030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard67 : search fast cap (allowed.drop 26) 3 50456171488621925440321938030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard68 : search fast cap (allowed.drop 25) 2 5248049740497266052124087843530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard69 : search fast cap (allowed.drop 25) 3 54103605572136763423959668490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard70 : search fast cap (allowed.drop 25) 3 58966851016823214068809975770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard71 : search fast cap (allowed.drop 26) 3 61398473739166439391235129410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard72 : search fast cap (allowed.drop 26) 4 607905680585806330606288410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard73 : search fast cap (allowed.drop 24) 2 4859689612828777503711007483410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard74 : search fast cap (allowed.drop 25) 2 5296515645442600200673794672930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard75 : search fast cap (allowed.drop 25) 3 54603254076727837120348398690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard76 : search fast cap (allowed.drop 24) 3 58550477262997319321819367270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard77 : search fast cap (allowed.drop 25) 3 63813441511356628923780658710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard78 : search fast cap (allowed.drop 26) 3 66444923635536283724761304430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard79 : search fast cap (allowed.drop 26) 4 657870531044913700245161430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard80 : search fast cap (allowed.drop 24) 3 61515058390237689920392499790 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard81 : search fast cap (allowed.drop 25) 3 67044501841045572160427780670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard82 : search fast cap (allowed.drop 25) 4 691180431350985280004410110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard83 : search fast cap (allowed.drop 25) 3 71891092335578987015398463610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard84 : search fast cap (allowed.drop 25) 4 741145281810092649643283130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard85 : search fast cap (allowed.drop 24) 5 8327475076517894939812170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard86 : search fast cap (allowed.drop 24) 2 4996582277978883912266247130830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard87 : search fast cap (allowed.drop 25) 2 5445713269257884713368831142590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard88 : search fast cap (allowed.drop 25) 3 56141373909875100137823001470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard89 : search fast cap (allowed.drop 24) 3 60199786481673300147786110010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard90 : search fast cap (allowed.drop 25) 3 65611003244070900161070254730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard91 : search fast cap (allowed.drop 25) 4 676402095299700001660518090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard92 : search fast cap (allowed.drop 24) 3 63247876936441568509699330770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard93 : search fast cap (allowed.drop 25) 3 68933079357694743207200394210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard94 : search fast cap (allowed.drop 25) 4 710650302656646837187632930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard95 : search fast cap (allowed.drop 24) 4 762022613692067090478305190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard96 : search fast cap (allowed.drop 24) 5 8562051839236708881778710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard97 : search fast cap (allowed.drop 24) 3 68446332575053204277619823710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard98 : search fast cap (allowed.drop 24) 4 769059916573631508737301390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard99 : search fast cap (allowed.drop 24) 4 824654609337990412983371370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard100 : search fast cap (allowed.drop 24) 5 9265782127393150707678330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard101 : search fast cap (allowed.drop 24) 4 866409273101939294653415490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard102 : search fast cap (allowed.drop 24) 5 9734935652830778591611410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard103 : search fast cap (allowed.drop 23) 6 117288381359406970983270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard104 : search fast cap (allowed.drop 23) 2 4378106814578292645174164229390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard105 : search fast cap (allowed.drop 24) 2 4694596463824916209885549595370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard106 : search fast cap (allowed.drop 25) 2 5116582662820414296167396750010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard107 : search fast cap (allowed.drop 25) 3 52748274874437260785230894330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard108 : search fast cap (allowed.drop 24) 2 4932297550600861334436716663490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard109 : search fast cap (allowed.drop 25) 2 5375650139418916285846758610770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard110 : search fast cap (allowed.drop 25) 3 55419073602256868926255243410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard111 : search fast cap (allowed.drop 24) 3 59425271693986281137791767030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard112 : search fast cap (allowed.drop 25) 3 64766869149625497419840465190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard113 : search fast cap (allowed.drop 25) 4 667699681954902035256087270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard114 : search fast cap (allowed.drop 24) 2 5337691869828329389321926252270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard115 : search fast cap (allowed.drop 24) 3 59974065953127296509235126430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard116 : search fast cap (allowed.drop 24) 3 64309540600341317943637665690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard117 : search fast cap (allowed.drop 25) 3 70090173463293346522841051370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard118 : search fast cap (allowed.drop 25) 4 722579107869003572400423210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard119 : search fast cap (allowed.drop 24) 3 67565719871244675814201598130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard120 : search fast cap (allowed.drop 25) 3 73639043005738579258174775490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard121 : search fast cap (allowed.drop 25) 4 759165391811737930496647170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard122 : search fast cap (allowed.drop 24) 4 814044817725839467640983110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard123 : search fast cap (allowed.drop 24) 5 9146570985683589524055990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard124 : search fast cap (allowed.drop 24) 2 5488049387288282329866205865010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard125 : search fast cap (allowed.drop 24) 3 61663476261666093594002313090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard126 : search fast cap (allowed.drop 24) 3 66121076955280509998388022470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard127 : search fast cap (allowed.drop 25) 3 72064544546766398537568968310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard128 : search fast cap (allowed.drop 25) 4 742933448935736067397618230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard129 : search fast cap (allowed.drop 24) 3 69468979585927624428686150190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard130 : search fast cap (allowed.drop 24) 4 780550332426153083468383710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard131 : search fast cap (allowed.drop 24) 4 836975657661778607574531930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard132 : search fast cap (allowed.drop 24) 5 9404220872604254017691370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard133 : search fast cap (allowed.drop 24) 3 75178758729976470272139806370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard134 : search fast cap (allowed.drop 24) 4 844705154269398542383593330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard135 : search fast cap (allowed.drop 23) 5 10177170533366247498597510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard136 : search fast cap (allowed.drop 23) 5 10692470307207576485868270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard137 : search fast cap (allowed.drop 23) 6 128824943460332246817690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard138 : search fast cap (allowed.drop 23) 3 65344877829526755898121854170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard139 : search fast cap (allowed.drop 24) 3 70068603937685316565455964110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard140 : search fast cap (allowed.drop 24) 4 787287684693093444555684990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard141 : search fast cap (allowed.drop 24) 3 73616381352251661708010696470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard142 : search fast cap (allowed.drop 24) 4 827150352272490580988884230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard143 : search fast cap (allowed.drop 24) 4 886944353641586285638683090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard144 : search fast cap (allowed.drop 24) 5 9965666894849284108299810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard145 : search fast cap (allowed.drop 23) 4 895135312733243231481121290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard146 : search fast cap (allowed.drop 23) 5 10784762804014978692543630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard147 : search fast cap (allowed.drop 22) 6 136515984860949097373970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard148 : search fast cap (allowed.drop 23) 4 920350391965165576029885270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard149 : search fast cap (allowed.drop 23) 5 11088558939339344289516690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard150 : search fast cap (allowed.drop 22) 6 140361505561257522652110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard151 : search fast cap (allowed.drop 21) 7 1922760350154212639070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard152 : search fast cap (allowed.drop 23) 2 4526517215072472056874983355810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard153 : search fast cap (allowed.drop 24) 2 4853735327005421844118958056230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard154 : search fast cap (allowed.drop 25) 2 5290026142916021560444257656790 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard155 : search fast cap (allowed.drop 25) 3 54536351988824964540662450070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard156 : search fast cap (allowed.drop 24) 2 5099494077739873583061690109710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard157 : search fast cap (allowed.drop 24) 3 57297686266740152618670675390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard158 : search fast cap (allowed.drop 24) 3 61439687683612934735683013370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard159 : search fast cap (allowed.drop 25) 3 66962356239443310891699464010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard160 : search fast cap (allowed.drop 25) 4 690333569478797019502056330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard161 : search fast cap (allowed.drop 24) 2 5518630577280137165231144091330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard162 : search fast cap (allowed.drop 24) 3 62007085137979069272260045970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard163 : search fast cap (allowed.drop 24) 3 66489525027471532111218603510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard164 : search fast cap (allowed.drop 25) 3 72466111546794815896496680230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard165 : search fast cap (allowed.drop 25) 4 747073314915410473159759590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard166 : search fast cap (allowed.drop 24) 3 69856083256710597028242330270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard167 : search fast cap (allowed.drop 24) 4 784899811873152775598228430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard168 : search fast cap (allowed.drop 24) 4 841639557309766229255931690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard169 : search fast cap (allowed.drop 24) 5 9456624239435575609617210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard170 : search fast cap (allowed.drop 23) 3 63753763592570028970070188110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard171 : search fast cap (allowed.drop 24) 3 68362469394442561184774057130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard172 : search fast cap (allowed.drop 24) 4 768117633645422035783978170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard173 : search fast cap (allowed.drop 24) 3 71823860249857374409319579010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard174 : search fast cap (allowed.drop 24) 4 807009665728734543924939090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard175 : search fast cap (allowed.drop 24) 4 865347713853703306136380470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard176 : search fast cap (allowed.drop 24) 5 9723008020828127035240230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard177 : search fast cap (allowed.drop 24) 3 77727191229297706552551325230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard178 : search fast cap (allowed.drop 24) 4 873339227295479848905071070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard179 : search fast cap (allowed.drop 23) 5 10522159365005781312109290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard180 : search fast cap (allowed.drop 22) 6 133191890696275712811510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard181 : search fast cap (allowed.drop 23) 3 67559958433917493386193781430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard182 : search fast cap (allowed.drop 24) 3 72443810850827191703268030690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard183 : search fast cap (allowed.drop 24) 4 813975402818283052845708210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard184 : search fast cap (allowed.drop 24) 3 76111851906565277359129703130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard185 : search fast cap (allowed.drop 24) 4 855189347264778397293592170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard186 : search fast cap (allowed.drop 23) 5 10303486111623836111970990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard187 : search fast cap (allowed.drop 23) 4 925478882656404018988955910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard188 : search fast cap (allowed.drop 23) 5 11150347983812096614324770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard189 : search fast cap (allowed.drop 22) 6 141143645364710083725630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard190 : search fast cap (allowed.drop 23) 4 951548710336866104030898330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard191 : search fast cap (allowed.drop 23) 5 11464442293215254265432510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard192 : search fast cap (allowed.drop 22) 6 145119522698927269182690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard193 : search fast cap (allowed.drop 21) 7 1987938667108592728530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard194 : search fast cap (allowed.drop 23) 3 74205200247089705850409563210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard195 : search fast cap (allowed.drop 23) 4 894038557193851877715777870 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard196 : search fast cap (allowed.drop 23) 4 939306332241641846207715990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard197 : search fast cap (allowed.drop 23) 5 11316943761947492122984530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard198 : search fast cap (allowed.drop 23) 4 1016509592425886381512459770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard199 : search fast cap (allowed.drop 23) 5 12247103523203450379668190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard200 : search fast cap (allowed.drop 22) 6 155026626875993042780610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard201 : search fast cap (allowed.drop 22) 5 12592092354842984193179970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard202 : search fast cap (allowed.drop 22) 6 159393574111936508774430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard203 : search fast cap (allowed.drop 21) 7 2183473617971732996910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard204 : search fast cap (allowed.drop 22) 5 13343859062594804145011610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard205 : search fast cap (allowed.drop 22) 6 168909608387276001835590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard206 : search fast cap (allowed.drop 21) 7 2313830251880493175830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard207 : search fast cap (allowed.drop 20) 8 32589158477190044730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard208 : search fast cap (allowed.drop 23) 2 5038953126212751912370264490430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard209 : search fast cap (allowed.drop 24) 2 5403214797987167713264500477690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard210 : search fast cap (allowed.drop 24) 3 60710278629069300149039331210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard211 : search fast cap (allowed.drop 23) 3 63784216787503188764180563170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard212 : search fast cap (allowed.drop 24) 3 68395124025154021686892411110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard213 : search fast cap (allowed.drop 24) 4 768484539608472153785307990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard214 : search fast cap (allowed.drop 23) 3 69026755153599341265346088910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard215 : search fast cap (allowed.drop 24) 3 74016641068317365935130143530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard216 : search fast cap (allowed.drop 24) 4 831647652453004111630675770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard217 : search fast cap (allowed.drop 24) 3 77764319097092928767288631810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard218 : search fast cap (allowed.drop 24) 4 873756394349358750194254290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard219 : search fast cap (allowed.drop 23) 5 10527185474088659640894630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard220 : search fast cap (allowed.drop 23) 3 70971170791728900174229077330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard221 : search fast cap (allowed.drop 24) 3 76101616873058700186823950390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard222 : search fast cap (allowed.drop 24) 4 855074346888300002099145510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard223 : search fast cap (allowed.drop 23) 4 898369250528213926256064270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard224 : search fast cap (allowed.drop 23) 5 10823725909978481039229690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard225 : search fast cap (allowed.drop 23) 4 972207819064779454441494210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard226 : search fast cap (allowed.drop 23) 5 11713347217647945234234870 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard227 : search fast cap (allowed.drop 22) 6 148270217944910699167530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard228 : search fast cap (allowed.drop 23) 3 75208255615115700184630813290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard229 : search fast cap (allowed.drop 23) 4 906123561627900002224467630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard230 : search fast cap (allowed.drop 23) 4 952003235634375951704187510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard231 : search fast cap (allowed.drop 23) 5 11469918501618987369929970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard232 : search fast cap (allowed.drop 23) 4 1030250076919393153214120730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard233 : search fast cap (allowed.drop 23) 5 12412651529149315098965310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard234 : search fast cap (allowed.drop 22) 6 157122171255054621505890 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard235 : search fast cap (allowed.drop 22) 5 12762303684900000031330530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard236 : search fast cap (allowed.drop 22) 6 161548147910126582675070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard237 : search fast cap (allowed.drop 21) 7 2212988327535980584590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard238 : search fast cap (allowed.drop 23) 3 82605788954307408399512532630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard239 : search fast cap (allowed.drop 23) 4 995250469329004920476054610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard240 : search fast cap (allowed.drop 22) 5 12598107206696264816152590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard241 : search fast cap (allowed.drop 21) 6 172576811050633764604830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard242 : search fast cap (allowed.drop 21) 6 177438129671778377692290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard243 : search fast cap (allowed.drop 21) 7 2430659310572306543730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard244 : search fast cap (allowed.drop 19) 8 36278497172720993190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard245 : search fast cap (allowed.drop 23) 3 85405985190046642582546855770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard246 : search fast cap (allowed.drop 23) 4 1028987773374055934729480190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard247 : search fast cap (allowed.drop 22) 5 13025161688279189047208610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard248 : search fast cap (allowed.drop 21) 6 178426872442180671879570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard249 : search fast cap (allowed.drop 20) 7 2513054541439164392670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard250 : search fast cap (allowed.drop 19) 8 37508276737897976010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard251 : search fast cap (allowed.drop 18) 9 614889782588491410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard252 : search fast cap (allowed.drop 23) 2 5682223738069698965013276978570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard253 : search fast cap (allowed.drop 23) 3 68460526964695168253172011790 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard254 : search fast cap (allowed.drop 23) 3 71926882760375936265990847830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard255 : search fast cap (allowed.drop 24) 3 77126416453897088285219101890 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard256 : search fast cap (allowed.drop 24) 4 866588948920192003204709010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard257 : search fast cap (allowed.drop 23) 3 77838681343420533767305164090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard258 : search fast cap (allowed.drop 23) 4 937815437872536551413315230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard259 : search fast cap (allowed.drop 23) 4 985299763840766250219052710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard260 : search fast cap (allowed.drop 23) 5 11871081492057424701434370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard261 : search fast cap (allowed.drop 23) 3 80031320254502802324130661670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard262 : search fast cap (allowed.drop 23) 4 964232774150636172579887490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard263 : search fast cap (allowed.drop 23) 4 1013054686765858257267476730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard264 : search fast cap (allowed.drop 23) 5 12205478153805521171897310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard265 : search fast cap (allowed.drop 22) 5 13208668139049810583286130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard266 : search fast cap (allowed.drop 22) 6 167198330874048235231470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard267 : search fast cap (allowed.drop 23) 3 84809309523428342761392193710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard268 : search fast cap (allowed.drop 23) 4 1021798909920823406763761370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard269 : search fast cap (allowed.drop 22) 5 12934163416719283629921030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard270 : search fast cap (allowed.drop 21) 6 177180320776976488081110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard271 : search fast cap (allowed.drop 20) 7 2495497475732063212410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard272 : search fast cap (allowed.drop 22) 4 1122303720732707676281508390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard273 : search fast cap (allowed.drop 22) 5 14206376211806426282044410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard274 : search fast cap (allowed.drop 21) 6 194607893312416798384170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard275 : search fast cap (allowed.drop 20) 7 2740956243836856315270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard276 : search fast cap (allowed.drop 19) 8 40909794684132183810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard277 : search fast cap (allowed.drop 22) 4 1160347914655850309375796810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard278 : search fast cap (allowed.drop 22) 5 14687948286782915308554390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard279 : search fast cap (allowed.drop 21) 6 201204771051820757651430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard280 : search fast cap (allowed.drop 20) 7 2833870014814376868330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard281 : search fast cap (allowed.drop 19) 8 42296567385289206990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard282 : search fast cap (allowed.drop 18) 9 693386350578511590 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard283 : search fast cap (allowed.drop 21) 5 16350734885286641569900170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard284 : search fast cap (allowed.drop 21) 6 223982669661460843423290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard285 : search fast cap (allowed.drop 20) 7 3154685488189589343990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard286 : search fast cap (allowed.drop 19) 8 47084858032680437970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard287 : search fast cap (allowed.drop 18) 9 771882918568531770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard288 : search fast cap (allowed.drop 17) 10 13082761331670030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard289 : search fast cap (allowed.drop 22) 3 74828948077690067625560105910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard290 : search fast cap (allowed.drop 23) 3 78617755575294628011664415070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard291 : search fast cap (allowed.drop 23) 4 947201874401140096526077290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard292 : search fast cap (allowed.drop 23) 3 85079488910250350861938202610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard293 : search fast cap (allowed.drop 23) 4 1025054083256028323637809670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard294 : search fast cap (allowed.drop 22) 5 12975368142481371185288730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard295 : search fast cap (allowed.drop 23) 3 87476094231665853703119560430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard296 : search fast cap (allowed.drop 23) 4 1053928846164648839796621210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard297 : search fast cap (allowed.drop 22) 5 13340871470438592908817990 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard298 : search fast cap (allowed.drop 21) 6 182751663978610861764630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard299 : search fast cap (allowed.drop 22) 4 1116849971308806979485971730 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard300 : search fast cap (allowed.drop 22) 5 14137341408972240246657870 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard301 : search fast cap (allowed.drop 21) 6 193662211081811510228190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard302 : search fast cap (allowed.drop 20) 7 2727636775800162115890 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard303 : search fast cap (allowed.drop 22) 4 1226704066847378157796067310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard304 : search fast cap (allowed.drop 22) 5 15527899580346558959443890 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard305 : search fast cap (allowed.drop 21) 6 212710953155432314512930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard306 : search fast cap (allowed.drop 20) 7 2995928917682145274830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard307 : search fast cap (allowed.drop 19) 8 44715356980330526490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard308 : search fast cap (allowed.drop 21) 5 16054269057646442314001310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard309 : search fast cap (allowed.drop 21) 6 219921493940362223479470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard310 : search fast cap (allowed.drop 20) 7 3097485830145946809570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard311 : search fast cap (allowed.drop 19) 8 46231131793223086710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard312 : search fast cap (allowed.drop 18) 9 757887406446280110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard313 : search fast cap (allowed.drop 19) 7 3448144603370016259710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard314 : search fast cap (allowed.drop 19) 8 51464844826418153130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard315 : search fast cap (allowed.drop 18) 9 843685980760953330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard316 : search fast cap (allowed.drop 17) 10 14299762385778870 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard317 : search fast cap (allowed.drop 15) 11 304250263527210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard318 : search fast cap (allowed.drop 22) 3 78479140666845680680465476930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard319 : search fast cap (allowed.drop 23) 3 82452768042382170841501703610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard320 : search fast cap (allowed.drop 23) 4 993406843884122540259056670 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard321 : search fast cap (allowed.drop 22) 4 1075056721463639461376239410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard322 : search fast cap (allowed.drop 22) 5 13608312929919486852863790 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard323 : search fast cap (allowed.drop 22) 4 1105340009392192685640358830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard324 : search fast cap (allowed.drop 22) 5 13991645688508768172662770 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard325 : search fast cap (allowed.drop 21) 6 191666379294640659899490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard326 : search fast cap (allowed.drop 22) 4 1171330457714114637021872790 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard327 : search fast cap (allowed.drop 22) 5 14826967819166008063568010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard328 : search fast cap (allowed.drop 21) 6 203109148207753535117370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard329 : search fast cap (allowed.drop 20) 7 2860692228278218804470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard330 : search fast cap (allowed.drop 21) 5 16285358096461025250148470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard331 : search fast cap (allowed.drop 21) 6 223087097211794866440390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard332 : search fast cap (allowed.drop 20) 7 3142071791715420654090 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard333 : search fast cap (allowed.drop 19) 8 46896593906200308270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard334 : search fast cap (allowed.drop 21) 5 16837404133629195597611130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard335 : search fast cap (allowed.drop 21) 6 230649371693550624624810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard336 : search fast cap (allowed.drop 20) 7 3248582699909163727110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard337 : search fast cap (allowed.drop 19) 8 48486308953868115330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard338 : search fast cap (allowed.drop 18) 9 794857523833903530 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard339 : search fast cap (allowed.drop 16) 10 14997311770451010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard340 : search fast cap (allowed.drop 15) 11 319091739796830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard341 : search fast cap (allowed.drop 14) 12 7420738134810 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard342 : search fast cap (allowed.drop 22) 3 86963372090288456970245528490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard343 : search fast cap (allowed.drop 22) 4 1100802178358081733800576310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard344 : search fast cap (allowed.drop 22) 4 1191279069729978862606103130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard345 : search fast cap (allowed.drop 22) 5 15079481895316188134254470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard346 : search fast cap (allowed.drop 22) 4 1224836226623781084087965190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard347 : search fast cap (allowed.drop 22) 5 15504256033212418785923610 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard348 : search fast cap (allowed.drop 21) 6 212387068948115325834570 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard349 : search fast cap (allowed.drop 21) 5 16429883259075846773142930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard350 : search fast cap (allowed.drop 21) 6 225066893959943106481410 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard351 : search fast cap (allowed.drop 20) 7 3169956252956945161710 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard352 : search fast cap (allowed.drop 19) 7 3481755228657628292370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard353 : search fast cap (allowed.drop 19) 8 51966495950113855110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard354 : search fast cap (allowed.drop 17) 9 880788066951082290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard355 : search fast cap (allowed.drop 16) 10 16618642772661930 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard356 : search fast cap (allowed.drop 15) 11 353588144099190 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard357 : search fast cap (allowed.drop 14) 12 8222980095330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard358 : search fast cap (allowed.drop 13) 13 200560490130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard359 : search fast cap (allowed.drop 21) 4 1313860664491904004858752370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard360 : search fast cap (allowed.drop 21) 5 17998091294409643902174690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard361 : search fast cap (allowed.drop 20) 6 253494243583234421157390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard362 : search fast cap (allowed.drop 19) 7 3783496172884095838170 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard363 : search fast cap (allowed.drop 18) 8 62024527424329439970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard364 : search fast cap (allowed.drop 17) 9 1051263176683549830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard365 : search fast cap (allowed.drop 16) 10 19835154277048110 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard366 : search fast cap (allowed.drop 15) 11 422024559086130 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard367 : search fast cap (allowed.drop 14) 12 9814524629910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard368 : search fast cap (allowed.drop 13) 13 239378649510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard369 : search fast cap (allowed.drop 12) 14 6469693230 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard370 : search fast cap (allowed.drop 21) 4 1404471744801690487952459430 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard371 : search fast cap (allowed.drop 21) 5 19239338969886171067841910 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard372 : search fast cap (allowed.drop 20) 6 270976605209664381237210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard373 : search fast cap (allowed.drop 19) 7 4044426943427826585630 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard374 : search fast cap (allowed.drop 18) 8 66302081039800435830 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard375 : search fast cap (allowed.drop 17) 9 1123764085420346370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard376 : search fast cap (allowed.drop 16) 10 21203095951327290 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard377 : search fast cap (allowed.drop 15) 11 451129701092070 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard378 : search fast cap (allowed.drop 14) 12 10491388397490 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard379 : search fast cap (allowed.drop 13) 13 255887521890 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard380 : search fast cap (allowed.drop 12) 14 6915878970 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard381 : search fast cap (allowed.drop 11) 15 223092870 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard382 : search fast cap (allowed.drop 13) 12 13228272327270 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard383 : search fast cap (allowed.drop 13) 13 322640788470 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard384 : search fast cap (allowed.drop 12) 14 8720021310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard385 : search fast cap (allowed.drop 11) 15 281291010 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard386 : search fast cap (allowed.drop 10) 16 9699690 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard387 : search fast cap (allowed.drop 8) 17 510510 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard388 : search fast cap (allowed.drop 7) 18 30030 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard389 : search fast cap (allowed.drop 6) 19 2310 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard390 : search fast cap (allowed.drop 5) 20 210 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard391 : search fast cap (allowed.drop 4) 21 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard392 : search fast cap (allowed.drop 3) 22 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard393 : search fast cap (allowed.drop 2) 23 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def shard394 : search fast cap (allowed.drop 1) 24 1 = true := by decide +kernel

private theorem joinAt {i k a p b : ℕ}
    (suffix : allowed.drop i = p :: allowed.drop (i+1))
    (mul : a * p = b)
    (guard : ¬ cap < a * ((p :: allowed.drop (i+1)).take (k+1)).prod)
    (left : search fast cap (allowed.drop (i+1)) k b = true)
    (right : search fast cap (allowed.drop (i+1)) (k+1) a = true) :
    search fast cap (allowed.drop i) (k+1) a = true := by
  rw [suffix, search, if_neg guard, mul]
  exact Bool.and_eq_true_iff.mpr ⟨left, right⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H2 := by
  apply bridge
  apply search_sound
  change search fast cap (allowed.drop 0) 24 1 = true
  exact
  (joinAt (i := 0) (k := 23) (a := 1) (p := 2) (b := 2) rfl rfl (by decide +kernel)
    (joinAt (i := 1) (k := 22) (a := 2) (p := 3) (b := 6) rfl rfl (by decide +kernel)
      (joinAt (i := 2) (k := 21) (a := 6) (p := 5) (b := 30) rfl rfl (by decide +kernel)
        (joinAt (i := 3) (k := 20) (a := 30) (p := 7) (b := 210) rfl rfl (by decide +kernel)
          (joinAt (i := 4) (k := 19) (a := 210) (p := 11) (b := 2310) rfl rfl (by decide +kernel)
            (joinAt (i := 5) (k := 18) (a := 2310) (p := 13) (b := 30030) rfl rfl (by decide +kernel)
              (joinAt (i := 6) (k := 17) (a := 30030) (p := 17) (b := 510510) rfl rfl (by decide +kernel)
                (joinAt (i := 7) (k := 16) (a := 510510) (p := 19) (b := 9699690) rfl rfl (by decide +kernel)
                  (joinAt (i := 8) (k := 15) (a := 9699690) (p := 23) (b := 223092870) rfl rfl (by decide +kernel)
                    (joinAt (i := 9) (k := 14) (a := 223092870) (p := 29) (b := 6469693230) rfl rfl (by decide +kernel)
                      (joinAt (i := 10) (k := 13) (a := 6469693230) (p := 31) (b := 200560490130) rfl rfl (by decide +kernel)
                        (joinAt (i := 11) (k := 12) (a := 200560490130) (p := 37) (b := 7420738134810) rfl rfl (by decide +kernel)
                          (joinAt (i := 12) (k := 11) (a := 7420738134810) (p := 41) (b := 304250263527210) rfl rfl (by decide +kernel)
                            (joinAt (i := 13) (k := 10) (a := 304250263527210) (p := 43) (b := 13082761331670030) rfl rfl (by decide +kernel)
                              (joinAt (i := 14) (k := 9) (a := 13082761331670030) (p := 47) (b := 614889782588491410) rfl rfl (by decide +kernel)
                                (joinAt (i := 15) (k := 8) (a := 614889782588491410) (p := 53) (b := 32589158477190044730) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 7) (a := 32589158477190044730) (p := 59) (b := 1922760350154212639070) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 6) (a := 1922760350154212639070) (p := 61) (b := 117288381359406970983270) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 5) (a := 117288381359406970983270) (p := 67) (b := 7858321551080267055879090) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 4) (a := 7858321551080267055879090) (p := 71) (b := 557940830126698960967415390) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 3) (a := 557940830126698960967415390) (p := 73) (b := 40729680599249024150621323470) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 2) (a := 40729680599249024150621323470) (p := 79) (b := 3217644767340672907899084554130) rfl rfl (by decide +kernel)
                                              shard0
                                              (joinAt (i := 22) (k := 2) (a := 40729680599249024150621323470) (p := 83) (b := 3380563489737669004501569848010) rfl rfl (by decide +kernel)
                                                shard1
                                                (joinAt (i := 23) (k := 2) (a := 40729680599249024150621323470) (p := 89) (b := 3624941573333163149405297788830) rfl rfl (by decide +kernel)
                                                  shard2
                                                  (joinAt (i := 24) (k := 2) (a := 40729680599249024150621323470) (p := 97) (b := 3950779018127155342610268376590) rfl rfl (by decide +kernel)
                                                    shard3
                                                    (joinAt (i := 25) (k := 2) (a := 40729680599249024150621323470) (p := 101) (b := 4113697740524151439212753670470) rfl rfl (by decide +kernel)
                                                      shard4
                                                      (joinAt (i := 26) (k := 2) (a := 40729680599249024150621323470) (p := 103) (b := 4195157101722649487513996317410) rfl rfl (by decide +kernel)
                                                        shard5
                                                        (joinAt (i := 27) (k := 2) (a := 40729680599249024150621323470) (p := 107) (b := 4358075824119645584116481611290) rfl rfl (by decide +kernel)
                                                          shard6
                                                          shard7)))))))
                                            (joinAt (i := 21) (k := 3) (a := 557940830126698960967415390) (p := 79) (b := 44077325580009217916425815810) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 44077325580009217916425815810) (p := 83) (b := 3658418023140765087063342712230) rfl rfl (by decide +kernel)
                                                shard8
                                                (joinAt (i := 23) (k := 2) (a := 44077325580009217916425815810) (p := 89) (b := 3922881976620820394561897607090) rfl rfl (by decide +kernel)
                                                  shard9
                                                  (joinAt (i := 24) (k := 2) (a := 44077325580009217916425815810) (p := 97) (b := 4275500581260894137893304133570) rfl rfl (by decide +kernel)
                                                    shard10
                                                    (joinAt (i := 25) (k := 2) (a := 44077325580009217916425815810) (p := 101) (b := 4451809883580931009559007396810) rfl rfl (by decide +kernel)
                                                      shard11
                                                      (joinAt (i := 26) (k := 2) (a := 44077325580009217916425815810) (p := 103) (b := 4539964534740949445391859028430) rfl rfl (by decide +kernel)
                                                        shard12
                                                        shard13)))))
                                              (joinAt (i := 22) (k := 3) (a := 557940830126698960967415390) (p := 83) (b := 46309088900516013760295477370) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 46309088900516013760295477370) (p := 89) (b := 4121508912145925224666297485930) rfl rfl (by decide +kernel)
                                                  shard14
                                                  (joinAt (i := 24) (k := 2) (a := 46309088900516013760295477370) (p := 97) (b := 4491981623350053334748661304890) rfl rfl (by decide +kernel)
                                                    shard15
                                                    (joinAt (i := 25) (k := 2) (a := 46309088900516013760295477370) (p := 101) (b := 4677217978952117389789843214370) rfl rfl (by decide +kernel)
                                                      shard16
                                                      (joinAt (i := 26) (k := 2) (a := 46309088900516013760295477370) (p := 103) (b := 4769836156753149417310434169110) rfl rfl (by decide +kernel)
                                                        shard17
                                                        shard18))))
                                                (joinAt (i := 23) (k := 3) (a := 557940830126698960967415390) (p := 89) (b := 49656733881276207526099969710) rfl rfl (by decide +kernel)
                                                  (joinAt (i := 24) (k := 2) (a := 49656733881276207526099969710) (p := 97) (b := 4816703186483792130031697061870) rfl rfl (by decide +kernel)
                                                    shard19
                                                    (joinAt (i := 25) (k := 2) (a := 49656733881276207526099969710) (p := 101) (b := 5015330122008896960136096940710) rfl rfl (by decide +kernel)
                                                      shard20
                                                      shard21))
                                                  (joinAt (i := 24) (k := 3) (a := 557940830126698960967415390) (p := 97) (b := 54120260522289799213839292830) rfl rfl (by decide +kernel)
                                                    shard22
                                                    (joinAt (i := 25) (k := 3) (a := 557940830126698960967415390) (p := 101) (b := 56352023842796595057708954390) rfl rfl (by decide +kernel)
                                                      shard23
                                                      (joinAt (i := 26) (k := 3) (a := 557940830126698960967415390) (p := 103) (b := 57467905503049992979643785170) rfl rfl (by decide +kernel)
                                                        shard24
                                                        shard25)))))))
                                          (joinAt (i := 20) (k := 4) (a := 7858321551080267055879090) (p := 73) (b := 573657473228859495079173570) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 573657473228859495079173570) (p := 79) (b := 45318940385079900111254712030) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 45318940385079900111254712030) (p := 83) (b := 3761472051961631709234141098490) rfl rfl (by decide +kernel)
                                                shard26
                                                (joinAt (i := 23) (k := 2) (a := 45318940385079900111254712030) (p := 89) (b := 4033385694272111109901669370670) rfl rfl (by decide +kernel)
                                                  shard27
                                                  (joinAt (i := 24) (k := 2) (a := 45318940385079900111254712030) (p := 97) (b := 4395937217352750310791707066910) rfl rfl (by decide +kernel)
                                                    shard28
                                                    (joinAt (i := 25) (k := 2) (a := 45318940385079900111254712030) (p := 101) (b := 4577212978893069911236725915030) rfl rfl (by decide +kernel)
                                                      shard29
                                                      (joinAt (i := 26) (k := 2) (a := 45318940385079900111254712030) (p := 103) (b := 4667850859663229711459235339090) rfl rfl (by decide +kernel)
                                                        shard30
                                                        shard31)))))
                                              (joinAt (i := 22) (k := 3) (a := 573657473228859495079173570) (p := 83) (b := 47613570277995338091571406310) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 47613570277995338091571406310) (p := 89) (b := 4237607754741585090149855161590) rfl rfl (by decide +kernel)
                                                  shard32
                                                  (joinAt (i := 24) (k := 2) (a := 47613570277995338091571406310) (p := 97) (b := 4618516316965547794882426412070) rfl rfl (by decide +kernel)
                                                    shard33
                                                    (joinAt (i := 25) (k := 2) (a := 47613570277995338091571406310) (p := 101) (b := 4808970598077529147248712037310) rfl rfl (by decide +kernel)
                                                      shard34
                                                      shard35)))
                                                (joinAt (i := 23) (k := 3) (a := 573657473228859495079173570) (p := 89) (b := 51055515117368495062046447730) rfl rfl (by decide +kernel)
                                                  (joinAt (i := 24) (k := 2) (a := 51055515117368495062046447730) (p := 97) (b := 4952384966384744021018505429810) rfl rfl (by decide +kernel)
                                                    shard36
                                                    (joinAt (i := 25) (k := 2) (a := 51055515117368495062046447730) (p := 101) (b := 5156607026854218001266691220730) rfl rfl (by decide +kernel)
                                                      shard37
                                                      shard38))
                                                  (joinAt (i := 24) (k := 3) (a := 573657473228859495079173570) (p := 97) (b := 55644774903199371022679836290) rfl rfl (by decide +kernel)
                                                    shard39
                                                    (joinAt (i := 25) (k := 3) (a := 573657473228859495079173570) (p := 101) (b := 57939404796114809002996530570) rfl rfl (by decide +kernel)
                                                      shard40
                                                      (joinAt (i := 26) (k := 3) (a := 573657473228859495079173570) (p := 103) (b := 59086719742572527993154877710) rfl rfl (by decide +kernel)
                                                        shard41
                                                        shard42))))))
                                            (joinAt (i := 21) (k := 4) (a := 7858321551080267055879090) (p := 79) (b := 620807402535341097414448110) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 620807402535341097414448110) (p := 83) (b := 51527014410433311085399193130) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 51527014410433311085399193130) (p := 89) (b := 4585904282528564686600528188570) rfl rfl (by decide +kernel)
                                                  shard43
                                                  (joinAt (i := 24) (k := 2) (a := 51527014410433311085399193130) (p := 97) (b := 4998120397812031175283721733610) rfl rfl (by decide +kernel)
                                                    shard44
                                                    shard45))
                                                (joinAt (i := 23) (k := 3) (a := 620807402535341097414448110) (p := 89) (b := 55251858825645357669885881790) rfl rfl (by decide +kernel)
                                                  (joinAt (i := 24) (k := 2) (a := 55251858825645357669885881790) (p := 97) (b := 5359430306087599693978930533630) rfl rfl (by decide +kernel)
                                                    shard46
                                                    shard47)
                                                  (joinAt (i := 24) (k := 3) (a := 620807402535341097414448110) (p := 97) (b := 60218318045928086449201466670) rfl rfl (by decide +kernel)
                                                    shard48
                                                    (joinAt (i := 25) (k := 3) (a := 620807402535341097414448110) (p := 101) (b := 62701547656069450838859259110) rfl rfl (by decide +kernel)
                                                      shard49
                                                      shard50))))
                                              (joinAt (i := 22) (k := 4) (a := 7858321551080267055879090) (p := 83) (b := 652240688739662165637964470) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 652240688739662165637964470) (p := 89) (b := 58049421297829932741778837830) rfl rfl (by decide +kernel)
                                                  shard51
                                                  (joinAt (i := 24) (k := 3) (a := 652240688739662165637964470) (p := 97) (b := 63267346807747230066882553590) rfl rfl (by decide +kernel)
                                                    shard52
                                                    (joinAt (i := 25) (k := 3) (a := 652240688739662165637964470) (p := 101) (b := 65876309562705878729434411470) rfl rfl (by decide +kernel)
                                                      shard53
                                                      shard54)))
                                                (joinAt (i := 23) (k := 4) (a := 7858321551080267055879090) (p := 89) (b := 699390618046143767973239010) rfl rfl (by decide +kernel)
                                                  (joinAt (i := 24) (k := 3) (a := 699390618046143767973239010) (p := 97) (b := 67840889950475945493404183970) rfl rfl (by decide +kernel)
                                                    shard55
                                                    shard56)
                                                  (joinAt (i := 24) (k := 4) (a := 7858321551080267055879090) (p := 97) (b := 762257190454785904420271730) rfl rfl (by decide +kernel)
                                                    shard57
                                                    shard58))))))
                                        (joinAt (i := 19) (k := 5) (a := 117288381359406970983270) (p := 71) (b := 8327475076517894939812170) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 8327475076517894939812170) (p := 73) (b := 607905680585806330606288410) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 607905680585806330606288410) (p := 79) (b := 48024548766278700117896784390) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 48024548766278700117896784390) (p := 83) (b := 3986037547601132109785433104370) rfl rfl (by decide +kernel)
                                                shard59
                                                (joinAt (i := 23) (k := 2) (a := 48024548766278700117896784390) (p := 89) (b := 4274184840198804310492813810710) rfl rfl (by decide +kernel)
                                                  shard60
                                                  (joinAt (i := 24) (k := 2) (a := 48024548766278700117896784390) (p := 97) (b := 4658381230329033911435988085830) rfl rfl (by decide +kernel)
                                                    shard61
                                                    (joinAt (i := 25) (k := 2) (a := 48024548766278700117896784390) (p := 101) (b := 4850479425394148711907575223390) rfl rfl (by decide +kernel)
                                                      shard62
                                                      shard63))))
                                              (joinAt (i := 22) (k := 3) (a := 607905680585806330606288410) (p := 83) (b := 50456171488621925440321938030) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 50456171488621925440321938030) (p := 89) (b := 4490599262487351364188652484670) rfl rfl (by decide +kernel)
                                                  shard64
                                                  (joinAt (i := 24) (k := 2) (a := 50456171488621925440321938030) (p := 97) (b := 4894248634396326767711227988910) rfl rfl (by decide +kernel)
                                                    shard65
                                                    (joinAt (i := 25) (k := 2) (a := 50456171488621925440321938030) (p := 101) (b := 5096073320350814469472515741030) rfl rfl (by decide +kernel)
                                                      shard66
                                                      shard67)))
                                                (joinAt (i := 23) (k := 3) (a := 607905680585806330606288410) (p := 89) (b := 54103605572136763423959668490) rfl rfl (by decide +kernel)
                                                  (joinAt (i := 24) (k := 2) (a := 54103605572136763423959668490) (p := 97) (b := 5248049740497266052124087843530) rfl rfl (by decide +kernel)
                                                    shard68
                                                    shard69)
                                                  (joinAt (i := 24) (k := 3) (a := 607905680585806330606288410) (p := 97) (b := 58966851016823214068809975770) rfl rfl (by decide +kernel)
                                                    shard70
                                                    (joinAt (i := 25) (k := 3) (a := 607905680585806330606288410) (p := 101) (b := 61398473739166439391235129410) rfl rfl (by decide +kernel)
                                                      shard71
                                                      shard72)))))
                                            (joinAt (i := 21) (k := 4) (a := 8327475076517894939812170) (p := 79) (b := 657870531044913700245161430) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 657870531044913700245161430) (p := 83) (b := 54603254076727837120348398690) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 54603254076727837120348398690) (p := 89) (b := 4859689612828777503711007483410) rfl rfl (by decide +kernel)
                                                  shard73
                                                  (joinAt (i := 24) (k := 2) (a := 54603254076727837120348398690) (p := 97) (b := 5296515645442600200673794672930) rfl rfl (by decide +kernel)
                                                    shard74
                                                    shard75))
                                                (joinAt (i := 23) (k := 3) (a := 657870531044913700245161430) (p := 89) (b := 58550477262997319321819367270) rfl rfl (by decide +kernel)
                                                  shard76
                                                  (joinAt (i := 24) (k := 3) (a := 657870531044913700245161430) (p := 97) (b := 63813441511356628923780658710) rfl rfl (by decide +kernel)
                                                    shard77
                                                    (joinAt (i := 25) (k := 3) (a := 657870531044913700245161430) (p := 101) (b := 66444923635536283724761304430) rfl rfl (by decide +kernel)
                                                      shard78
                                                      shard79))))
                                              (joinAt (i := 22) (k := 4) (a := 8327475076517894939812170) (p := 83) (b := 691180431350985280004410110) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 691180431350985280004410110) (p := 89) (b := 61515058390237689920392499790) rfl rfl (by decide +kernel)
                                                  shard80
                                                  (joinAt (i := 24) (k := 3) (a := 691180431350985280004410110) (p := 97) (b := 67044501841045572160427780670) rfl rfl (by decide +kernel)
                                                    shard81
                                                    shard82))
                                                (joinAt (i := 23) (k := 4) (a := 8327475076517894939812170) (p := 89) (b := 741145281810092649643283130) rfl rfl (by decide +kernel)
                                                  (joinAt (i := 24) (k := 3) (a := 741145281810092649643283130) (p := 97) (b := 71891092335578987015398463610) rfl rfl (by decide +kernel)
                                                    shard83
                                                    shard84)
                                                  shard85))))
                                          (joinAt (i := 20) (k := 5) (a := 117288381359406970983270) (p := 73) (b := 8562051839236708881778710) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 8562051839236708881778710) (p := 79) (b := 676402095299700001660518090) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 676402095299700001660518090) (p := 83) (b := 56141373909875100137823001470) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 56141373909875100137823001470) (p := 89) (b := 4996582277978883912266247130830) rfl rfl (by decide +kernel)
                                                  shard86
                                                  (joinAt (i := 24) (k := 2) (a := 56141373909875100137823001470) (p := 97) (b := 5445713269257884713368831142590) rfl rfl (by decide +kernel)
                                                    shard87
                                                    shard88))
                                                (joinAt (i := 23) (k := 3) (a := 676402095299700001660518090) (p := 89) (b := 60199786481673300147786110010) rfl rfl (by decide +kernel)
                                                  shard89
                                                  (joinAt (i := 24) (k := 3) (a := 676402095299700001660518090) (p := 97) (b := 65611003244070900161070254730) rfl rfl (by decide +kernel)
                                                    shard90
                                                    shard91)))
                                              (joinAt (i := 22) (k := 4) (a := 8562051839236708881778710) (p := 83) (b := 710650302656646837187632930) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 710650302656646837187632930) (p := 89) (b := 63247876936441568509699330770) rfl rfl (by decide +kernel)
                                                  shard92
                                                  (joinAt (i := 24) (k := 3) (a := 710650302656646837187632930) (p := 97) (b := 68933079357694743207200394210) rfl rfl (by decide +kernel)
                                                    shard93
                                                    shard94))
                                                (joinAt (i := 23) (k := 4) (a := 8562051839236708881778710) (p := 89) (b := 762022613692067090478305190) rfl rfl (by decide +kernel)
                                                  shard95
                                                  shard96)))
                                            (joinAt (i := 21) (k := 5) (a := 117288381359406970983270) (p := 79) (b := 9265782127393150707678330) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 9265782127393150707678330) (p := 83) (b := 769059916573631508737301390) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 769059916573631508737301390) (p := 89) (b := 68446332575053204277619823710) rfl rfl (by decide +kernel)
                                                  shard97
                                                  shard98)
                                                (joinAt (i := 23) (k := 4) (a := 9265782127393150707678330) (p := 89) (b := 824654609337990412983371370) rfl rfl (by decide +kernel)
                                                  shard99
                                                  shard100))
                                              (joinAt (i := 22) (k := 5) (a := 117288381359406970983270) (p := 83) (b := 9734935652830778591611410) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 4) (a := 9734935652830778591611410) (p := 89) (b := 866409273101939294653415490) rfl rfl (by decide +kernel)
                                                  shard101
                                                  shard102)
                                                shard103)))))
                                      (joinAt (i := 18) (k := 6) (a := 1922760350154212639070) (p := 67) (b := 128824943460332246817690) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 128824943460332246817690) (p := 71) (b := 9146570985683589524055990) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 9146570985683589524055990) (p := 73) (b := 667699681954902035256087270) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 667699681954902035256087270) (p := 79) (b := 52748274874437260785230894330) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 52748274874437260785230894330) (p := 83) (b := 4378106814578292645174164229390) rfl rfl (by decide +kernel)
                                                shard104
                                                (joinAt (i := 23) (k := 2) (a := 52748274874437260785230894330) (p := 89) (b := 4694596463824916209885549595370) rfl rfl (by decide +kernel)
                                                  shard105
                                                  (joinAt (i := 24) (k := 2) (a := 52748274874437260785230894330) (p := 97) (b := 5116582662820414296167396750010) rfl rfl (by decide +kernel)
                                                    shard106
                                                    shard107)))
                                              (joinAt (i := 22) (k := 3) (a := 667699681954902035256087270) (p := 83) (b := 55419073602256868926255243410) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 55419073602256868926255243410) (p := 89) (b := 4932297550600861334436716663490) rfl rfl (by decide +kernel)
                                                  shard108
                                                  (joinAt (i := 24) (k := 2) (a := 55419073602256868926255243410) (p := 97) (b := 5375650139418916285846758610770) rfl rfl (by decide +kernel)
                                                    shard109
                                                    shard110))
                                                (joinAt (i := 23) (k := 3) (a := 667699681954902035256087270) (p := 89) (b := 59425271693986281137791767030) rfl rfl (by decide +kernel)
                                                  shard111
                                                  (joinAt (i := 24) (k := 3) (a := 667699681954902035256087270) (p := 97) (b := 64766869149625497419840465190) rfl rfl (by decide +kernel)
                                                    shard112
                                                    shard113))))
                                            (joinAt (i := 21) (k := 4) (a := 9146570985683589524055990) (p := 79) (b := 722579107869003572400423210) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 722579107869003572400423210) (p := 83) (b := 59974065953127296509235126430) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 59974065953127296509235126430) (p := 89) (b := 5337691869828329389321926252270) rfl rfl (by decide +kernel)
                                                  shard114
                                                  shard115)
                                                (joinAt (i := 23) (k := 3) (a := 722579107869003572400423210) (p := 89) (b := 64309540600341317943637665690) rfl rfl (by decide +kernel)
                                                  shard116
                                                  (joinAt (i := 24) (k := 3) (a := 722579107869003572400423210) (p := 97) (b := 70090173463293346522841051370) rfl rfl (by decide +kernel)
                                                    shard117
                                                    shard118)))
                                              (joinAt (i := 22) (k := 4) (a := 9146570985683589524055990) (p := 83) (b := 759165391811737930496647170) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 759165391811737930496647170) (p := 89) (b := 67565719871244675814201598130) rfl rfl (by decide +kernel)
                                                  shard119
                                                  (joinAt (i := 24) (k := 3) (a := 759165391811737930496647170) (p := 97) (b := 73639043005738579258174775490) rfl rfl (by decide +kernel)
                                                    shard120
                                                    shard121))
                                                (joinAt (i := 23) (k := 4) (a := 9146570985683589524055990) (p := 89) (b := 814044817725839467640983110) rfl rfl (by decide +kernel)
                                                  shard122
                                                  shard123))))
                                          (joinAt (i := 20) (k := 5) (a := 128824943460332246817690) (p := 73) (b := 9404220872604254017691370) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 9404220872604254017691370) (p := 79) (b := 742933448935736067397618230) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 742933448935736067397618230) (p := 83) (b := 61663476261666093594002313090) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 61663476261666093594002313090) (p := 89) (b := 5488049387288282329866205865010) rfl rfl (by decide +kernel)
                                                  shard124
                                                  shard125)
                                                (joinAt (i := 23) (k := 3) (a := 742933448935736067397618230) (p := 89) (b := 66121076955280509998388022470) rfl rfl (by decide +kernel)
                                                  shard126
                                                  (joinAt (i := 24) (k := 3) (a := 742933448935736067397618230) (p := 97) (b := 72064544546766398537568968310) rfl rfl (by decide +kernel)
                                                    shard127
                                                    shard128)))
                                              (joinAt (i := 22) (k := 4) (a := 9404220872604254017691370) (p := 83) (b := 780550332426153083468383710) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 780550332426153083468383710) (p := 89) (b := 69468979585927624428686150190) rfl rfl (by decide +kernel)
                                                  shard129
                                                  shard130)
                                                (joinAt (i := 23) (k := 4) (a := 9404220872604254017691370) (p := 89) (b := 836975657661778607574531930) rfl rfl (by decide +kernel)
                                                  shard131
                                                  shard132)))
                                            (joinAt (i := 21) (k := 5) (a := 128824943460332246817690) (p := 79) (b := 10177170533366247498597510) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 10177170533366247498597510) (p := 83) (b := 844705154269398542383593330) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 844705154269398542383593330) (p := 89) (b := 75178758729976470272139806370) rfl rfl (by decide +kernel)
                                                  shard133
                                                  shard134)
                                                shard135)
                                              (joinAt (i := 22) (k := 5) (a := 128824943460332246817690) (p := 83) (b := 10692470307207576485868270) rfl rfl (by decide +kernel)
                                                shard136
                                                shard137))))
                                        (joinAt (i := 19) (k := 6) (a := 1922760350154212639070) (p := 71) (b := 136515984860949097373970) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 136515984860949097373970) (p := 73) (b := 9965666894849284108299810) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 9965666894849284108299810) (p := 79) (b := 787287684693093444555684990) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 787287684693093444555684990) (p := 83) (b := 65344877829526755898121854170) rfl rfl (by decide +kernel)
                                                shard138
                                                (joinAt (i := 23) (k := 3) (a := 787287684693093444555684990) (p := 89) (b := 70068603937685316565455964110) rfl rfl (by decide +kernel)
                                                  shard139
                                                  shard140))
                                              (joinAt (i := 22) (k := 4) (a := 9965666894849284108299810) (p := 83) (b := 827150352272490580988884230) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 827150352272490580988884230) (p := 89) (b := 73616381352251661708010696470) rfl rfl (by decide +kernel)
                                                  shard141
                                                  shard142)
                                                (joinAt (i := 23) (k := 4) (a := 9965666894849284108299810) (p := 89) (b := 886944353641586285638683090) rfl rfl (by decide +kernel)
                                                  shard143
                                                  shard144)))
                                            (joinAt (i := 21) (k := 5) (a := 136515984860949097373970) (p := 79) (b := 10784762804014978692543630) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 10784762804014978692543630) (p := 83) (b := 895135312733243231481121290) rfl rfl (by decide +kernel)
                                                shard145
                                                shard146)
                                              shard147))
                                          (joinAt (i := 20) (k := 6) (a := 1922760350154212639070) (p := 73) (b := 140361505561257522652110) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 5) (a := 140361505561257522652110) (p := 79) (b := 11088558939339344289516690) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 11088558939339344289516690) (p := 83) (b := 920350391965165576029885270) rfl rfl (by decide +kernel)
                                                shard148
                                                shard149)
                                              shard150)
                                            shard151))))
                                    (joinAt (i := 17) (k := 7) (a := 32589158477190044730) (p := 61) (b := 1987938667108592728530) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 1987938667108592728530) (p := 67) (b := 133191890696275712811510) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 133191890696275712811510) (p := 71) (b := 9456624239435575609617210) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 9456624239435575609617210) (p := 73) (b := 690333569478797019502056330) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 690333569478797019502056330) (p := 79) (b := 54536351988824964540662450070) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 54536351988824964540662450070) (p := 83) (b := 4526517215072472056874983355810) rfl rfl (by decide +kernel)
                                                shard152
                                                (joinAt (i := 23) (k := 2) (a := 54536351988824964540662450070) (p := 89) (b := 4853735327005421844118958056230) rfl rfl (by decide +kernel)
                                                  shard153
                                                  (joinAt (i := 24) (k := 2) (a := 54536351988824964540662450070) (p := 97) (b := 5290026142916021560444257656790) rfl rfl (by decide +kernel)
                                                    shard154
                                                    shard155)))
                                              (joinAt (i := 22) (k := 3) (a := 690333569478797019502056330) (p := 83) (b := 57297686266740152618670675390) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 57297686266740152618670675390) (p := 89) (b := 5099494077739873583061690109710) rfl rfl (by decide +kernel)
                                                  shard156
                                                  shard157)
                                                (joinAt (i := 23) (k := 3) (a := 690333569478797019502056330) (p := 89) (b := 61439687683612934735683013370) rfl rfl (by decide +kernel)
                                                  shard158
                                                  (joinAt (i := 24) (k := 3) (a := 690333569478797019502056330) (p := 97) (b := 66962356239443310891699464010) rfl rfl (by decide +kernel)
                                                    shard159
                                                    shard160))))
                                            (joinAt (i := 21) (k := 4) (a := 9456624239435575609617210) (p := 79) (b := 747073314915410473159759590) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 747073314915410473159759590) (p := 83) (b := 62007085137979069272260045970) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 2) (a := 62007085137979069272260045970) (p := 89) (b := 5518630577280137165231144091330) rfl rfl (by decide +kernel)
                                                  shard161
                                                  shard162)
                                                (joinAt (i := 23) (k := 3) (a := 747073314915410473159759590) (p := 89) (b := 66489525027471532111218603510) rfl rfl (by decide +kernel)
                                                  shard163
                                                  (joinAt (i := 24) (k := 3) (a := 747073314915410473159759590) (p := 97) (b := 72466111546794815896496680230) rfl rfl (by decide +kernel)
                                                    shard164
                                                    shard165)))
                                              (joinAt (i := 22) (k := 4) (a := 9456624239435575609617210) (p := 83) (b := 784899811873152775598228430) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 784899811873152775598228430) (p := 89) (b := 69856083256710597028242330270) rfl rfl (by decide +kernel)
                                                  shard166
                                                  shard167)
                                                (joinAt (i := 23) (k := 4) (a := 9456624239435575609617210) (p := 89) (b := 841639557309766229255931690) rfl rfl (by decide +kernel)
                                                  shard168
                                                  shard169))))
                                          (joinAt (i := 20) (k := 5) (a := 133191890696275712811510) (p := 73) (b := 9723008020828127035240230) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 9723008020828127035240230) (p := 79) (b := 768117633645422035783978170) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 768117633645422035783978170) (p := 83) (b := 63753763592570028970070188110) rfl rfl (by decide +kernel)
                                                shard170
                                                (joinAt (i := 23) (k := 3) (a := 768117633645422035783978170) (p := 89) (b := 68362469394442561184774057130) rfl rfl (by decide +kernel)
                                                  shard171
                                                  shard172))
                                              (joinAt (i := 22) (k := 4) (a := 9723008020828127035240230) (p := 83) (b := 807009665728734543924939090) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 807009665728734543924939090) (p := 89) (b := 71823860249857374409319579010) rfl rfl (by decide +kernel)
                                                  shard173
                                                  shard174)
                                                (joinAt (i := 23) (k := 4) (a := 9723008020828127035240230) (p := 89) (b := 865347713853703306136380470) rfl rfl (by decide +kernel)
                                                  shard175
                                                  shard176)))
                                            (joinAt (i := 21) (k := 5) (a := 133191890696275712811510) (p := 79) (b := 10522159365005781312109290) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 10522159365005781312109290) (p := 83) (b := 873339227295479848905071070) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 873339227295479848905071070) (p := 89) (b := 77727191229297706552551325230) rfl rfl (by decide +kernel)
                                                  shard177
                                                  shard178)
                                                shard179)
                                              shard180)))
                                        (joinAt (i := 19) (k := 6) (a := 1987938667108592728530) (p := 71) (b := 141143645364710083725630) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 141143645364710083725630) (p := 73) (b := 10303486111623836111970990) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 10303486111623836111970990) (p := 79) (b := 813975402818283052845708210) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 813975402818283052845708210) (p := 83) (b := 67559958433917493386193781430) rfl rfl (by decide +kernel)
                                                shard181
                                                (joinAt (i := 23) (k := 3) (a := 813975402818283052845708210) (p := 89) (b := 72443810850827191703268030690) rfl rfl (by decide +kernel)
                                                  shard182
                                                  shard183))
                                              (joinAt (i := 22) (k := 4) (a := 10303486111623836111970990) (p := 83) (b := 855189347264778397293592170) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 855189347264778397293592170) (p := 89) (b := 76111851906565277359129703130) rfl rfl (by decide +kernel)
                                                  shard184
                                                  shard185)
                                                shard186))
                                            (joinAt (i := 21) (k := 5) (a := 141143645364710083725630) (p := 79) (b := 11150347983812096614324770) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 11150347983812096614324770) (p := 83) (b := 925478882656404018988955910) rfl rfl (by decide +kernel)
                                                shard187
                                                shard188)
                                              shard189))
                                          (joinAt (i := 20) (k := 6) (a := 1987938667108592728530) (p := 73) (b := 145119522698927269182690) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 5) (a := 145119522698927269182690) (p := 79) (b := 11464442293215254265432510) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 11464442293215254265432510) (p := 83) (b := 951548710336866104030898330) rfl rfl (by decide +kernel)
                                                shard190
                                                shard191)
                                              shard192)
                                            shard193)))
                                      (joinAt (i := 18) (k := 7) (a := 32589158477190044730) (p := 67) (b := 2183473617971732996910) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 2183473617971732996910) (p := 71) (b := 155026626875993042780610) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 155026626875993042780610) (p := 73) (b := 11316943761947492122984530) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 11316943761947492122984530) (p := 79) (b := 894038557193851877715777870) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 894038557193851877715777870) (p := 83) (b := 74205200247089705850409563210) rfl rfl (by decide +kernel)
                                                shard194
                                                shard195)
                                              (joinAt (i := 22) (k := 4) (a := 11316943761947492122984530) (p := 83) (b := 939306332241641846207715990) rfl rfl (by decide +kernel)
                                                shard196
                                                shard197))
                                            (joinAt (i := 21) (k := 5) (a := 155026626875993042780610) (p := 79) (b := 12247103523203450379668190) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 12247103523203450379668190) (p := 83) (b := 1016509592425886381512459770) rfl rfl (by decide +kernel)
                                                shard198
                                                shard199)
                                              shard200))
                                          (joinAt (i := 20) (k := 6) (a := 2183473617971732996910) (p := 73) (b := 159393574111936508774430) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 5) (a := 159393574111936508774430) (p := 79) (b := 12592092354842984193179970) rfl rfl (by decide +kernel)
                                              shard201
                                              shard202)
                                            shard203))
                                        (joinAt (i := 19) (k := 7) (a := 32589158477190044730) (p := 71) (b := 2313830251880493175830) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 6) (a := 2313830251880493175830) (p := 73) (b := 168909608387276001835590) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 5) (a := 168909608387276001835590) (p := 79) (b := 13343859062594804145011610) rfl rfl (by decide +kernel)
                                              shard204
                                              shard205)
                                            shard206)
                                          shard207))))
                                  (joinAt (i := 16) (k := 8) (a := 614889782588491410) (p := 59) (b := 36278497172720993190) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 36278497172720993190) (p := 61) (b := 2212988327535980584590) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 2212988327535980584590) (p := 67) (b := 148270217944910699167530) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 148270217944910699167530) (p := 71) (b := 10527185474088659640894630) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 10527185474088659640894630) (p := 73) (b := 768484539608472153785307990) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 768484539608472153785307990) (p := 79) (b := 60710278629069300149039331210) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 60710278629069300149039331210) (p := 83) (b := 5038953126212751912370264490430) rfl rfl (by decide +kernel)
                                                shard208
                                                (joinAt (i := 23) (k := 2) (a := 60710278629069300149039331210) (p := 89) (b := 5403214797987167713264500477690) rfl rfl (by decide +kernel)
                                                  shard209
                                                  shard210))
                                              (joinAt (i := 22) (k := 3) (a := 768484539608472153785307990) (p := 83) (b := 63784216787503188764180563170) rfl rfl (by decide +kernel)
                                                shard211
                                                (joinAt (i := 23) (k := 3) (a := 768484539608472153785307990) (p := 89) (b := 68395124025154021686892411110) rfl rfl (by decide +kernel)
                                                  shard212
                                                  shard213)))
                                            (joinAt (i := 21) (k := 4) (a := 10527185474088659640894630) (p := 79) (b := 831647652453004111630675770) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 831647652453004111630675770) (p := 83) (b := 69026755153599341265346088910) rfl rfl (by decide +kernel)
                                                shard214
                                                (joinAt (i := 23) (k := 3) (a := 831647652453004111630675770) (p := 89) (b := 74016641068317365935130143530) rfl rfl (by decide +kernel)
                                                  shard215
                                                  shard216))
                                              (joinAt (i := 22) (k := 4) (a := 10527185474088659640894630) (p := 83) (b := 873756394349358750194254290) rfl rfl (by decide +kernel)
                                                (joinAt (i := 23) (k := 3) (a := 873756394349358750194254290) (p := 89) (b := 77764319097092928767288631810) rfl rfl (by decide +kernel)
                                                  shard217
                                                  shard218)
                                                shard219)))
                                          (joinAt (i := 20) (k := 5) (a := 148270217944910699167530) (p := 73) (b := 10823725909978481039229690) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 10823725909978481039229690) (p := 79) (b := 855074346888300002099145510) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 855074346888300002099145510) (p := 83) (b := 70971170791728900174229077330) rfl rfl (by decide +kernel)
                                                shard220
                                                (joinAt (i := 23) (k := 3) (a := 855074346888300002099145510) (p := 89) (b := 76101616873058700186823950390) rfl rfl (by decide +kernel)
                                                  shard221
                                                  shard222))
                                              (joinAt (i := 22) (k := 4) (a := 10823725909978481039229690) (p := 83) (b := 898369250528213926256064270) rfl rfl (by decide +kernel)
                                                shard223
                                                shard224))
                                            (joinAt (i := 21) (k := 5) (a := 148270217944910699167530) (p := 79) (b := 11713347217647945234234870) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 11713347217647945234234870) (p := 83) (b := 972207819064779454441494210) rfl rfl (by decide +kernel)
                                                shard225
                                                shard226)
                                              shard227)))
                                        (joinAt (i := 19) (k := 6) (a := 2212988327535980584590) (p := 71) (b := 157122171255054621505890) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 157122171255054621505890) (p := 73) (b := 11469918501618987369929970) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 11469918501618987369929970) (p := 79) (b := 906123561627900002224467630) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 906123561627900002224467630) (p := 83) (b := 75208255615115700184630813290) rfl rfl (by decide +kernel)
                                                shard228
                                                shard229)
                                              (joinAt (i := 22) (k := 4) (a := 11469918501618987369929970) (p := 83) (b := 952003235634375951704187510) rfl rfl (by decide +kernel)
                                                shard230
                                                shard231))
                                            (joinAt (i := 21) (k := 5) (a := 157122171255054621505890) (p := 79) (b := 12412651529149315098965310) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 4) (a := 12412651529149315098965310) (p := 83) (b := 1030250076919393153214120730) rfl rfl (by decide +kernel)
                                                shard232
                                                shard233)
                                              shard234))
                                          (joinAt (i := 20) (k := 6) (a := 2212988327535980584590) (p := 73) (b := 161548147910126582675070) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 5) (a := 161548147910126582675070) (p := 79) (b := 12762303684900000031330530) rfl rfl (by decide +kernel)
                                              shard235
                                              shard236)
                                            shard237)))
                                      (joinAt (i := 18) (k := 7) (a := 36278497172720993190) (p := 67) (b := 2430659310572306543730) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 2430659310572306543730) (p := 71) (b := 172576811050633764604830) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 172576811050633764604830) (p := 73) (b := 12598107206696264816152590) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 12598107206696264816152590) (p := 79) (b := 995250469329004920476054610) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 995250469329004920476054610) (p := 83) (b := 82605788954307408399512532630) rfl rfl (by decide +kernel)
                                                shard238
                                                shard239)
                                              shard240)
                                            shard241)
                                          (joinAt (i := 20) (k := 6) (a := 2430659310572306543730) (p := 73) (b := 177438129671778377692290) rfl rfl (by decide +kernel)
                                            shard242
                                            shard243))
                                        shard244))
                                    (joinAt (i := 17) (k := 8) (a := 614889782588491410) (p := 61) (b := 37508276737897976010) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 7) (a := 37508276737897976010) (p := 67) (b := 2513054541439164392670) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 2513054541439164392670) (p := 71) (b := 178426872442180671879570) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 178426872442180671879570) (p := 73) (b := 13025161688279189047208610) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 13025161688279189047208610) (p := 79) (b := 1028987773374055934729480190) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 1028987773374055934729480190) (p := 83) (b := 85405985190046642582546855770) rfl rfl (by decide +kernel)
                                                shard245
                                                shard246)
                                              shard247)
                                            shard248)
                                          shard249)
                                        shard250)
                                      shard251)))
                                (joinAt (i := 15) (k := 9) (a := 13082761331670030) (p := 53) (b := 693386350578511590) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 8) (a := 693386350578511590) (p := 59) (b := 40909794684132183810) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 40909794684132183810) (p := 61) (b := 2495497475732063212410) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 2495497475732063212410) (p := 67) (b := 167198330874048235231470) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 167198330874048235231470) (p := 71) (b := 11871081492057424701434370) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 11871081492057424701434370) (p := 73) (b := 866588948920192003204709010) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 866588948920192003204709010) (p := 79) (b := 68460526964695168253172011790) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 2) (a := 68460526964695168253172011790) (p := 83) (b := 5682223738069698965013276978570) rfl rfl (by decide +kernel)
                                                shard252
                                                shard253)
                                              (joinAt (i := 22) (k := 3) (a := 866588948920192003204709010) (p := 83) (b := 71926882760375936265990847830) rfl rfl (by decide +kernel)
                                                shard254
                                                (joinAt (i := 23) (k := 3) (a := 866588948920192003204709010) (p := 89) (b := 77126416453897088285219101890) rfl rfl (by decide +kernel)
                                                  shard255
                                                  shard256)))
                                            (joinAt (i := 21) (k := 4) (a := 11871081492057424701434370) (p := 79) (b := 937815437872536551413315230) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 937815437872536551413315230) (p := 83) (b := 77838681343420533767305164090) rfl rfl (by decide +kernel)
                                                shard257
                                                shard258)
                                              (joinAt (i := 22) (k := 4) (a := 11871081492057424701434370) (p := 83) (b := 985299763840766250219052710) rfl rfl (by decide +kernel)
                                                shard259
                                                shard260)))
                                          (joinAt (i := 20) (k := 5) (a := 167198330874048235231470) (p := 73) (b := 12205478153805521171897310) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 12205478153805521171897310) (p := 79) (b := 964232774150636172579887490) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 964232774150636172579887490) (p := 83) (b := 80031320254502802324130661670) rfl rfl (by decide +kernel)
                                                shard261
                                                shard262)
                                              (joinAt (i := 22) (k := 4) (a := 12205478153805521171897310) (p := 83) (b := 1013054686765858257267476730) rfl rfl (by decide +kernel)
                                                shard263
                                                shard264))
                                            (joinAt (i := 21) (k := 5) (a := 167198330874048235231470) (p := 79) (b := 13208668139049810583286130) rfl rfl (by decide +kernel)
                                              shard265
                                              shard266)))
                                        (joinAt (i := 19) (k := 6) (a := 2495497475732063212410) (p := 71) (b := 177180320776976488081110) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 177180320776976488081110) (p := 73) (b := 12934163416719283629921030) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 12934163416719283629921030) (p := 79) (b := 1021798909920823406763761370) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 1021798909920823406763761370) (p := 83) (b := 84809309523428342761392193710) rfl rfl (by decide +kernel)
                                                shard267
                                                shard268)
                                              shard269)
                                            shard270)
                                          shard271))
                                      (joinAt (i := 18) (k := 7) (a := 40909794684132183810) (p := 67) (b := 2740956243836856315270) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 2740956243836856315270) (p := 71) (b := 194607893312416798384170) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 194607893312416798384170) (p := 73) (b := 14206376211806426282044410) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 14206376211806426282044410) (p := 79) (b := 1122303720732707676281508390) rfl rfl (by decide +kernel)
                                              shard272
                                              shard273)
                                            shard274)
                                          shard275)
                                        shard276))
                                    (joinAt (i := 17) (k := 8) (a := 693386350578511590) (p := 61) (b := 42296567385289206990) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 7) (a := 42296567385289206990) (p := 67) (b := 2833870014814376868330) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 2833870014814376868330) (p := 71) (b := 201204771051820757651430) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 201204771051820757651430) (p := 73) (b := 14687948286782915308554390) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 14687948286782915308554390) (p := 79) (b := 1160347914655850309375796810) rfl rfl (by decide +kernel)
                                              shard277
                                              shard278)
                                            shard279)
                                          shard280)
                                        shard281)
                                      shard282))
                                  (joinAt (i := 16) (k := 9) (a := 13082761331670030) (p := 59) (b := 771882918568531770) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 8) (a := 771882918568531770) (p := 61) (b := 47084858032680437970) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 7) (a := 47084858032680437970) (p := 67) (b := 3154685488189589343990) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 3154685488189589343990) (p := 71) (b := 223982669661460843423290) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 223982669661460843423290) (p := 73) (b := 16350734885286641569900170) rfl rfl (by decide +kernel)
                                            shard283
                                            shard284)
                                          shard285)
                                        shard286)
                                      shard287)
                                    shard288)))
                              (joinAt (i := 14) (k := 10) (a := 304250263527210) (p := 47) (b := 14299762385778870) rfl rfl (by decide +kernel)
                                (joinAt (i := 15) (k := 9) (a := 14299762385778870) (p := 53) (b := 757887406446280110) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 8) (a := 757887406446280110) (p := 59) (b := 44715356980330526490) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 44715356980330526490) (p := 61) (b := 2727636775800162115890) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 2727636775800162115890) (p := 67) (b := 182751663978610861764630) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 182751663978610861764630) (p := 71) (b := 12975368142481371185288730) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 12975368142481371185288730) (p := 73) (b := 947201874401140096526077290) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 947201874401140096526077290) (p := 79) (b := 74828948077690067625560105910) rfl rfl (by decide +kernel)
                                              shard289
                                              (joinAt (i := 22) (k := 3) (a := 947201874401140096526077290) (p := 83) (b := 78617755575294628011664415070) rfl rfl (by decide +kernel)
                                                shard290
                                                shard291))
                                            (joinAt (i := 21) (k := 4) (a := 12975368142481371185288730) (p := 79) (b := 1025054083256028323637809670) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 1025054083256028323637809670) (p := 83) (b := 85079488910250350861938202610) rfl rfl (by decide +kernel)
                                                shard292
                                                shard293)
                                              shard294))
                                          (joinAt (i := 20) (k := 5) (a := 182751663978610861764630) (p := 73) (b := 13340871470438592908817990) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 13340871470438592908817990) (p := 79) (b := 1053928846164648839796621210) rfl rfl (by decide +kernel)
                                              (joinAt (i := 22) (k := 3) (a := 1053928846164648839796621210) (p := 83) (b := 87476094231665853703119560430) rfl rfl (by decide +kernel)
                                                shard295
                                                shard296)
                                              shard297)
                                            shard298))
                                        (joinAt (i := 19) (k := 6) (a := 2727636775800162115890) (p := 71) (b := 193662211081811510228190) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 193662211081811510228190) (p := 73) (b := 14137341408972240246657870) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 14137341408972240246657870) (p := 79) (b := 1116849971308806979485971730) rfl rfl (by decide +kernel)
                                              shard299
                                              shard300)
                                            shard301)
                                          shard302))
                                      (joinAt (i := 18) (k := 7) (a := 44715356980330526490) (p := 67) (b := 2995928917682145274830) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 2995928917682145274830) (p := 71) (b := 212710953155432314512930) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 212710953155432314512930) (p := 73) (b := 15527899580346558959443890) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 15527899580346558959443890) (p := 79) (b := 1226704066847378157796067310) rfl rfl (by decide +kernel)
                                              shard303
                                              shard304)
                                            shard305)
                                          shard306)
                                        shard307))
                                    (joinAt (i := 17) (k := 8) (a := 757887406446280110) (p := 61) (b := 46231131793223086710) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 7) (a := 46231131793223086710) (p := 67) (b := 3097485830145946809570) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 3097485830145946809570) (p := 71) (b := 219921493940362223479470) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 219921493940362223479470) (p := 73) (b := 16054269057646442314001310) rfl rfl (by decide +kernel)
                                            shard308
                                            shard309)
                                          shard310)
                                        shard311)
                                      shard312))
                                  (joinAt (i := 16) (k := 9) (a := 14299762385778870) (p := 59) (b := 843685980760953330) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 8) (a := 843685980760953330) (p := 61) (b := 51464844826418153130) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 7) (a := 51464844826418153130) (p := 67) (b := 3448144603370016259710) rfl rfl (by decide +kernel)
                                        shard313
                                        shard314)
                                      shard315)
                                    shard316))
                                shard317))
                            (joinAt (i := 13) (k := 11) (a := 7420738134810) (p := 43) (b := 319091739796830) rfl rfl (by decide +kernel)
                              (joinAt (i := 14) (k := 10) (a := 319091739796830) (p := 47) (b := 14997311770451010) rfl rfl (by decide +kernel)
                                (joinAt (i := 15) (k := 9) (a := 14997311770451010) (p := 53) (b := 794857523833903530) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 8) (a := 794857523833903530) (p := 59) (b := 46896593906200308270) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 46896593906200308270) (p := 61) (b := 2860692228278218804470) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 2860692228278218804470) (p := 67) (b := 191666379294640659899490) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 191666379294640659899490) (p := 71) (b := 13608312929919486852863790) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 13608312929919486852863790) (p := 73) (b := 993406843884122540259056670) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 993406843884122540259056670) (p := 79) (b := 78479140666845680680465476930) rfl rfl (by decide +kernel)
                                              shard318
                                              (joinAt (i := 22) (k := 3) (a := 993406843884122540259056670) (p := 83) (b := 82452768042382170841501703610) rfl rfl (by decide +kernel)
                                                shard319
                                                shard320))
                                            (joinAt (i := 21) (k := 4) (a := 13608312929919486852863790) (p := 79) (b := 1075056721463639461376239410) rfl rfl (by decide +kernel)
                                              shard321
                                              shard322))
                                          (joinAt (i := 20) (k := 5) (a := 191666379294640659899490) (p := 73) (b := 13991645688508768172662770) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 13991645688508768172662770) (p := 79) (b := 1105340009392192685640358830) rfl rfl (by decide +kernel)
                                              shard323
                                              shard324)
                                            shard325))
                                        (joinAt (i := 19) (k := 6) (a := 2860692228278218804470) (p := 71) (b := 203109148207753535117370) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 203109148207753535117370) (p := 73) (b := 14826967819166008063568010) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 14826967819166008063568010) (p := 79) (b := 1171330457714114637021872790) rfl rfl (by decide +kernel)
                                              shard326
                                              shard327)
                                            shard328)
                                          shard329))
                                      (joinAt (i := 18) (k := 7) (a := 46896593906200308270) (p := 67) (b := 3142071791715420654090) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 3142071791715420654090) (p := 71) (b := 223087097211794866440390) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 223087097211794866440390) (p := 73) (b := 16285358096461025250148470) rfl rfl (by decide +kernel)
                                            shard330
                                            shard331)
                                          shard332)
                                        shard333))
                                    (joinAt (i := 17) (k := 8) (a := 794857523833903530) (p := 61) (b := 48486308953868115330) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 7) (a := 48486308953868115330) (p := 67) (b := 3248582699909163727110) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 6) (a := 3248582699909163727110) (p := 71) (b := 230649371693550624624810) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 230649371693550624624810) (p := 73) (b := 16837404133629195597611130) rfl rfl (by decide +kernel)
                                            shard334
                                            shard335)
                                          shard336)
                                        shard337)
                                      shard338))
                                  shard339)
                                shard340)
                              shard341))
                          (joinAt (i := 12) (k := 12) (a := 200560490130) (p := 41) (b := 8222980095330) rfl rfl (by decide +kernel)
                            (joinAt (i := 13) (k := 11) (a := 8222980095330) (p := 43) (b := 353588144099190) rfl rfl (by decide +kernel)
                              (joinAt (i := 14) (k := 10) (a := 353588144099190) (p := 47) (b := 16618642772661930) rfl rfl (by decide +kernel)
                                (joinAt (i := 15) (k := 9) (a := 16618642772661930) (p := 53) (b := 880788066951082290) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 8) (a := 880788066951082290) (p := 59) (b := 51966495950113855110) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 51966495950113855110) (p := 61) (b := 3169956252956945161710) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 3169956252956945161710) (p := 67) (b := 212387068948115325834570) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 212387068948115325834570) (p := 71) (b := 15079481895316188134254470) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 15079481895316188134254470) (p := 73) (b := 1100802178358081733800576310) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 3) (a := 1100802178358081733800576310) (p := 79) (b := 86963372090288456970245528490) rfl rfl (by decide +kernel)
                                              shard342
                                              shard343)
                                            (joinAt (i := 21) (k := 4) (a := 15079481895316188134254470) (p := 79) (b := 1191279069729978862606103130) rfl rfl (by decide +kernel)
                                              shard344
                                              shard345))
                                          (joinAt (i := 20) (k := 5) (a := 212387068948115325834570) (p := 73) (b := 15504256033212418785923610) rfl rfl (by decide +kernel)
                                            (joinAt (i := 21) (k := 4) (a := 15504256033212418785923610) (p := 79) (b := 1224836226623781084087965190) rfl rfl (by decide +kernel)
                                              shard346
                                              shard347)
                                            shard348))
                                        (joinAt (i := 19) (k := 6) (a := 3169956252956945161710) (p := 71) (b := 225066893959943106481410) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 5) (a := 225066893959943106481410) (p := 73) (b := 16429883259075846773142930) rfl rfl (by decide +kernel)
                                            shard349
                                            shard350)
                                          shard351))
                                      (joinAt (i := 18) (k := 7) (a := 51966495950113855110) (p := 67) (b := 3481755228657628292370) rfl rfl (by decide +kernel)
                                        shard352
                                        shard353))
                                    shard354)
                                  shard355)
                                shard356)
                              shard357)
                            shard358))
                        (joinAt (i := 11) (k := 13) (a := 6469693230) (p := 37) (b := 239378649510) rfl rfl (by decide +kernel)
                          (joinAt (i := 12) (k := 12) (a := 239378649510) (p := 41) (b := 9814524629910) rfl rfl (by decide +kernel)
                            (joinAt (i := 13) (k := 11) (a := 9814524629910) (p := 43) (b := 422024559086130) rfl rfl (by decide +kernel)
                              (joinAt (i := 14) (k := 10) (a := 422024559086130) (p := 47) (b := 19835154277048110) rfl rfl (by decide +kernel)
                                (joinAt (i := 15) (k := 9) (a := 19835154277048110) (p := 53) (b := 1051263176683549830) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 8) (a := 1051263176683549830) (p := 59) (b := 62024527424329439970) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 62024527424329439970) (p := 61) (b := 3783496172884095838170) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 3783496172884095838170) (p := 67) (b := 253494243583234421157390) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 253494243583234421157390) (p := 71) (b := 17998091294409643902174690) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 17998091294409643902174690) (p := 73) (b := 1313860664491904004858752370) rfl rfl (by decide +kernel)
                                            shard359
                                            shard360)
                                          shard361)
                                        shard362)
                                      shard363)
                                    shard364)
                                  shard365)
                                shard366)
                              shard367)
                            shard368)
                          shard369))
                      (joinAt (i := 10) (k := 14) (a := 223092870) (p := 31) (b := 6915878970) rfl rfl (by decide +kernel)
                        (joinAt (i := 11) (k := 13) (a := 6915878970) (p := 37) (b := 255887521890) rfl rfl (by decide +kernel)
                          (joinAt (i := 12) (k := 12) (a := 255887521890) (p := 41) (b := 10491388397490) rfl rfl (by decide +kernel)
                            (joinAt (i := 13) (k := 11) (a := 10491388397490) (p := 43) (b := 451129701092070) rfl rfl (by decide +kernel)
                              (joinAt (i := 14) (k := 10) (a := 451129701092070) (p := 47) (b := 21203095951327290) rfl rfl (by decide +kernel)
                                (joinAt (i := 15) (k := 9) (a := 21203095951327290) (p := 53) (b := 1123764085420346370) rfl rfl (by decide +kernel)
                                  (joinAt (i := 16) (k := 8) (a := 1123764085420346370) (p := 59) (b := 66302081039800435830) rfl rfl (by decide +kernel)
                                    (joinAt (i := 17) (k := 7) (a := 66302081039800435830) (p := 61) (b := 4044426943427826585630) rfl rfl (by decide +kernel)
                                      (joinAt (i := 18) (k := 6) (a := 4044426943427826585630) (p := 67) (b := 270976605209664381237210) rfl rfl (by decide +kernel)
                                        (joinAt (i := 19) (k := 5) (a := 270976605209664381237210) (p := 71) (b := 19239338969886171067841910) rfl rfl (by decide +kernel)
                                          (joinAt (i := 20) (k := 4) (a := 19239338969886171067841910) (p := 73) (b := 1404471744801690487952459430) rfl rfl (by decide +kernel)
                                            shard370
                                            shard371)
                                          shard372)
                                        shard373)
                                      shard374)
                                    shard375)
                                  shard376)
                                shard377)
                              shard378)
                            shard379)
                          shard380)
                        shard381))
                    (joinAt (i := 9) (k := 15) (a := 9699690) (p := 29) (b := 281291010) rfl rfl (by decide +kernel)
                      (joinAt (i := 10) (k := 14) (a := 281291010) (p := 31) (b := 8720021310) rfl rfl (by decide +kernel)
                        (joinAt (i := 11) (k := 13) (a := 8720021310) (p := 37) (b := 322640788470) rfl rfl (by decide +kernel)
                          (joinAt (i := 12) (k := 12) (a := 322640788470) (p := 41) (b := 13228272327270) rfl rfl (by decide +kernel)
                            shard382
                            shard383)
                          shard384)
                        shard385)
                      shard386))
                  shard387)
                shard388)
              shard389)
            shard390)
          shard391)
        shard392)
      shard393)
    shard394)
