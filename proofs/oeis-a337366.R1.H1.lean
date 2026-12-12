import OMAReductions.R_oeis_a337366_R1

/-!
Certificates for A337366. Each factor is checked by counting composites
strictly below it. The cube identities are checked on the actual products.
The extra n = 100 witness is from Altug Alkan, https://oeis.org/A337366.
-/

open OMA.S_oeis_a337366 OMA.R_oeis_a337366_R1

namespace A337366Certificates

private theorem nextProduct {n v : ℕ} (p : cp n = v) (m : ℕ)
    (hc : Nat.count (fun i => 1 < i ∧ ¬ i.Prime) m = n)
    (hm : 1 < m ∧ ¬ m.Prime) : cp (n+1) = v*m := by
  have hn : Nat.nth (fun i => 1 < i ∧ ¬ i.Prime) n = m := by
    rw [← hc]
    exact Nat.nth_count hm
  unfold cp at *
  rw [Finset.prod_range_succ, p, hn]

private theorem p0 : cp 0 = 1 := by simp [cp]

private theorem p1 : cp 1 = 4 :=
  nextProduct p0 4 (by decide +kernel) (by decide +kernel)
private theorem p2 : cp 2 = 24 :=
  nextProduct p1 6 (by decide +kernel) (by decide +kernel)
private theorem p3 : cp 3 = 192 :=
  nextProduct p2 8 (by decide +kernel) (by decide +kernel)
private theorem p4 : cp 4 = 1728 :=
  nextProduct p3 9 (by decide +kernel) (by decide +kernel)
private theorem p5 : cp 5 = 17280 :=
  nextProduct p4 10 (by decide +kernel) (by decide +kernel)
private theorem p6 : cp 6 = 207360 :=
  nextProduct p5 12 (by decide +kernel) (by decide +kernel)
private theorem p7 : cp 7 = 2903040 :=
  nextProduct p6 14 (by decide +kernel) (by decide +kernel)
private theorem p8 : cp 8 = 43545600 :=
  nextProduct p7 15 (by decide +kernel) (by decide +kernel)
private theorem p9 : cp 9 = 696729600 :=
  nextProduct p8 16 (by decide +kernel) (by decide +kernel)
private theorem p10 : cp 10 = 12541132800 :=
  nextProduct p9 18 (by decide +kernel) (by decide +kernel)
private theorem p11 : cp 11 = 250822656000 :=
  nextProduct p10 20 (by decide +kernel) (by decide +kernel)
private theorem p12 : cp 12 = 5267275776000 :=
  nextProduct p11 21 (by decide +kernel) (by decide +kernel)
private theorem p13 : cp 13 = 115880067072000 :=
  nextProduct p12 22 (by decide +kernel) (by decide +kernel)
private theorem p14 : cp 14 = 2781121609728000 :=
  nextProduct p13 24 (by decide +kernel) (by decide +kernel)
private theorem p15 : cp 15 = 69528040243200000 :=
  nextProduct p14 25 (by decide +kernel) (by decide +kernel)
private theorem p16 : cp 16 = 1807729046323200000 :=
  nextProduct p15 26 (by decide +kernel) (by decide +kernel)
private theorem p17 : cp 17 = 48808684250726400000 :=
  nextProduct p16 27 (by decide +kernel) (by decide +kernel)
private theorem p18 : cp 18 = 1366643159020339200000 :=
  nextProduct p17 28 (by decide +kernel) (by decide +kernel)
private theorem p19 : cp 19 = 40999294770610176000000 :=
  nextProduct p18 30 (by decide +kernel) (by decide +kernel)
private theorem p20 : cp 20 = 1311977432659525632000000 :=
  nextProduct p19 32 (by decide +kernel) (by decide +kernel)
private theorem p21 : cp 21 = 43295255277764345856000000 :=
  nextProduct p20 33 (by decide +kernel) (by decide +kernel)
private theorem p22 : cp 22 = 1472038679443987759104000000 :=
  nextProduct p21 34 (by decide +kernel) (by decide +kernel)
private theorem p23 : cp 23 = 51521353780539571568640000000 :=
  nextProduct p22 35 (by decide +kernel) (by decide +kernel)
private theorem p24 : cp 24 = 1854768736099424576471040000000 :=
  nextProduct p23 36 (by decide +kernel) (by decide +kernel)
private theorem p25 : cp 25 = 70481211971778133905899520000000 :=
  nextProduct p24 38 (by decide +kernel) (by decide +kernel)
private theorem p26 : cp 26 = 2748767266899347222330081280000000 :=
  nextProduct p25 39 (by decide +kernel) (by decide +kernel)
private theorem p27 : cp 27 = 109950690675973888893203251200000000 :=
  nextProduct p26 40 (by decide +kernel) (by decide +kernel)
private theorem p28 : cp 28 = 4617929008390903333514536550400000000 :=
  nextProduct p27 42 (by decide +kernel) (by decide +kernel)
private theorem p29 : cp 29 = 203188876369199746674639608217600000000 :=
  nextProduct p28 44 (by decide +kernel) (by decide +kernel)
private theorem p30 : cp 30 = 9143499436613988600358782369792000000000 :=
  nextProduct p29 45 (by decide +kernel) (by decide +kernel)
private theorem p31 : cp 31 = 420600974084243475616503989010432000000000 :=
  nextProduct p30 46 (by decide +kernel) (by decide +kernel)
private theorem p32 : cp 32 = 20188846756043686829592191472500736000000000 :=
  nextProduct p31 48 (by decide +kernel) (by decide +kernel)
private theorem p33 : cp 33 = 989253491046140654650017382152536064000000000 :=
  nextProduct p32 49 (by decide +kernel) (by decide +kernel)
private theorem p34 : cp 34 = 49462674552307032732500869107626803200000000000 :=
  nextProduct p33 50 (by decide +kernel) (by decide +kernel)
private theorem p35 : cp 35 = 2522596402167658669357544324488966963200000000000 :=
  nextProduct p34 51 (by decide +kernel) (by decide +kernel)
private theorem p36 : cp 36 = 131175012912718250806592304873426282086400000000000 :=
  nextProduct p35 52 (by decide +kernel) (by decide +kernel)
private theorem p37 : cp 37 = 7083450697286785543555984463165019232665600000000000 :=
  nextProduct p36 54 (by decide +kernel) (by decide +kernel)
private theorem p38 : cp 38 = 389589788350773204895579145474076057796608000000000000 :=
  nextProduct p37 55 (by decide +kernel) (by decide +kernel)
private theorem p39 : cp 39 = 21817028147643299474152432146548259236610048000000000000 :=
  nextProduct p38 56 (by decide +kernel) (by decide +kernel)
private theorem p40 : cp 40 = 1243570604415668070026688632353250776486772736000000000000 :=
  nextProduct p39 57 (by decide +kernel) (by decide +kernel)
private theorem p41 : cp 41 = 72127095056108748061547940676488545036232818688000000000000 :=
  nextProduct p40 58 (by decide +kernel) (by decide +kernel)
private theorem p42 : cp 42 = 4327625703366524883692876440589312702173969121280000000000000 :=
  nextProduct p41 60 (by decide +kernel) (by decide +kernel)
private theorem p43 : cp 43 = 268312793608724542788958339316537387534786085519360000000000000 :=
  nextProduct p42 62 (by decide +kernel) (by decide +kernel)
private theorem p44 : cp 44 = 16903705997349646195704375376941855414691523387719680000000000000 :=
  nextProduct p43 63 (by decide +kernel) (by decide +kernel)
private theorem p45 : cp 45 = 1081837183830377356525080024124278746540257496814059520000000000000 :=
  nextProduct p44 64 (by decide +kernel) (by decide +kernel)
private theorem p46 : cp 46 = 70319416948974528174130201568078118525116737292913868800000000000000 :=
  nextProduct p45 65 (by decide +kernel) (by decide +kernel)
private theorem p47 : cp 47 = 4641081518632318859492593303493155822657704661332315340800000000000000 :=
  nextProduct p46 66 (by decide +kernel) (by decide +kernel)
private theorem p48 : cp 48 = 315593543266997682445496344637534595940723916970597443174400000000000000 :=
  nextProduct p47 68 (by decide +kernel) (by decide +kernel)
private theorem p49 : cp 49 = 21775954485422840088739247779989887119909950270971223579033600000000000000 :=
  nextProduct p48 69 (by decide +kernel) (by decide +kernel)
private theorem p50 : cp 50 = 1524316813979598806211747344599292098393696518967985650532352000000000000000 :=
  nextProduct p49 70 (by decide +kernel) (by decide +kernel)
private theorem p51 : cp 51 = 109750810606531114047245808811149031084346149365694966838329344000000000000000 :=
  nextProduct p50 72 (by decide +kernel) (by decide +kernel)
private theorem p52 : cp 52 = 8121559984883302439496189852025028300241615053061427546036371456000000000000000 :=
  nextProduct p51 74 (by decide +kernel) (by decide +kernel)
private theorem p53 : cp 53 = 609116998866247682962214238901877122518121128979607065952727859200000000000000000 :=
  nextProduct p52 75 (by decide +kernel) (by decide +kernel)
private theorem p54 : cp 54 = 46292891913834823905128282156542661311377205802450137012407317299200000000000000000 :=
  nextProduct p53 76 (by decide +kernel) (by decide +kernel)
private theorem p55 : cp 55 = 3564552677365281440694877726053784920976044846788660549955363432038400000000000000000 :=
  nextProduct p54 77 (by decide +kernel) (by decide +kernel)
private theorem p56 : cp 56 = 278035108834491952374200462632195223836131498049515522896518347698995200000000000000000 :=
  nextProduct p55 78 (by decide +kernel) (by decide +kernel)
private theorem p57 : cp 57 = 22242808706759356189936037010575617906890519843961241831721467815919616000000000000000000 :=
  nextProduct p56 80 (by decide +kernel) (by decide +kernel)
private theorem p58 : cp 58 = 1801667505247507851384818997856625050458132107360860588369438893089488896000000000000000000 :=
  nextProduct p57 81 (by decide +kernel) (by decide +kernel)
private theorem p59 : cp 59 = 147736735430295643813555157824243254137566832803590568246293989233338089472000000000000000000 :=
  nextProduct p58 82 (by decide +kernel) (by decide +kernel)
private theorem p60 : cp 60 = 12409885776144834080338633257236433347555613955501607732688695095600399515648000000000000000000 :=
  nextProduct p59 84 (by decide +kernel) (by decide +kernel)
private theorem p61 : cp 61 = 1054840290972310896828783826865096834542227186217636657278539083126033958830080000000000000000000 :=
  nextProduct p60 85 (by decide +kernel) (by decide +kernel)
private theorem p62 : cp 62 = 90716265023618737127275409110398327770631538014716752525954361148838920459386880000000000000000000 :=
  nextProduct p61 86 (by decide +kernel) (by decide +kernel)
private theorem p63 : cp 63 = 7892315057054830130072960592604654516044943807280357469758029419948986079966658560000000000000000000 :=
  nextProduct p62 87 (by decide +kernel) (by decide +kernel)
private theorem p64 : cp 64 = 694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000000 :=
  nextProduct p63 88 (by decide +kernel) (by decide +kernel)
private theorem p65 : cp 65 = 62507135251874254630177847893428863767075954953660431160483593005995969753335935795200000000000000000000 :=
  nextProduct p64 90 (by decide +kernel) (by decide +kernel)
private theorem p66 : cp 66 = 5688149307920557171346184158302026602803911900783099235604006963545633247553570157363200000000000000000000 :=
  nextProduct p65 91 (by decide +kernel) (by decide +kernel)
private theorem p67 : cp 67 = 523309736328691259763848942563786447457959894872045129675568640646198258774928454477414400000000000000000000 :=
  nextProduct p66 92 (by decide +kernel) (by decide +kernel)
private theorem p68 : cp 68 = 48667805478568287158037951658432139613590270223100197059827883580096438066068346266399539200000000000000000000 :=
  nextProduct p67 93 (by decide +kernel) (by decide +kernel)
private theorem p69 : cp 69 = 4574773714985418992855567455892621123677485400971418523623821056529065178210424549041556684800000000000000000000 :=
  nextProduct p68 94 (by decide +kernel) (by decide +kernel)
private theorem p70 : cp 70 = 434603502923614804321278908309799006749361113092284759744263000370261191929990332158947885056000000000000000000000 :=
  nextProduct p69 95 (by decide +kernel) (by decide +kernel)
private theorem p71 : cp 71 = 41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000000 :=
  nextProduct p70 96 (by decide +kernel) (by decide +kernel)
private theorem p72 : cp 72 = 4088749755505368079054591969378589055497989351972215019674026307483417293677349044951381702606848000000000000000000000 :=
  nextProduct p71 98 (by decide +kernel) (by decide +kernel)
private theorem p73 : cp 73 = 404786225795031439826404604968480316494300945845249286947728604440858312074057555450186788558077952000000000000000000000 :=
  nextProduct p72 99 (by decide +kernel) (by decide +kernel)
private theorem p74 : cp 74 = 40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000000 :=
  nextProduct p73 100 (by decide +kernel) (by decide +kernel)
private theorem p75 : cp 75 = 4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000000 :=
  nextProduct p74 102 (by decide +kernel) (by decide +kernel)
private theorem p76 : cp 76 = 429397228323369351367850004950563919737154443352640443594150503590862497448160254821558145302409091481600000000000000000000000 :=
  nextProduct p75 104 (by decide +kernel) (by decide +kernel)
private theorem p77 : cp 77 = 45086708973953781893624250519809211572401216552027246577385802877040562232056826756263605256752954605568000000000000000000000000 :=
  nextProduct p76 105 (by decide +kernel) (by decide +kernel)
private theorem p78 : cp 78 = 4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000000 :=
  nextProduct p77 106 (by decide +kernel) (by decide +kernel)
private theorem p79 : cp 79 = 516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000000000 :=
  nextProduct p78 108 (by decide +kernel) (by decide +kernel)
private theorem p80 : cp 80 = 56776790876720518463003146194585343948893403979636871069970393846999639207584520797627632827723860675699671040000000000000000000000000 :=
  nextProduct p79 110 (by decide +kernel) (by decide +kernel)
private theorem p81 : cp 81 = 6302223787315977549393349227598973178327167841739692688766713717016959952041881808536667243877348535002663485440000000000000000000000000 :=
  nextProduct p80 111 (by decide +kernel) (by decide +kernel)
private theorem p82 : cp 82 = 705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000000000 :=
  nextProduct p81 112 (by decide +kernel) (by decide +kernel)
private theorem p83 : cp 83 = 80466793316450401350654282937983689540881279003332396250173400738872544667670746931396167369825986094914007382097920000000000000000000000000 :=
  nextProduct p82 114 (by decide +kernel) (by decide +kernel)
private theorem p84 : cp 84 = 9253681231391796155325242537868124297201347085383225568769941084970342636782135897110559247529988400915110848941260800000000000000000000000000 :=
  nextProduct p83 115 (by decide +kernel) (by decide +kernel)
private theorem p85 : cp 85 = 1073427022841448354017728134392702418475356261904454165977313165856559745866727764064824872713478654506152858477186252800000000000000000000000000 :=
  nextProduct p84 116 (by decide +kernel) (by decide +kernel)
private theorem p86 : cp 86 = 125590961672449457420074191723946182961616682642821137419345640405217490266407148395584510107477002577219884441830791577600000000000000000000000000 :=
  nextProduct p85 117 (by decide +kernel) (by decide +kernel)
private theorem p87 : cp 87 = 14819733477349035975568754623425649589470768551852894215482785567815663851436043510678972192682286304111946364136033406156800000000000000000000000000 :=
  nextProduct p86 118 (by decide +kernel) (by decide +kernel)
private theorem p88 : cp 88 = 1763548283804535281092681800187652301147021457670494411642451482570063998320889177770797690929192070189321617332187975332659200000000000000000000000000 :=
  nextProduct p87 119 (by decide +kernel) (by decide +kernel)
private theorem p89 : cp 89 = 211625794056544233731121816022518276137642574920459329397094177908407679798506701332495722911503048422718594079862557039919104000000000000000000000000000 :=
  nextProduct p88 120 (by decide +kernel) (by decide +kernel)
private theorem p90 : cp 90 = 25606721080841852281465739738724711412654751565375578857048395526917329255619310861231982472291868859148949883663369401830211584000000000000000000000000000 :=
  nextProduct p89 121 (by decide +kernel) (by decide +kernel)
private theorem p91 : cp 91 = 3124019971862705978338820248124414792343879690975820620559904254283914169185555925070301861619608000816171885806931067023285813248000000000000000000000000000 :=
  nextProduct p90 122 (by decide +kernel) (by decide +kernel)
private theorem p92 : cp 92 = 384254456539112835335674890519303019458297201990025936328868223276921442809823378783647128979211784100389141954252521243864155029504000000000000000000000000000 :=
  nextProduct p91 123 (by decide +kernel) (by decide +kernel)
private theorem p93 : cp 93 = 47647552610849991581623686424393574412828853046763216104779659686338258908418098969172243993422261228448253602327312634239155223658496000000000000000000000000000 :=
  nextProduct p92 124 (by decide +kernel) (by decide +kernel)
private theorem p94 : cp 94 = 5955944076356248947702960803049196801603606630845402013097457460792282363552262371146530499177782653556031700290914079279894402957312000000000000000000000000000000 :=
  nextProduct p93 125 (by decide +kernel) (by decide +kernel)
private theorem p95 : cp 95 = 750448953620887367410573061184198797002054435486520653650279640059827577807585058764462842896400614348059994236655173989266694772621312000000000000000000000000000000 :=
  nextProduct p94 126 (by decide +kernel) (by decide +kernel)
private theorem p96 : cp 96 = 96057466063473583028553351831577446016262967742274643667235793927657929959370887521851243890739278636551679262291862270626136930895527936000000000000000000000000000000 :=
  nextProduct p95 128 (by decide +kernel) (by decide +kernel)
private theorem p97 : cp 97 = 12391413122188092210683382386273490536097922838753429033073417416667872964758844490318810461905366944115166624835650232910771664085523103744000000000000000000000000000000 :=
  nextProduct p96 129 (by decide +kernel) (by decide +kernel)
private theorem p98 : cp 98 = 1610883705884451987388839710215553769692729969037945774299544264166823485418649783741445360047697702734971661228634530278400316331118003486720000000000000000000000000000000 :=
  nextProduct p97 130 (by decide +kernel) (by decide +kernel)
private theorem p99 : cp 99 = 212636649176747662335326841748453097599440355913008842207539842870020700075261771453870787526296096761016259282179757996748841755707576460247040000000000000000000000000000000 :=
  nextProduct p98 132 (by decide +kernel) (by decide +kernel)
private theorem p100 : cp 100 = 28280674340507439090598469952544261980725567336430176013602799101712753110009815603364814740997380869215162484529907813567595953509107669212856320000000000000000000000000000000 :=
  nextProduct p99 133 (by decide +kernel) (by decide +kernel)

theorem cubes0 : ∃ x y z : ℕ, cp 0 = x^3 + y^3 + z^3 := by
  rw [p0]
  exact ⟨1, 0, 0, by decide +kernel⟩

theorem cubes2 : ∃ x y z : ℕ, cp 2 = x^3 + y^3 + z^3 := by
  rw [p2]
  exact ⟨2, 2, 2, by decide +kernel⟩

theorem cubes3 : ∃ x y z : ℕ, cp 3 = x^3 + y^3 + z^3 := by
  rw [p3]
  exact ⟨4, 4, 4, by decide +kernel⟩

theorem cubes4 : ∃ x y z : ℕ, cp 4 = x^3 + y^3 + z^3 := by
  rw [p4]
  exact ⟨0, 0, 12, by decide +kernel⟩

theorem cubes5 : ∃ x y z : ℕ, cp 5 = x^3 + y^3 + z^3 := by
  rw [p5]
  exact ⟨12, 12, 24, by decide +kernel⟩

theorem cubes6 : ∃ x y z : ℕ, cp 6 = x^3 + y^3 + z^3 := by
  rw [p6]
  exact ⟨32, 40, 48, by decide +kernel⟩

theorem cubes7 : ∃ x y z : ℕ, cp 7 = x^3 + y^3 + z^3 := by
  rw [p7]
  exact ⟨72, 104, 112, by decide +kernel⟩

theorem cubes8 : ∃ x y z : ℕ, cp 8 = x^3 + y^3 + z^3 := by
  rw [p8]
  exact ⟨114, 273, 279, by decide +kernel⟩

theorem cubes9 : ∃ x y z : ℕ, cp 9 = x^3 + y^3 + z^3 := by
  rw [p9]
  exact ⟨240, 336, 864, by decide +kernel⟩

theorem cubes10 : ∃ x y z : ℕ, cp 10 = x^3 + y^3 + z^3 := by
  rw [p10]
  exact ⟨720, 1584, 2016, by decide +kernel⟩

theorem cubes11 : ∃ x y z : ℕ, cp 11 = x^3 + y^3 + z^3 := by
  rw [p11]
  exact ⟨360, 900, 6300, by decide +kernel⟩

theorem cubes12 : ∃ x y z : ℕ, cp 12 = x^3 + y^3 + z^3 := by
  rw [p12]
  exact ⟨8400, 8880, 15840, by decide +kernel⟩

theorem cubes13 : ∃ x y z : ℕ, cp 13 = x^3 + y^3 + z^3 := by
  rw [p13]
  exact ⟨9360, 36720, 40320, by decide +kernel⟩

theorem cubes14 : ∃ x y z : ℕ, cp 14 = x^3 + y^3 + z^3 := by
  rw [p14]
  exact ⟨0, 51840, 138240, by decide +kernel⟩

theorem cubes15 : ∃ x y z : ℕ, cp 15 = x^3 + y^3 + z^3 := by
  rw [p15]
  exact ⟨131520, 218400, 384480, by decide +kernel⟩

theorem cubes16 : ∃ x y z : ℕ, cp 16 = x^3 + y^3 + z^3 := by
  rw [p16]
  exact ⟨66300, 958680, 974820, by decide +kernel⟩

theorem cubes17 : ∃ x y z : ℕ, cp 17 = x^3 + y^3 + z^3 := by
  rw [p17]
  exact ⟨198900, 2876040, 2924460, by decide +kernel⟩

theorem cubes18 : ∃ x y z : ℕ, cp 18 = x^3 + y^3 + z^3 := by
  rw [p18]
  exact ⟨1486080, 6289920, 10368000, by decide +kernel⟩

theorem cubes19 : ∃ x y z : ℕ, cp 19 = x^3 + y^3 + z^3 := by
  rw [p19]
  exact ⟨13802880, 22991360, 29706880, by decide +kernel⟩

theorem cubes20 : ∃ x y z : ℕ, cp 20 = x^3 + y^3 + z^3 := by
  rw [p20]
  exact ⟨24192000, 62899200, 101606400, by decide +kernel⟩

theorem cubes21 : ∃ x y z : ℕ, cp 21 = x^3 + y^3 + z^3 := by
  rw [p21]
  exact ⟨3628800, 70761600, 350179200, by decide +kernel⟩

theorem cubes22 : ∃ x y z : ℕ, cp 22 = x^3 + y^3 + z^3 := by
  rw [p22]
  exact ⟨72576000, 849139200, 950745600, by decide +kernel⟩

theorem cubes23 : ∃ x y z : ℕ, cp 23 = x^3 + y^3 + z^3 := by
  rw [p23]
  exact ⟨1082833920, 1094446080, 3657830400, by decide +kernel⟩

theorem cubes24 : ∃ x y z : ℕ, cp 24 = x^3 + y^3 + z^3 := by
  rw [p24]
  exact ⟨754790400, 6009292800, 11786342400, by decide +kernel⟩

theorem cubes25 : ∃ x y z : ℕ, cp 25 = x^3 + y^3 + z^3 := by
  rw [p25]
  exact ⟨17723059200, 28602201600, 34626009600, by decide +kernel⟩

theorem cubes26 : ∃ x y z : ℕ, cp 26 = x^3 + y^3 + z^3 := by
  rw [p26]
  exact ⟨62270208000, 89137843200, 121622860800, by decide +kernel⟩

theorem cubes27 : ∃ x y z : ℕ, cp 27 = x^3 + y^3 + z^3 := by
  rw [p27]
  exact ⟨151712870400, 236017152000, 453570969600, by decide +kernel⟩

theorem cubes28 : ∃ x y z : ℕ, cp 28 = x^3 + y^3 + z^3 := by
  rw [p28]
  exact ⟨418908672000, 1287899688960, 1340388311040, by decide +kernel⟩

theorem cubes29 : ∃ x y z : ℕ, cp 29 = x^3 + y^3 + z^3 := by
  rw [p29]
  exact ⟨2270741299200, 2515716403200, 5599391846400, by decide +kernel⟩

theorem cubes30 : ∃ x y z : ℕ, cp 30 = x^3 + y^3 + z^3 := by
  rw [p30]
  exact ⟨12217153536000, 13374595584000, 17016749568000, by decide +kernel⟩

theorem cubes31 : ∃ x y z : ℕ, cp 31 = x^3 + y^3 + z^3 := by
  rw [p31]
  exact ⟨23135777280000, 23815959552000, 73354305024000, by decide +kernel⟩

theorem cubes32 : ∃ x y z : ℕ, cp 32 = x^3 + y^3 + z^3 := by
  rw [p32]
  exact ⟨63458131968000, 199264665600000, 229077725184000, by decide +kernel⟩

theorem cubes33 : ∃ x y z : ℕ, cp 33 = x^3 + y^3 + z^3 := by
  rw [p33]
  exact ⟨632512032768000, 675967057920000, 753220435968000, by decide +kernel⟩

theorem cubes34 : ∃ x y z : ℕ, cp 34 = x^3 + y^3 + z^3 := by
  rw [p34]
  exact ⟨1022400175104000, 2843487618048000, 2939651979264000, by decide +kernel⟩

theorem cubes35 : ∃ x y z : ℕ, cp 35 = x^3 + y^3 + z^3 := by
  rw [p35]
  exact ⟨5284748012544000, 10212400332288000, 10941613208064000, by decide +kernel⟩

theorem cubes36 : ∃ x y z : ℕ, cp 36 = x^3 + y^3 + z^3 := by
  rw [p36]
  exact ⟨10838005161984000, 25860568301568000, 48289799061504000, by decide +kernel⟩

theorem cubes37 : ∃ x y z : ℕ, cp 37 = x^3 + y^3 + z^3 := by
  rw [p37]
  exact ⟨6583146610360320, 25343356935536640, 191900481206353920, by decide +kernel⟩

theorem cubes38 : ∃ x y z : ℕ, cp 38 = x^3 + y^3 + z^3 := by
  rw [p38]
  exact ⟨171828411955200000, 182420574336000000, 723326999915520000, by decide +kernel⟩

theorem cubes39 : ∃ x y z : ℕ, cp 39 = x^3 + y^3 + z^3 := by
  rw [p39]
  exact ⟨939171731097600000, 1281573187614720000, 2662948082995200000, by decide +kernel⟩

theorem cubes40 : ∃ x y z : ℕ, cp 40 = x^3 + y^3 + z^3 := by
  rw [p40]
  exact ⟨1051684033720320000, 7986961197895680000, 9016048618536960000, by decide +kernel⟩

theorem cubes41 : ∃ x y z : ℕ, cp 41 = x^3 + y^3 + z^3 := by
  rw [p41]
  exact ⟨5377993912811520000, 29191057995939840000, 36113153802485760000, by decide +kernel⟩

theorem cubes42 : ∃ x y z : ℕ, cp 42 = x^3 + y^3 + z^3 := by
  rw [p42]
  exact ⟨4993851490467840000, 13392259351511040000, 162929112504238080000, by decide +kernel⟩

theorem cubes43 : ∃ x y z : ℕ, cp 43 = x^3 + y^3 + z^3 := by
  rw [p43]
  exact ⟨66403913634938880000, 260004162291793920000, 630332521839820800000, by decide +kernel⟩

theorem cubes44 : ∃ x y z : ℕ, cp 44 = x^3 + y^3 + z^3 := by
  rw [p44]
  exact ⟨923180108021563392000, 1224063049814212608000, 2426266136135761920000, by decide +kernel⟩

theorem cubes45 : ∃ x y z : ℕ, cp 45 = x^3 + y^3 + z^3 := by
  rw [p45]
  exact ⟨3692720432086253568000, 4896252199256850432000, 9705064544543047680000, by decide +kernel⟩

theorem cubes46 : ∃ x y z : ℕ, cp 46 = x^3 + y^3 + z^3 := by
  rw [p46]
  exact ⟨7384301994873323520000, 16006175294859509760000, 40374814771557826560000, by decide +kernel⟩

theorem cubes47 : ∃ x y z : ℕ, cp 47 = x^3 + y^3 + z^3 := by
  rw [p47]
  exact ⟨14357345631708119040000, 44970152393763717120000, 165671316952240619520000, by decide +kernel⟩

theorem cubes48 : ∃ x y z : ℕ, cp 48 = x^3 + y^3 + z^3 := by
  rw [p48]
  exact ⟨305384006345089351680000, 379503518451457720320000, 614866044051741081600000, by decide +kernel⟩

theorem cubes50 : ∃ x y z : ℕ, cp 50 = x^3 + y^3 + z^3 := by
  rw [p50]
  exact ⟨590288611870192435200000, 4524613838726588006400000, 11270124043687821312000000, by decide +kernel⟩

theorem cubes51 : ∃ x y z : ℕ, cp 51 = x^3 + y^3 + z^3 := by
  rw [p51]
  exact ⟨16810963612179274137600000, 36144636608980176076800000, 38659601682367355289600000, by decide +kernel⟩

theorem cubes52 : ∃ x y z : ℕ, cp 52 = x^3 + y^3 + z^3 := by
  rw [p52]
  exact ⟨73075320808256883916800000, 141500182720227390259200000, 169828873215840328089600000, by decide +kernel⟩

theorem cubes54 : ∃ x y z : ℕ, cp 54 = x^3 + y^3 + z^3 := by
  rw [p54]
  exact ⟨313117991831225342361600000, 824865304999935777177600000, 3575266474944125612851200000, by decide +kernel⟩

theorem cubes100 : ∃ x y z : ℕ, cp 100 = x^3 + y^3 + z^3 := by
  rw [p100]
  exact ⟨2563573191821442299652988946477367093137353211904000000000, 21431289850849406740917647451954098598503667204096000000000, 26409890400237152457638095665189553529771293409280000000000, by decide +kernel⟩

end A337366Certificates

open A337366Certificates

theorem OMA.solution : OMA.R_oeis_a337366_R1.H1 := by
  intro n hn h
  interval_cases n
  · exact cubes0
  · contradiction
  · exact cubes2
  · exact cubes3
  · exact cubes4
  · exact cubes5
  · exact cubes6
  · exact cubes7
  · exact cubes8
  · exact cubes9
  · exact cubes10
  · exact cubes11
  · exact cubes12
  · exact cubes13
  · exact cubes14
  · exact cubes15
  · exact cubes16
  · exact cubes17
  · exact cubes18
  · exact cubes19
  · exact cubes20
  · exact cubes21
  · exact cubes22
  · exact cubes23
  · exact cubes24
  · exact cubes25
  · exact cubes26
  · exact cubes27
  · exact cubes28
  · exact cubes29
  · exact cubes30
  · exact cubes31
  · exact cubes32
  · exact cubes33
  · exact cubes34
  · exact cubes35
  · exact cubes36
  · exact cubes37
  · exact cubes38
  · exact cubes39
  · exact cubes40
  · exact cubes41
  · exact cubes42
  · exact cubes43
  · exact cubes44
  · exact cubes45
  · exact cubes46
  · exact cubes47
  · exact cubes48
