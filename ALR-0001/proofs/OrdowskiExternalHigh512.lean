/-
Apache License 2.0, source from Left to Solve contributors and @ECqwq, with Codex.
Original PR: https://github.com/lefttosolve2/open-math-agents/pull/260607
Pinned source: 02513339b72352ae008b1efbda07abc647469c0a; original SHA256 4b992e0f074f04b8dc7e0550452971e601ac5fce2914ba4a7721c765b8c33faa.
Retain original credits. Adapted only module imports, outer namespace,
unused small-prime/mod assumptions in the final target, and module boundaries.
The proof terms/certificate data are preserved.
-/
import OrdowskiExternalHighOrbitCore

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace OrdowskiExternalHigh.OrdowskiHighOrbit

private def pack512 : Packet := ⟨665857,29427,[(23,1),(45,2),(68,3),(181,8),(1154,51),(12875,569),(78404,3465),(169683,7499),(248087,10964),(417770,18463),(665857,29427),(29715478,1313251)],[(2,1),(11902,526),(14210,628),(13734910,607003)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked512 : NoPoint 512 := by
  apply packed (width:=48) pack512 [8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack517 : Packet := ⟨590968985399,25990786260,[(23,1),(68,3),(91,4),(432,19),(1387,61),(4593,202),(10573,465),(110323,4852),(120896,5317),(1802867,79290),(7332364,322477),(104455963,4593968),(111788327,4916445),(1222339233,53758418),(2556466793,112433281),(8891739612,391058261),(29231685629,1285608064),(125818482128,5533490517),(155050167757,6819098581),(435918817642,19171687679),(590968985399,25990786260),(26438554175198,1162766283119)],[(2,1),(750,33),(45498,2001),(2759462,121361),(54932282,2415919),(3331652718,146525919),(202065332610,8886823167),(12255298525622,538987412879)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked517 : NoPoint 517 := by
  apply packed (width:=48) pack517 [10,10,10,10,10,10,10,10] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack522 : Packet := ⟨19603,858,[(23,1),(137,6),(160,7),(297,13),(1348,59),(1645,72),(2993,131),(16610,727),(19603,858),(879142,38479)],[(2,1),(1622,71),(3130,137),(408670,17887)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked522 : NoPoint 522 := by
  apply packed (width:=48) pack522 [4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack526 : Packet := ⟨84056091546952933775,3665019757324295532,[(23,1),(344,15),(1055,46),(4564,199),(5619,245),(21421,934),(48461,2113),(69882,3047),(258107,11254),(327989,14301),(2882019,125662),(6092027,265625),(8974046,391287),(15066073,656912),(39106192,1705111),(93278457,4067134),(598776934,26107915),(4284716995,186822539),(9168210924,399752993),(205985357323,8981388385),(421138925570,18362529763),(3153957836313,137519096726),(19344885943448,843477110119),(41843729723209,1824473316964),(103032345389866,4492423744047),(144876075113075,6316897061011),(247908420502941,10809320805058),(640692916118957,27935538671127),(5373451749454597,234293630174074),(6014144665573554,262229168845201),(23415885746175259,1020981136709677),(29430030411748813,1283210305554878),(82275946569672885,3587401747819433),(276257870120767468,12045415549013177),(358533816690440353,15632817296832610),(1710393136882528880,74576684736343617),(5489713227338026993,239362871505863461),(78566378319614906782,3425656885818432071),(84056091546952933775,3665019757324295532),(3777034406385543992882,164686526208087435479)],[(2,1),(7362,321),(5177942,225769),(4236941992329758,184739449892831),(2979976510504944522,129933150428035191),(1759688209258673582282,76726052032304342711)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked526 : NoPoint 526 := by
  apply packed (width:=48) pack526 [6,6,6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack527 : Packet := ⟨528,23,[(23,1),(505,22),(528,23),(23737,1034)],[(2,1),(11065,482)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked527 : NoPoint 527 := by
  apply packed (width:=48) pack527 [6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range512 (k : ℕ) (lo : 512≤k) (hi : k<528) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked512
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 513) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 514) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 515) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 516) h)
  · exact fun _ => checked517
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 518) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 519) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 520) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 521) h)
  · exact fun _ => checked522
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 523) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 524) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 525) h)
  · exact fun _ => checked526
  · exact fun _ => checked527

private def pack535 : Packet := ⟨1618804,69987,[(162,7),(185,8),(532,23),(2313,100),(2845,123),(10848,469),(13693,592),(65620,2837),(144933,6266),(210553,9103),(1618804,69987),(74675537,3228505)],[(2,1),(323,14),(3747,162),(114702,4959),(1328938,57455),(34205437,1478830)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked535 : NoPoint 535 := by
  apply packed (width:=48) pack535 [17,17,17,17,17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack537 : Packet := ⟨192349463,8300492,[(116,5),(139,6),(533,23),(1205,52),(1738,75),(2943,127),(4681,202),(12305,531),(16986,733),(250109,10793),(267095,11526),(784299,33845),(1051394,45371),(1835693,79216),(2887087,124587),(7609867,328390),(25716688,1109757),(33326555,1438147),(192349463,8300492),(8881401853,383260779)],[(2,1),(718,31),(71375890,3080097),(4072665278,175748479)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked537 : NoPoint 537 := by
  apply packed (width:=48) pack537 [2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack542 : Packet := ⟨4293183,184408,[(70,3),(93,4),(163,7),(582,25),(745,32),(1327,57),(2072,89),(46911,2015),(48983,2104),(95894,4119),(144877,6223),(530525,22788),(675402,29011),(1205927,51799),(4293183,184408),(198692345,8534567)],[(2,1),(91362770,3924367)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked542 : NoPoint 542 := by
  apply packed (width:=48) pack542 [3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range528 (k : ℕ) (lo : 528≤k) (hi : k<544) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 528) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 529) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 530) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 531) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 532) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 533) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 534) h)
  · exact fun _ => checked535
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 536) h)
  · exact fun _ => checked537
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 538) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 539) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 540) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 541) h)
  · exact fun _ => checked542
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 543) h)

private def pack544 : Packet := ⟨2449,105,[(70,3),(793,34),(2449,105),(113447,4864)],[(2,1),(66,3),(138,6),(746,32),(886,38),(4758,204),(9726,417),(52222,2239)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked544 : NoPoint 544 := by
  apply packed (width:=48) pack544 [15,15,15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack547 : Packet := ⟨160177601264642,6848699678673,[(47,2),(70,3),(117,5),(304,13),(421,18),(1146,49),(1567,67),(12115,518),(183292,7837),(378699,16192),(2455486,104989),(12656129,541137),(293546453,12551140),(1480388394,63296837),(9175876817,392332162),(19832142028,847961161),(306658007237,13111749577),(2166438192687,92630208200),(2473096199924,105741957777),(7112630592535,304114123754),(9585726792459,409856081531),(26284084177453,1123826286816),(35869810969912,1533682368347),(62153895147365,2657508655163),(160177601264642,6848699678673),(7430323553320897,317697693874121)],[(2,1),(20779985,888488),(2092793558,89481391),(3425883521704847,146480201907296)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked547 : NoPoint 547 := by
  apply packed (width:=48) pack547 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack554 : Packet := ⟨60756099699,2581279330,[(24,1),(47,2),(306,13),(1271,54),(1577,67),(2848,121),(12969,551),(80662,3427),(93631,3978),(174293,7405),(8111109,344608),(8285402,352013),(16396511,696621),(106664468,4531739),(443054383,18823577),(549718851,23355316),(992773234,42178893),(4520811787,192070888),(28117643956,1194604221),(32638455743,1386675109),(60756099699,2581279330),(2827419041897,120125524289)],[(2,1),(1106,47),(403310,17135),(41427010,1760065),(15104927446,641746873),(1308516549422,55593541039)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked554 : NoPoint 554 := by
  apply packed (width:=48) pack554 [2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range544 (k : ℕ) (lo : 544≤k) (hi : k<560) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked544
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 545) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 546) h)
  · exact fun _ => checked547
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 548) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 549) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 550) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 551) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 552) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 553) h)
  · exact fun _ => checked554
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 555) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 556) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 557) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 558) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 559) h)

private def pack562 : Packet := ⟨220938497,9319728,[(24,1),(71,3),(166,7),(403,17),(1778,75),(2181,92),(12683,535),(14864,627),(339691,14329),(354555,14956),(2112466,89109),(2467021,104065),(11980550,505369),(26428121,1114803),(64836792,2734975),(156101705,6584753),(220938497,9319728),(10319272567,435292241)],[(2,1),(78682,3319),(783430,33047),(4795810142,202299041)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked562 : NoPoint 562 := by
  apply packed (width:=48) pack562 [13,13,13,13] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack571 : Packet := ⟨181124355061630786130,7579818350628982587,[(24,1),(215,9),(239,10),(454,19),(1147,48),(1601,67),(2748,115),(4349,182),(67983,2845),(208298,8717),(484579,20279),(692877,28996),(4641841,194255),(33185764,1388781),(37827605,1583036),(184496184,7720925),(406819973,17024886),(1404956103,58795583),(6026644385,252207218),(13458244873,563210019),(315566276464,13206037655),(644590797801,26975285329),(2893929467668,121107178971),(9326379200805,390296822242),(21546687869278,901700823455),(95513130677917,3997100116062),(117059818547195,4898800939517),(914931860508282,38288706692681),(5606650981596887,234631041095603),(6521582842105169,272919747788284),(18649816665807225,780470536672171),(62471032839526844,2614331357804797),(955715309258709885,39995440903744126),(1018186342098236729,42609772261548923),(1973901651356946614,82605213165293049),(2992087993455183343,125214985426841972),(7958077638267313300,333035184018976993),(10950165631722496643,458250169445818965),(18908243269989809943,791285353464795958),(162216111791640976187,6788532997164186629),(181124355061630786130,7579818350628982587),(8493936444626657138167,355460177126097385631)],[(2,1),(573,24),(6235893,260964),(326522922,13664559),(14456381003,604980716),(3551978510342,148645674319),(157259264818083,6581095407456),(8234386744574538,344598360234129),(89575226705136919758,3748606568731844769),(3965827568085887484917,165964718360372820956)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked571 : NoPoint 571 := by
  apply packed (width:=48) pack571 [3,3,3,3,3,3,3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range560 (k : ℕ) (lo : 560≤k) (hi : k<576) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 560) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 561) h)
  · exact fun _ => checked562
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 563) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 564) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 565) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 566) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 567) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 568) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 569) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 570) h)
  · exact fun _ => checked571
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 572) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 573) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 574) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 575) h)

#print axioms range512
#print axioms range528
#print axioms range544
#print axioms range560
end OrdowskiExternalHigh.OrdowskiHighOrbit
