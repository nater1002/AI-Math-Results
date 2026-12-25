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

private def pack449 : Packet := ⟨71798771299708449,3388393513402120,[(106,5),(339,16),(445,21),(784,37),(1229,58),(9387,443),(10616,501),(62467,2948),(322951,15241),(385418,18189),(3020877,142564),(3406295,160753),(6427172,303317),(9833467,464070),(35927573,1695527),(189471332,8941705),(7993723517,377247137),(40158088917,1895177390),(128467990268,6062779307),(168626079185,7957956697),(297094069453,14020736004),(465720148638,21978692701),(3557135109919,167871584911),(4022855258557,189850277612),(23671411402704,1117122972971),(122379912272077,5775465142467),(146051323674781,6892588115438),(1144739177995544,54023581950533),(1290790501670325,60916170065971),(2435529679665869,114939752016504),(3726320181336194,175855922082475),(13614490223674451,642507518263929),(71798771299708449,3388393513402120),(3029162884811429309,142955035081152969)],[(2,1),(14010598,661201),(1140224465378,53810519489),(1377791144918134982,65021984272904209)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked449 : NoPoint 449 := by
  apply packed (width:=48) pack449 [2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack452 : Packet := ⟨1204353,56648,[(64,3),(85,4),(489,23),(1552,73),(16009,753),(49579,2332),(263904,12413),(313483,14745),(1204353,56648),(50896309,2393961)],[(2,1),(680,32),(6782,319),(39778,1871),(396632,18656),(23196190,1091057)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked452 : NoPoint 452 := by
  apply packed (width:=48) pack452 [4,4,4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack454 : Packet := ⟨16916040084175685,793909098494766,[(64,3),(213,10),(277,13),(3814,179),(7905,371),(27529,1292),(62963,2955),(90492,4247),(153455,7202),(704312,33055),(4379327,205532),(5083639,238587),(39964800,1875641),(45048439,2114228),(85013239,3989869),(130061678,6104097),(2686246799,126071809),(2816308477,132175906),(5502555276,258247715),(8318863753,390423621),(63734601547,2991213062),(72053465300,3381636683),(496055393347,23281033160),(2056275038688,96505769323),(2552330432035,119786802483),(4608605470723,216292571806),(11769541373481,552371946095),(39917229591166,1873408410091),(91604000555813,4299188766277),(1230769236816735,57762862371692),(1322373237372548,62062051137969),(5197888948934379,243949015785599),(16916040084175685,793909098494766),(715671572484313149,33588131152565771)],[(2,1),(19070,895),(1192206,55953),(31206146,1464577),(1950925170,91561455),(121966647818,5724178409),(3192492755982,149831109009),(199586147955830,9367042050455),(326602650548272394,15328221887186153)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked454 : NoPoint 454 := by
  apply packed (width:=48) pack454 [16,16,16,16,16,16,16,16,16] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack456 : Packet := ⟨1025,48,[(43,2),(64,3),(299,14),(363,17),(1025,48),(43413,2033)],[(2,1),(19838,929)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked456 : NoPoint 456 := by
  apply packed (width:=48) pack456 [14,14] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack457 : Packet := ⟨6983244756398928218113,326662411570389853632,[(43,2),(64,3),(107,5),(171,8),(962,45),(2095,98),(28197,1319),(30292,1417),(119073,5570),(149365,6987),(716533,33518),(865898,40505),(1582431,74023),(7195622,336597),(8778053,410620),(33529781,1568457),(42307834,1979077),(583531623,27296458),(1209371080,56571993),(6630387023,310156423),(7839758103,366728416),(14470145126,676884839),(22309903229,1043613255),(59089951584,2764111349),(2504087869757,117136289913),(5067265691098,237036691175),(7571353560855,354172981088),(12638619251953,591209672263),(20209972812808,945382653351),(113688483315993,5318122939018),(247586939444794,11581628531387),(3332318696098315,155879293847049),(3579905635543109,167460922378436),(14072035602727642,658262060982357),(17651941238270751,825722983360793),(84679800555810646,3961153994425529),(102331741794081397,4786876977786322),(187011542349892043,8748030972211851),(850377911193649569,39779000866633726),(1037389453543541612,48527031838845577),(3962546271824274405,185360096383170457),(4999935725367816017,233887128222016034),(68961710701605882626,3225892763269378899),(142923357128579581269,6685672654760773832),(783578496344503788971,36654256037073248059),(926501853473083370240,43339928691834021891),(1710080349817587159211,79994184728907269950),(2636582203290670529451,123334113420741291841),(6983244756398928218113,326662411570389853632),(295932861972045655690197,13843155399377115144385)],[(2,1),(56699078,2652271),(27896484266010490,1304942493433327),(135318232574870306673598,6329919933258148510849)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked457 : NoPoint 457 := by
  apply packed (width:=48) pack457 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack463 : Packet := ⟨247512720456368,11502891625161,[(22,1),(43,2),(581,27),(624,29),(3701,172),(15428,717),(19129,889),(34557,1606),(53686,2495),(88243,4101),(230172,10697),(548587,25495),(3521694,163667),(4070281,189162),(15732537,731153),(334453558,15543375),(1019093211,47361278),(1353546769,62904653),(9140373825,424789196),(19634294419,912483045),(48408962663,2249755286),(68043257082,3162238331),(116452219745,5411993617),(184495476827,8574231948),(300947696572,13986225565),(1388286263115,64519134208),(7242379012147,336581896605),(8630665275262,401101030813),(119441027590553,5550895297174),(128071692865815,5951996327987),(247512720456368,11502891625161),(10523605952033271,489073444584749)],[(2,1),(24078,1119),(387529,18010),(59408454,2760945),(956163063,44436666),(146580434758,6812170511),(2359172609913,109640049234),(4830813381536807,224506937206046)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked463 : NoPoint 463 := by
  apply packed (width:=48) pack463 [9,9,9,9,9,9,9,9] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range448 (k : ℕ) (lo : 448≤k) (hi : k<464) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 448) h)
  · exact fun _ => checked449
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 450) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 451) h)
  · exact fun _ => checked452
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 453) h)
  · exact fun _ => checked454
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 455) h)
  · exact fun _ => checked456
  · exact fun _ => checked457
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 458) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 459) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 460) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 461) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 462) h)
  · exact fun _ => checked463

private def pack467 : Packet := ⟨1625626,75225,[(22,1),(43,2),(65,3),(108,5),(389,18),(1275,59),(27164,1257),(82767,3830),(275465,12747),(358232,16577),(633697,29324),(991929,45901),(1625626,75225),(69268221,3205351)],[(2,1),(31878823,1475176)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked467 : NoPoint 467 := by
  apply packed (width:=48) pack467 [8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack470 : Packet := ⟨1691,78,[(22,1),(65,3),(542,25),(1149,53),(1691,78),(72171,3329)],[(2,1),(33278,1535)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked470 : NoPoint 470 := by
  apply packed (width:=48) pack470 [5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack472 : Packet := ⟨306917,14127,[(22,1),(65,3),(87,4),(152,7),(239,11),(1108,51),(5779,266),(24224,1115),(30003,1381),(54227,2496),(84230,3877),(222687,10250),(306917,14127),(13113201,603584)],[(2,1),(238,11),(1890,87),(37998,1749),(301138,13861),(6054110,278663)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked472 : NoPoint 472 := by
  apply packed (width:=48) pack472 [22,22,22,22,22,22] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack477 : Packet := ⟨8777860001,401910600,[(22,1),(131,6),(415,19),(546,25),(2599,119),(26536,1215),(29135,1334),(84806,3883),(198747,9100),(879794,40283),(1958335,89666),(4796464,219615),(6754799,309281),(72344454,3312425),(296132615,13558981),(368477069,16871406),(1401563822,64173199),(7376296179,337737401),(8777860001,401910600),(376046416221,17217982601)],[(2,1),(74410,3407),(27898990,1277407),(174155636198,7974038801)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked477 : NoPoint 477 := by
  apply packed (width:=48) pack477 [10,10,10,10] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack479 : Packet := ⟨2989440,136591,[(22,1),(175,8),(197,9),(766,35),(1729,79),(37075,1694),(75879,3467),(264712,12095),(340591,15562),(2648849,121029),(2989440,136591),(128205329,5857851)],[(2,1),(481,22),(3830,175),(185375,8470),(1475318,67409),(59448209,2716258)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked479 : NoPoint 479 := by
  apply packed (width:=48) pack479 [17,17,17,17,17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range464 (k : ℕ) (lo : 464≤k) (hi : k<480) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 464) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 465) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 466) h)
  · exact fun _ => checked467
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 468) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 469) h)
  · exact fun _ => checked470
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 471) h)
  · exact fun _ => checked472
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 473) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 474) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 475) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 476) h)
  · exact fun _ => checked477
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 478) h)
  · exact fun _ => checked479

private def pack481 : Packet := ⟨1859131879201,84769117080,[(22,1),(307,14),(329,15),(636,29),(965,44),(4496,205),(18949,864),(23445,1069),(42394,1933),(65839,3002),(898301,40959),(964140,43961),(41392181,1887321),(42356321,1931282),(592024354,26993987),(634380675,28925269),(1226405029,55919256),(1860785704,84844525),(8669547845,395297356),(36538977084,1666033949),(45208524929,2061331305),(81747502013,3727365254),(126956026942,5788696559),(1732175852259,78980420521),(1859131879201,84769117080),(79815714778701,3639283337881)],[(2,1),(7698,351),(4952378,225809),(89533342,4082369),(57599644182,2626317711),(37055681557078,1689593645041)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked481 : NoPoint 481 := by
  apply packed (width:=48) pack481 [9,9,9,9,9,9] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack482 : Packet := ⟨483,22,[(22,1),(461,21),(483,22),(20747,945)],[(2,1),(9638,439)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked482 : NoPoint 482 := by
  apply packed (width:=48) pack482 [15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack487 : Packet := ⟨51906073840568,2352088722477,[(309,14),(331,15),(971,44),(4215,191),(5186,235),(9401,426),(33389,1513),(76179,3452),(414284,18773),(490463,22225),(3357062,152123),(3847525,174348),(7204587,326471),(155143852,7030239),(162348439,7356710),(317492291,14386949),(2067302185,93678404),(2384794476,108065353),(13991274565,634005169),(30367343606,1376075691),(105093305383,4762232242),(135460648989,6138307933),(240553954372,10900540175),(1097676466477,49740468633),(2435906887326,110381477441),(3533583353803,160121946074),(51906073840568,2352088722477),(2287400832338795,103652025735062)],[(2,1),(485,22),(7790,353),(314117,14234),(39906521510,1808337103),(1609151718827,72917624674),(25832759943098,1170594091151),(1041655060165163,47201896395614)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked487 : NoPoint 487 := by
  apply packed (width:=48) pack487 [2,2,2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack490 : Packet := ⟨1039681,46968,[(155,7),(332,15),(487,22),(2280,103),(9607,434),(40708,1839),(50315,2273),(141338,6385),(1039681,46968),(45887302,2072977)],[(2,1),(198,9),(3918,177),(64482,2913),(1272042,57465),(20934958,945745)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked490 : NoPoint 490 := by
  apply packed (width:=48) pack490 [19,19,19,19,19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range480 (k : ℕ) (lo : 480≤k) (hi : k<496) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 480) h)
  · exact fun _ => checked481
  · exact fun _ => checked482
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 483) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 484) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 485) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 486) h)
  · exact fun _ => checked487
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 488) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 489) h)
  · exact fun _ => checked490
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 491) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 492) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 493) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 494) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 495) h)

private def pack497 : Packet := ⟨1201887,53912,[(67,3),(156,7),(379,17),(2051,92),(12685,569),(65476,2937),(143637,6443),(352750,15823),(1201887,53912),(53235778,2387951)],[(2,1),(4258,191),(69578,3121),(24390490,1094063)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked497 : NoPoint 497 := by
  apply packed (width:=48) pack497 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack499 : Packet := ⟨4490,201,[(45,2),(67,3),(1452,65),(1519,68),(4490,201),(199079,8912)],[(2,1),(91319,4088)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked499 : NoPoint 499 := by
  apply packed (width:=48) pack499 [29,29] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack500 : Packet := ⟨930249,41602,[(45,2),(67,3),(246,11),(559,25),(805,36),(1364,61),(14445,646),(15809,707),(30254,1353),(76317,3413),(259205,11592),(335522,15005),(930249,41602),(41266478,1845493)],[(2,1),(1252,56),(1498,67),(153998,6887),(184252,8240),(18940502,847045)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked500 : NoPoint 500 := by
  apply packed (width:=48) pack500 [3,3,3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack504 : Packet := ⟨449,20,[(45,2),(202,9),(449,20),(19958,889)],[(2,1),(110,5),(1010,45),(9182,409)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked504 : NoPoint 504 := by
  apply packed (width:=48) pack504 [6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack505 : Packet := ⟨809,36,[(45,2),(382,17),(809,36),(35978,1601)],[(2,1),(16562,737)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked505 : NoPoint 505 := by
  apply packed (width:=48) pack505 [5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack507 : Packet := ⟨1351,60,[(23,1),(45,2),(653,29),(698,31),(1351,60),(60142,2671)],[(2,1),(27718,1231)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked507 : NoPoint 507 := by
  apply packed (width:=48) pack507 [13,13] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack508 : Packet := ⟨44757606858751,1985797689600,[(23,1),(45,2),(248,11),(293,13),(4350,193),(22043,978),(26393,1171),(48436,2149),(171701,7618),(735240,32621),(906941,40239),(2549122,113099),(3456063,153338),(6005185,266437),(9461248,419775),(100617665,4464187),(110078913,4883962),(210696578,9348149),(320775491,14232111),(852247560,37812371),(1173023051,52044482),(5544339764,245990299),(17806042343,790015379),(23350382107,1036005678),(41156424450,1826021057),(229132504357,10166110963),(3249011485448,144151574539),(3478143989805,154317685502),(20639731434473,915740002049),(24117875424278,1070057687551),(44757606858751,1985797689600),(1993452577209322,88445156029951)],[(2,1),(1014,45),(14222,631),(83822,3719),(1175514,52155),(97161602,4310849),(116084098,5150399),(9594880986,425704005),(134557952878,5970043769),(793060744078,35186380681),(11121829482486,493451389395),(919270012599298,40786011479551)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked508 : NoPoint 508 := by
  apply packed (width:=48) pack508 [8,8,8,8,8,8,8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range496 (k : ℕ) (lo : 496≤k) (hi : k<512) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 496) h)
  · exact fun _ => checked497
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 498) h)
  · exact fun _ => checked499
  · exact fun _ => checked500
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 501) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 502) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 503) h)
  · exact fun _ => checked504
  · exact fun _ => checked505
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 506) h)
  · exact fun _ => checked507
  · exact fun _ => checked508
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 509) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 510) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 511) h)

#print axioms range448
#print axioms range464
#print axioms range480
#print axioms range496
end OrdowskiExternalHigh.OrdowskiHighOrbit
