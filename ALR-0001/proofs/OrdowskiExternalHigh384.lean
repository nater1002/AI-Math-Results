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

private def pack384 : Packet := ⟨4801,245,[(20,1),(39,2),(98,5),(921,47),(1940,99),(2861,146),(4801,245),(185299,9456)],[(2,1),(34,2),(254,13),(862,44),(1058,54),(3586,183),(24926,1272),(84478,4311)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked384 : NoPoint 384 := by
  apply packed (width:=48) pack384 [5,5,5,5,5,5,5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack386 : Packet := ⟨111555,5678,[(20,1),(39,2),(59,3),(275,14),(334,17),(6287,320),(6621,337),(32771,1668),(39392,2005),(72163,3673),(111555,5678),(4311253,219437)],[(2,1),(1968598,100199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked386 : NoPoint 386 := by
  apply packed (width:=48) pack386 [4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack387 : Packet := ⟨3482,177,[(20,1),(59,3),(1141,58),(2341,119),(3482,177),(134657,6845)],[(2,1),(61535,3128)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked387 : NoPoint 387 := by
  apply packed (width:=48) pack387 [33,33] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack388 : Packet := ⟨62809633,3188676,[(20,1),(59,3),(197,10),(847,43),(10361,526),(11208,569),(100025,5078),(111233,5647),(1434821,72842),(5850517,297015),(18986372,963887),(43823261,2224789),(62809633,3188676),(2430589315,123394477)],[(2,1),(196,10),(1162,59),(25804,1310),(467348,23726),(10377446,526835),(61374812,3115834),(1111587022,56432281)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked388 : NoPoint 388 := by
  apply packed (width:=48) pack388 [15,15,15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack391 : Packet := ⟨7338680,371133,[(20,1),(79,4),(178,9),(435,22),(613,31),(1048,53),(2709,137),(52519,2656),(107747,5449),(160266,8105),(268013,13554),(696292,35213),(1660597,83980),(5678083,287153),(7338680,371133),(284547923,14390207)],[(2,1),(117,6),(1562,79),(909077,45974),(12052458,609519),(130435643,6596414)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked391 : NoPoint 391 := by
  apply packed (width:=48) pack391 [39,39,39,39,39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack392 : Packet := ⟨99,5,[(20,1),(79,4),(99,5),(3841,194)],[(2,1),(1762,89)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked392 : NoPoint 392 := by
  apply packed (width:=48) pack392 [52,52] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack393 : Packet := ⟨46437143,2342444,[(20,1),(99,5),(119,6),(337,17),(1467,74),(1804,91),(3271,165),(5075,256),(8346,421),(105227,5308),(113573,5729),(218800,11037),(332373,16766),(551173,27803),(2537065,127978),(5625303,283759),(8162368,411737),(38274775,1930707),(46437143,2342444),(1802886209,90943579)],[(2,1),(827706206,41752255)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked393 : NoPoint 393 := by
  apply packed (width:=48) pack393 [7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack395 : Packet := ⟨159,8,[(20,1),(139,7),(159,8),(6181,311)],[(2,1),(77,4),(397,20),(2842,143)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked395 : NoPoint 395 := by
  apply packed (width:=48) pack395 [46,46,46,46] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack396 : Packet := ⟨199,10,[(20,1),(179,9),(199,10),(7741,389)],[(2,1),(178,9),(218,11),(3562,179)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked396 : NoPoint 396 := by
  apply packed (width:=48) pack396 [19,19,19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack397 : Packet := ⟨838721786045180184649,42094239791738433660,[(20,1),(259,13),(797,40),(3447,173),(31820,1597),(35267,1770),(102354,5137),(137621,6907),(377596,18951),(515217,25858),(892813,44809),(2300843,115476),(3193656,160285),(8688155,436046),(11881811,596331),(115624454,5803025),(474379627,23808431),(1538763335,77228318),(18939539647,950548247),(20478302982,1027776565),(797115052963,40006057717),(817593355945,41033834282),(10608235324303,532412069101),(32642299328854,1638270041585),(141177432639719,7085492235441),(1303239193086325,65407700160554),(1444416625726044,72493192395995),(4192072444538413,210394084952544),(5636489070264457,282887277348539),(15465050585067327,776168639649622),(21101539655331784,1059055916998161),(36566590240399111,1835224556647783),(94234720136130006,4729505030293727),(130801310376529117,6564729586941510),(355837340889188240,17858964204176747),(486638651265717357,24423693791118257),(4735585202280644453,237672208324241060),(19428979460388295169,975112527088082497),(63022523583445529960,3163009789588488551),(775699262461734654689,38931230002149945109),(838721786045180184649,42094239791738433660),(32647127132178581671351,1638512342088210424189)],[(2,1),(4762,239),(34609012369761663242,1736976539643042191),(15033969625229797793722,754533306461703317329)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked397 : NoPoint 397 := by
  apply packed (width:=48) pack397 [6,6,6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range384 (k : ℕ) (lo : 384≤k) (hi : k<400) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked384
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 385) h)
  · exact fun _ => checked386
  · exact fun _ => checked387
  · exact fun _ => checked388
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 389) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 390) h)
  · exact fun _ => checked391
  · exact fun _ => checked392
  · exact fun _ => checked393
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 394) h)
  · exact fun _ => checked395
  · exact fun _ => checked396
  · exact fun _ => checked397
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 398) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 399) h)

private def pack401 : Packet := ⟨801,40,[(801,40),(32060,1601)],[(2,1),(14438,721)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked401 : NoPoint 401 := by
  apply packed (width:=48) pack401 [6,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack402 : Packet := ⟨401,20,[(401,20),(16060,801)],[(2,1),(7238,361)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked402 : NoPoint 402 := by
  apply packed (width:=48) pack402 [43,43] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack404 : Packet := ⟨201,10,[(201,10),(8060,401)],[(2,1),(200,10),(3638,181)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked404 : NoPoint 404 := by
  apply packed (width:=48) pack404 [48,48,48] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack405 : Packet := ⟨161,8,[(161,8),(6460,321)],[(2,1),(2918,145)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked405 : NoPoint 405 := by
  apply packed (width:=48) pack405 [8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack406 : Packet := ⟨59468095,2951352,[(121,6),(141,7),(403,20),(1753,87),(12674,629),(14427,716),(70382,3493),(84809,4209),(664045,32956),(2740989,136033),(6146023,305022),(8887012,441055),(59468095,2951352),(2387610812,118495135)],[(2,1),(2438,121),(4902742,243319),(1079312722,53565391)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked406 : NoPoint 406 := by
  apply packed (width:=48) pack406 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack407 : Packet := ⟨2663,132,[(101,5),(121,6),(343,17),(464,23),(2663,132),(106984,5303)],[(2,1),(35,2),(14243,706),(48398,2399)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked407 : NoPoint 407 := by
  apply packed (width:=48) pack407 [31,31,31,31] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack409 : Packet := ⟨25052977273092427986049,1238789998647218582160,[(81,4),(182,9),(1355,67),(1537,76),(2892,143),(4429,219),(20608,1019),(45645,2257),(111898,5533),(1500319,74186),(19616045,969951),(40732409,2014088),(101080863,4998127),(445055861,22006596),(546136724,27004723),(991192585,49011319),(1537329309,76016042),(11752497748,581123613),(25042324805,1238263268),(111921796968,5534176685),(4501914203525,222605330668),(18119578611068,895955499357),(40741071425661,2014516329382),(303307078590695,14997569805031),(344048150016356,17012086134413),(647355228607051,32009655939444),(991403378623407,49021742073857),(4612968743100679,228096624234872),(10217340864824765,505214990543601),(25047650472750209,1238526605322074),(335836797010577482,16606060859730563),(4390926011610257475,217117317781819393),(9117688820231092432,450840696423369349),(22626303652072442339,1118798710628558091),(99622903428520861788,4926035538937601713),(122249207080593304127,6044834249566159804),(221872110509114165915,10970869788503761517),(344121317589707470042,17015704038069921321),(2630721333637066456209,130080798054993210764),(5605563984863840382460,277177300148056342849),(25052977273092427986049,1238789998647218582160),(1007724654908560959824420,49828777246036799629249)],[(2,1),(1638,81),(294478,14561),(1031924994,51025407),(185511442074,9172950447),(27347250612054,1352234514063),(4916275821691374,243094194039903),(17227867249430452418,851863210267547009),(3097091858307367230378,153141336342629291889),(456559154900527544131342,22575397275797990821729)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked409 : NoPoint 409 := by
  apply packed (width:=48) pack409 [12,12,12,12,12,12,12,12,12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack412 : Packet := ⟨103537981567,5100950232,[(61,3),(142,7),(203,10),(751,37),(954,47),(4567,225),(14655,722),(33877,1669),(455056,22419),(4584437,225859),(60052737,2958586),(124689911,6143031),(434122470,21387679),(1861179791,91693747),(2295302261,113081426),(8747086574,430938025),(11042388835,544019451),(30831864244,1518976927),(103537981567,5100950232),(4172351126924,205556986207)],[(2,1),(1238,61),(37490,1847),(4163258,205109),(5073370,249947),(563396818,27756569),(17060050678,840488371),(1894515532450,93336081103)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked412 : NoPoint 412 := by
  apply packed (width:=48) pack412 [11,11,11,11,11,11,11,11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack414 : Packet := ⟨24335,1196,[(41,2),(61,3),(468,23),(997,49),(7447,366),(8444,415),(24335,1196),(981844,48255)],[(2,1),(182,9),(27326,1343),(446474,21943)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked414 : NoPoint 414 := by
  apply packed (width:=48) pack414 [4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range400 (k : ℕ) (lo : 400≤k) (hi : k<416) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 400) h)
  · exact fun _ => checked401
  · exact fun _ => checked402
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 403) h)
  · exact fun _ => checked404
  · exact fun _ => checked405
  · exact fun _ => checked406
  · exact fun _ => checked407
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 408) h)
  · exact fun _ => checked409
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 410) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 411) h)
  · exact fun _ => checked412
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 413) h)
  · exact fun _ => checked414
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 415) h)

private def pack416 : Packet := ⟨5201,255,[(41,2),(61,3),(102,5),(979,48),(1081,53),(2060,101),(5201,255),(210100,10301)],[(2,1),(938,46),(1142,56),(95678,4691)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked416 : NoPoint 416 := by
  apply packed (width:=48) pack416 [12,12,12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack417 : Packet := ⟨85322647,4178268,[(41,2),(102,5),(143,7),(245,12),(388,19),(2185,107),(9128,447),(11313,554),(144884,7095),(156197,7649),(769672,37691),(4004557,196104),(4774229,233795),(8778786,429899),(13553015,663694),(35884816,1757287),(85322647,4178268),(3448790696,168888007)],[(2,1),(22238,1089),(792298,38799),(1571692462,76966111)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked417 : NoPoint 417 := by
  apply packed (width:=48) pack417 [14,14,14,14] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack418 : Packet := ⟨33857,1656,[(41,2),(184,9),(3721,182),(15068,737),(33857,1656),(1369348,66977)],[(2,1),(306,15),(838,41),(8362,409),(22878,1119),(624494,30545)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked418 : NoPoint 418 := by
  apply packed (width:=48) pack418 [54,54,54,54,54,54] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack421 : Packet := ⟨3879474045914926879468217167061449,189073995951839020880499780706260,[(21,1),(41,2),(554,27),(2811,137),(3365,164),(12906,629),(16271,793),(45448,2215),(61719,3008),(107167,5223),(168886,8231),(444939,21685),(4173337,203396),(4618276,225081),(36501269,1778963),(114122083,5561970),(378867518,18464873),(871857119,42491716),(2122581756,103448305),(7239602387,352836631),(23841388917,1161958198),(174129324806,8486544017),(197970713723,9648502215),(1955865748313,95323063952),(4109702210349,200294630119),(6065567958662,295617694071),(10175270169011,495912324190),(16240838127673,791530018261),(42656946424357,2078972360712),(58897784552030,2870502378973),(219350300080447,10690479497631),(278248084632477,13560981876604),(1610590723242832,78495388880651),(21215927486789293,1034001037325067),(22826518210032125,1112496426205718),(44042445696821418,2146497463530785),(1784524346082888845,86972394967437118),(1828566791779710263,89118892430967903),(3613091137862599108,176091287398405021),(48798751583993498667,2378305628610233176),(247606849057830092443,12067619430449570901),(296405600641823591110,14445925059059804077),(1136823650983300865773,55405394607628983132),(1433229251625124456883,69851319666688787209),(4003282154233549779539,195108033941006557550),(5436511405858674236422,264959353607695344759),(9439793560092224015961,460067387548701902309),(14876304965950898252383,725026741156397247068),(39192403491994020520727,1910120869861496396445),(367607936393897082938926,17916114569909864815073),(406800339885891103459653,19826235439771361211518),(3215210315595134807156497,156699762648309393295699),(10052431286671295524929144,489925523384699541098615),(33372504175609021381943929,1626476332802408016591544),(76797439637889338288817002,3742878188989515574281703),(186967383451387697959577933,9112232710781439165154950),(637699589992052432167550801,31079576321333833069746553),(2100066153427544994462230336,102350961674782938374394609),(15338162663984867393403163153,747536308044814401690508816),(17438228817412412387865393489,849887269719597340064903425),(172282222020696578884191704554,8396521735521190462274639641),(362002672858805570156248802597,17642930740761978264614182707),(534284894879502149040440507151,26039452476283168726888822348),(896287567738307719196689309748,43682383217045146991503005055),(1430572462617809868237129816899,69721835693328315718391827403),(3757432492973927455670948943546,183126054603701778428286659861),(5188004955591737323908078760445,252847890297030094146678487264),(19321447359749139427395185224881,941669725494792060868322121653),(24509452315340876751303263985326,1194517615791822155015000608917),(141868708936453523183911505151511,6914257804453902835943325166238),(1868802668489236678142152830954969,91079869073692559022278227770011),(2010671377425690201326064336106480,97994126878146461858221552936249),(3879474045914926879468217167061449,189073995951839020880499780706260),(157189633214022765380054751018564440,7660953964951707297078212781186649)],[(2,1),(25258,1231),(32024317301288731662645161872418,1560769724999225711871573928639),(71841204203894374031753973343212562,3501326054011248837707217605648929)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked421 : NoPoint 421 := by
  apply packed (width:=48) pack421 [1,1,1,1] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack422 : Packet := ⟨7022501,341850,[(21,1),(41,2),(226,11),(493,24),(719,35),(2650,129),(53719,2615),(163807,7974),(217526,10589),(598859,29152),(3211821,156349),(3810680,185501),(7022501,341850),(284710720,13859501)],[(2,1),(842,41),(1742858,84841),(130215698,6338801)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked422 : NoPoint 422 := by
  apply packed (width:=48) pack422 [16,16,16,16] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack423 : Packet := ⟨4607,224,[(21,1),(41,2),(144,7),(617,30),(1995,97),(2612,127),(4607,224),(186892,9087)],[(2,1),(85538,4159)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked423 : NoPoint 423 := by
  apply packed (width:=48) pack423 [12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack427 : Packet := ⟨62,3,[(21,1),(41,2),(62,3),(2521,122)],[(2,1),(1157,56)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked427 : NoPoint 427 := by
  apply packed (width:=48) pack427 [125,125] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack428 : Packet := ⟨1850887,89466,[(21,1),(62,3),(269,13),(331,16),(1924,93),(19571,946),(99779,4823),(119350,5769),(577179,27899),(1273708,61567),(1850887,89466),(75309188,3640207)],[(2,1),(17978,869),(21826,1055),(34589674,1671955)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked428 : NoPoint 428 := by
  apply packed (width:=48) pack428 [7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack429 : Packet := ⟨1524095,73584,[(21,1),(62,3),(145,7),(1367,66),(1512,73),(19511,942),(21023,1015),(208718,10077),(438459,21169),(1085636,52415),(1524095,73584),(62049436,2995775)],[(2,1),(310,15),(10294,497),(31462,1519),(1043590,50385),(28519346,1376927)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked429 : NoPoint 429 := by
  apply packed (width:=48) pack429 [8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack430 : Packet := ⟨2862251,138030,[(21,1),(62,3),(83,4),(311,15),(394,19),(2675,129),(21794,1051),(133439,6435),(155233,7486),(599138,28893),(754371,36379),(2107880,101651),(2862251,138030),(116597920,5622851)],[(2,1),(518,25),(1176482,56735),(53628398,2586191)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked430 : NoPoint 430 := by
  apply packed (width:=48) pack430 [7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range416 (k : ℕ) (lo : 416≤k) (hi : k<432) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked416
  · exact fun _ => checked417
  · exact fun _ => checked418
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 419) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 420) h)
  · exact fun _ => checked421
  · exact fun _ => checked422
  · exact fun _ => checked423
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 424) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 425) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 426) h)
  · exact fun _ => checked427
  · exact fun _ => checked428
  · exact fun _ => checked429
  · exact fun _ => checked430
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 431) h)

private def pack432 : Packet := ⟨1351,65,[(21,1),(83,4),(104,5),(187,9),(291,14),(1060,51),(1351,65),(55100,2651)],[(2,1),(25378,1221)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked432 : NoPoint 432 := by
  apply packed (width:=48) pack432 [16,16] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack435 : Packet := ⟨146,7,[(21,1),(125,6),(146,7),(5965,286)],[(2,1),(2753,132)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked435 : NoPoint 435 := by
  apply packed (width:=48) pack435 [19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack436 : Packet := ⟨158070671986249,7570212227550,[(21,1),(167,8),(355,17),(522,25),(877,42),(1399,67),(19064,913),(58591,2806),(136246,6525),(331083,15856),(1791661,85805),(2122744,101661),(3914405,187466),(17780364,851525),(181718045,8702716),(744652544,35662389),(926370589,44365105),(1671023133,80027494),(9281486254,444502575),(20233995641,969032644),(49749477536,2382567863),(169482428249,8116736233),(2253021044773,107900138892),(2422503473022,116016875125),(4675524517795,223917014017),(7098027990817,339933889142),(18871580499429,903784792301),(139199091486820,6666427435249),(158070671986249,7570212227550),(6462025970936780,309474916537249)],[(2,1),(438,21),(16788,804),(643102,30799),(779348,37324),(29854662,1429779),(1143649362,54770871),(43810037548,2098120276),(53091523802,2542622851),(2033789138988,97400834796),(77908825470738,3731156044329),(2984471187239302,142930247531149)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked436 : NoPoint 436 := by
  apply packed (width:=48) pack436 [18,18,18,18,18,18,18,18,18,18,18,18] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack437 : Packet := ⟨4599,220,[(21,1),(209,10),(439,21),(4160,199),(4599,220),(188120,8999)],[(2,1),(86942,4159)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked437 : NoPoint 437 := by
  apply packed (width:=48) pack437 [29,29] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack442 : Packet := ⟨883,42,[(883,42),(37107,1765)],[(2,1),(16798,799)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked442 : NoPoint 442 := by
  apply packed (width:=48) pack442 [36,36] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack444 : Packet := ⟨295,14,[(295,14),(12411,589)],[(2,1),(146,7),(442,21),(5626,267)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked444 : NoPoint 444 := by
  apply packed (width:=48) pack444 [7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack445 : Packet := ⟨43468489,2060604,[(211,10),(232,11),(443,21),(4662,221),(196247,9303),(1967132,93251),(2163379,102554),(4130511,195805),(43468489,2060604),(1829807049,86741173)],[(2,1),(358,17),(97902,4641),(26750198,1268081),(830031802,39347281)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked445 : NoPoint 445 := by
  apply packed (width:=48) pack445 [33,33,33,33,33] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range432 (k : ℕ) (lo : 432≤k) (hi : k<448) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked432
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 433) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 434) h)
  · exact fun _ => checked435
  · exact fun _ => checked436
  · exact fun _ => checked437
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 438) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 439) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 440) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 441) h)
  · exact fun _ => checked442
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 443) h)
  · exact fun _ => checked444
  · exact fun _ => checked445
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 446) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 447) h)

#print axioms range384
#print axioms range400
#print axioms range416
#print axioms range432
end OrdowskiExternalHigh.OrdowskiHighOrbit
