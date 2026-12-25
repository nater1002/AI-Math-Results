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

private def pack320 : Packet := ⟨161,9,[(18,1),(143,8),(161,9),(5617,314)],[(2,1),(142,8),(178,10),(2558,143)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked320 : NoPoint 320 := by
  apply packed (width:=48) pack320 [21,21,21,21] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack322 : Packet := ⟨323,18,[(18,1),(305,17),(323,18),(11287,629)],[(2,1),(5150,287)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked322 : NoPoint 322 := by
  apply packed (width:=48) pack322 [98,98] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack323 : Packet := ⟨18,1,[(18,1),(629,35)],[(2,1),(287,16)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked323 : NoPoint 323 := by
  apply packed (width:=48) pack323 [177,177] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack325 : Packet := ⟨649,36,[(649,36),(23382,1297)],[(2,1),(10402,577)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked325 : NoPoint 325 := by
  apply packed (width:=48) pack325 [93,93] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack326 : Packet := ⟨325,18,[(325,18),(11718,649)],[(2,1),(5218,289)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked326 : NoPoint 326 := by
  apply packed (width:=48) pack326 [44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack327 : Packet := ⟨217,12,[(217,12),(7830,433)],[(2,1),(107,6),(325,18),(3490,193)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked327 : NoPoint 327 := by
  apply packed (width:=48) pack327 [104,104,104,104] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack328 : Packet := ⟨163,9,[(163,9),(5886,325)],[(2,1),(162,9),(2626,145)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked328 : NoPoint 328 := by
  apply packed (width:=48) pack328 [115,115,115] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack329 : Packet := ⟨2376415,131016,[(127,7),(526,29),(1179,65),(1705,94),(2884,159),(13241,730),(16125,889),(29366,1619),(74857,4127),(328794,18127),(2376415,131016),(85879734,4734703)],[(2,1),(562,31),(2630,145),(146830,8095),(686954,37873),(38351434,2114383)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked329 : NoPoint 329 := by
  apply packed (width:=48) pack329 [42,42,42,42,42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack330 : Packet := ⟨109,6,[(109,6),(3942,217)],[(2,1),(1762,97)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked330 : NoPoint 330 := by
  apply packed (width:=48) pack330 [118,118] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack331 : Packet := ⟨2785589801443970,153109862634573,[(91,5),(473,26),(564,31),(3857,212),(8278,455),(28691,1577),(36969,2032),(65660,3609),(168289,9250),(233949,12859),(636187,34968),(870136,47827),(10207683,561065),(21285502,1169957),(31493185,1731022),(52778687,2900979),(928730864,51047665),(981509551,53948644),(1910240415,104996309),(4801990381,263941262),(54732134606,3008350191),(59534124987,3272291453),(173800384580,9552933097),(233334509567,12825224550),(640469403714,35203382197),(873803913281,48028606747),(1514273316995,83231988944),(5416623864266,297724573579),(12347521045527,678681136102),(79501750137428,4369811390191),(91849271182955,5048492526293),(538748106052203,29612274021656),(2785589801443970,153109862634573),(100819980958035123,5541567328866284)],[(2,1),(44683,2456),(10192778324818,560245764961),(45108184929155723,2479370076174824)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked331 : NoPoint 331 := by
  apply packed (width:=48) pack331 [8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack332 : Packet := ⟨13447,738,[(73,4),(91,5),(164,9),(1403,77),(1567,86),(2970,163),(13447,738),(487062,26731)],[(2,1),(1330,73),(1658,91),(218122,11971)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked332 : NoPoint 332 := by
  apply packed (width:=48) pack332 [62,62,62,62] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack333 : Packet := ⟨73,4,[(73,4),(2646,145)],[(2,1),(1186,65)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked333 : NoPoint 333 := by
  apply packed (width:=48) pack333 [24,24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack334 : Packet := ⟨63804373719695,3491219999244,[(55,3),(73,4),(128,7),(201,11),(530,29),(2851,156),(3381,185),(9613,526),(22607,1237),(258290,14133),(280897,15370),(1100981,60243),(7987764,437071),(144880733,7927521),(1022152895,55929718),(3211339418,175716675),(4233492313,231646393),(49779754861,2723826998),(103793002035,5679300389),(257365758931,14082427776),(361158760966,19761728165),(2063159563761,112891068601),(4487477888488,245543865367),(6550637452249,358434933968),(11038115340737,603978799335),(17588752792986,962413733303),(63804373719695,3491219999244),(2314546206702006,126646333706087)],[(2,1),(1334,73),(1898458,103879),(42140782,2305841),(249822646,13669687),(5545406674,303431153),(7891479494078,431802546239),(1038458732308106,56821933721207)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked334 : NoPoint 334 := by
  apply packed (width:=48) pack334 [4,4,4,4,4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack335 : Packet := ⟨604,33,[(55,3),(183,10),(604,33),(21927,1198)],[(2,1),(9847,538)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked335 : NoPoint 335 := by
  apply packed (width:=48) pack335 [41,41] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range320 (k : ℕ) (lo : 320≤k) (hi : k<336) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked320
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 321) h)
  · exact fun _ => checked322
  · exact fun _ => checked323
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 324) h)
  · exact fun _ => checked325
  · exact fun _ => checked326
  · exact fun _ => checked327
  · exact fun _ => checked328
  · exact fun _ => checked329
  · exact fun _ => checked330
  · exact fun _ => checked331
  · exact fun _ => checked332
  · exact fun _ => checked333
  · exact fun _ => checked334
  · exact fun _ => checked335

private def pack336 : Packet := ⟨55,3,[(55,3),(1998,109)],[(2,1),(898,49)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked336 : NoPoint 336 := by
  apply packed (width:=48) pack336 [59,59] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack337 : Packet := ⟨2063810353129713793,112422913565764752,[(37,2),(55,3),(202,11),(257,14),(3029,165),(6315,344),(28289,1541),(34604,1885),(132101,7196),(430907,23473),(563008,30669),(2682939,146149),(5928886,322967),(67900685,3698786),(73829571,4021753),(289389398,15764045),(363218969,19785798),(1015827336,55335641),(36933003065,2011868874),(74881833466,4079073389),(111814836531,6090942263),(410326343059,22351900178),(522141179590,28442842441),(6153879318549,335223167029),(12829899816688,698889176499),(57473478585301,3130779873025),(70303378401989,3829669049524),(268383613791268,14619787021597),(875454219775793,47689030114315),(1143837833567061,62308817135912),(5450805554044037,296924298657963),(12045448941655135,656157414451838),(137950743912250522,7514655857628181),(149996192853905657,8170813272080019),(587939322473967493,32027095673868238),(737935515327873150,40197908945948257),(2063810353129713793,112422913565764752),(75035108227997569698,4087422797313479329)],[(2,1),(896418,48831),(4352698742,237106609),(78945142810,4300415953),(383330570961870,20881346767647),(33758901165403293838,1838964525998184289)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked337 : NoPoint 337 := by
  apply packed (width:=48) pack337 [15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack339 : Packet := ⟨97970,5321,[(37,2),(92,5),(221,12),(313,17),(5542,301),(5855,318),(17252,937),(40359,2192),(97970,5321),(3567279,193748)],[(2,1),(902,49),(18191,988),(1607879,87328)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked339 : NoPoint 339 := by
  apply packed (width:=48) pack339 [26,26,26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack340 : Packet := ⟨285769,15498,[(37,2),(129,7),(166,9),(295,16),(461,25),(756,41),(6509,353),(7265,394),(13774,747),(21039,1141),(34813,1888),(125478,6805),(285769,15498),(10413162,564733)],[(2,1),(32,2),(202,11),(682,37),(848,46),(2858,155),(16798,911),(56608,3070),(70382,3817),(237182,12863),(1394032,75602),(4697782,254773)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked340 : NoPoint 340 := by
  apply packed (width:=48) pack340 [21,21,21,21,21,21,21,21,21,21,21,21] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack341 : Packet := ⟨10626551,575460,[(37,2),(240,13),(277,15),(2456,133),(5189,281),(7645,414),(20479,1109),(28124,1523),(76727,4155),(641940,34763),(718667,38918),(4953942,268271),(10626551,575460),(387509778,20984831)],[(2,1),(174978758,9475631)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked341 : NoPoint 341 := by
  apply packed (width:=48) pack341 [7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack342 : Packet := ⟨37,2,[(37,2),(1350,73)],[(2,1),(610,33)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked342 : NoPoint 342 := by
  apply packed (width:=48) pack342 [147,147] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack343 : Packet := ⟨130576328,7050459,[(19,1),(37,2),(426,23),(463,25),(2741,148),(8686,469),(11427,617),(202945,10958),(214372,11575),(846061,45683),(4444677,239990),(5290738,285673),(62642795,3382393),(67933533,3668066),(130576328,7050459),(4768681341,257484590)],[(2,1),(15094,815),(1466323,79174),(2157154781,116475410)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked343 : NoPoint 343 := by
  apply packed (width:=48) pack343 [3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack344 : Packet := ⟨10405,561,[(19,1),(37,2),(167,9),(204,11),(779,42),(983,53),(4711,254),(5694,307),(10405,561),(380274,20503)],[(2,1),(686,37),(2578,139),(172174,9283)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked344 : NoPoint 344 := by
  apply packed (width:=48) pack344 [30,30,30,30] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack346 : Packet := ⟨17299,930,[(19,1),(37,2),(56,3),(93,5),(3404,183),(3497,188),(6901,371),(10398,559),(17299,930),(633162,34039)],[(2,1),(287182,15439)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked346 : NoPoint 346 := by
  apply packed (width:=48) pack346 [61,61] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack347 : Packet := ⟨641602,34443,[(19,1),(37,2),(56,3),(149,8),(652,35),(801,43),(14269,766),(15070,809),(74549,4002),(164168,8813),(238717,12815),(402885,21628),(641602,34443),(23500557,1261576)],[(2,1),(1043,56),(105490,5663),(10668517,572716)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked347 : NoPoint 347 := by
  apply packed (width:=48) pack347 [45,45,45,45] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack350 : Packet := ⟨449,24,[(19,1),(56,3),(131,7),(318,17),(449,24),(16482,881)],[(2,1),(7502,401)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked350 : NoPoint 350 := by
  apply packed (width:=48) pack350 [18,18] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack351 : Packet := ⟨62425,3332,[(19,1),(56,3),(75,4),(281,15),(637,34),(1555,83),(3747,200),(12796,683),(16543,883),(45882,2449),(62425,3332),(2293182,122401)],[(2,1),(1044682,55761)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked351 : NoPoint 351 := by
  apply packed (width:=48) pack351 [26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range336 (k : ℕ) (lo : 336≤k) (hi : k<352) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked336
  · exact fun _ => checked337
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 338) h)
  · exact fun _ => checked339
  · exact fun _ => checked340
  · exact fun _ => checked341
  · exact fun _ => checked342
  · exact fun _ => checked343
  · exact fun _ => checked344
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 345) h)
  · exact fun _ => checked346
  · exact fun _ => checked347
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 348) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 349) h)
  · exact fun _ => checked350
  · exact fun _ => checked351

private def pack352 : Packet := ⟨77617,4137,[(19,1),(75,4),(394,21),(3621,193),(18499,986),(59118,3151),(77617,4137),(2853330,152083)],[(2,1),(130,7),(262,14),(3302,176),(4090,218),(51482,2744),(103358,5509),(1300990,69343)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked352 : NoPoint 352 := by
  apply packed (width:=48) pack352 [53,53,53,53,53,53,53,53] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack353 : Packet := ⟨10157115393,540608704,[(19,1),(75,4),(94,5),(263,14),(357,19),(620,33),(977,52),(1597,85),(2574,137),(4171,222),(10916,581),(15087,803),(56177,2990),(71264,3793),(2621681,139538),(2692945,143331),(10700516,569531),(13393461,712862),(37487438,1995255),(50880899,2708117),(88368337,4703372),(139249236,7411489),(227617573,12114861),(366866809,19526350),(594484382,31641211),(1555835573,82808772),(2150319955,114449983),(8006795438,426158721),(10157115393,540608704),(373662949586,19888072065)],[(2,1),(170520641726,9075897985)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked353 : NoPoint 353 := by
  apply packed (width:=48) pack353 [12,12] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack354 : Packet := ⟨258065,13716,[(19,1),(94,5),(207,11),(508,27),(9351,497),(19210,1021),(47771,2539),(210294,11177),(258065,13716),(9500634,504953)],[(2,1),(470,25),(2126,113),(21242,1129),(96050,5105),(4339334,230633)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked354 : NoPoint 354 := by
  apply packed (width:=48) pack354 [49,48,48,48,48,48] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack355 : Packet := ⟨954809,50676,[(19,1),(113,6),(358,19),(1187,63),(1545,82),(10457,555),(12002,637),(46463,2466),(151391,8035),(803418,42641),(954809,50676),(35176542,1866977)],[(2,1),(73,4),(282,15),(2487,132),(67377,3576),(593562,31503),(2258863,119888),(16080362,853457)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked355 : NoPoint 355 := by
  apply packed (width:=48) pack355 [42,42,42,42,42,42,42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack357 : Packet := ⟨3401,180,[(19,1),(170,9),(359,19),(3042,161),(3401,180),(125478,6641)],[(2,1),(57458,3041)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked357 : NoPoint 357 := by
  apply packed (width:=48) pack357 [72,72] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack358 : Packet := ⟨176579805797,9332532726,[(19,1),(227,12),(246,13),(473,25),(719,38),(2630,139),(3349,177),(5979,316),(27265,1441),(33244,1757),(193485,10226),(420214,22209),(7757337,409988),(15934888,842185),(87431777,4620913),(103366665,5463098),(500898437,26473305),(604265102,31936403),(1105163539,58409708),(3919755719,207165527),(5024919258,265575235),(8944674977,472740762),(13969594235,738315997),(162610211562,8594216729),(176579805797,9332532726),(6519483220254,344565394865)],[(2,1),(5014,265),(6233449462,329448041),(2987887104314,157914740345)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked358 : NoPoint 358 := by
  apply packed (width:=48) pack358 [11,11,11,11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack360 : Packet := ⟨19,1,[(19,1),(702,37)],[(2,1),(322,17)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked360 : NoPoint 360 := by
  apply packed (width:=48) pack360 [79,79] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack362 : Packet := ⟨723,38,[(723,38),(27493,1445)],[(2,1),(12310,647)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked362 : NoPoint 362 := by
  apply packed (width:=48) pack362 [87,87] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack364 : Packet := ⟨4954951,259710,[(229,12),(248,13),(725,38),(2423,127),(3148,165),(27607,1447),(30755,1612),(119872,6283),(270499,14178),(390371,20461),(4954951,259710),(188678509,9889441)],[(2,1),(54,3),(362,19),(782,41),(5094,267),(26882,1409),(33178,1739),(175086,9177),(1140358,59771),(2462098,129049),(16035966,840513),(84624538,4435531)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked364 : NoPoint 364 := by
  apply packed (width:=48) pack364 [40,40,40,40,40,40,40,40,40,40,40,40] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack365 : Packet := ⟨23915529,1251796,[(172,9),(191,10),(363,19),(3458,181),(131767,6897),(1189361,62254),(1321128,69151),(2510489,131405),(23915529,1251796),(911300591,47699653)],[(2,1),(65702,3439),(409074482,21411937)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked365 : NoPoint 365 := by
  apply packed (width:=48) pack365 [17,17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack366 : Packet := ⟨907925,47458,[(134,7),(153,8),(287,15),(440,23),(1167,61),(14444,755),(30055,1571),(44499,2326),(74554,3897),(119053,6223),(907925,47458),(34620203,1809627)],[(2,1),(15553778,813009)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked366 : NoPoint 366 := by
  apply packed (width:=48) pack366 [4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack367 : Packet := ⟨19019995568,992835687,[(115,6),(249,13),(364,19),(1341,70),(1705,89),(3046,159),(7797,407),(10843,566),(137913,7199),(2631190,137347),(31712193,1655363),(34343383,1792710),(100398959,5240783),(134742342,7033493),(235141301,12274276),(840166245,43856321),(1075307546,56130597),(2990781337,156117515),(19019995568,992835687),(725750612921,37883873621)],[(2,1),(2567,134),(119273,6226),(28943090,1510817),(1344792230,70197583),(326330705993,17034324194)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked367 : NoPoint 367 := by
  apply packed (width:=48) pack367 [26,26,26,26,26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range352 (k : ℕ) (lo : 352≤k) (hi : k<368) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked352
  · exact fun _ => checked353
  · exact fun _ => checked354
  · exact fun _ => checked355
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 356) h)
  · exact fun _ => checked357
  · exact fun _ => checked358
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 359) h)
  · exact fun _ => checked360
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 361) h)
  · exact fun _ => checked362
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 363) h)
  · exact fun _ => checked364
  · exact fun _ => checked365
  · exact fun _ => checked366
  · exact fun _ => checked367

private def pack368 : Packet := ⟨1151,60,[(96,5),(211,11),(1151,60),(43949,2291)],[(2,1),(94,5),(2206,115),(19778,1031)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked368 : NoPoint 368 := by
  apply packed (width:=48) pack368 [7,7,7,6] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack370 : Packet := ⟨213859,11118,[(77,4),(327,17),(12503,650),(50339,2617),(213859,11118),(8176981,425101)],[(2,1),(442,23),(88502,4601),(3685942,191623)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked370 : NoPoint 370 := by
  apply packed (width:=48) pack370 [4,4,4,4] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack372 : Packet := ⟨12151,630,[(58,3),(135,7),(1678,87),(3491,181),(12151,630),(465229,24121)],[(2,1),(250,13),(308,16),(7252,376),(8930,463),(210058,10891)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked372 : NoPoint 372 := by
  apply packed (width:=48) pack372 [32,32,32,32,32,32] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack373 : Packet := ⟨52387849,2712540,[(58,3),(309,16),(1603,83),(5118,265),(196087,10153),(593379,30724),(3162982,163773),(16408289,849589),(52387849,2712540),(2007146551,103926109)],[(2,1),(907001722,46962769)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked373 : NoPoint 373 := by
  apply packed (width:=48) pack373 [35,35] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack374 : Packet := ⟨3365,174,[(39,2),(58,3),(1083,56),(1141,59),(3365,174),(129011,6671)],[(2,1),(134,7),(4622,239),(58346,3017)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked374 : NoPoint 374 := by
  apply packed (width:=48) pack374 [14,14,14,14] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack377 : Packet := ⟨233,12,[(39,2),(97,5),(233,12),(8951,461)],[(2,1),(4058,209)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked377 : NoPoint 377 := by
  apply packed (width:=48) pack377 [48,48] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack379 : Packet := ⟨12941197220540690,664744650125541,[(39,2),(292,15),(915,47),(2122,109),(5159,265),(33076,1699),(402071,20653),(435147,22352),(2142659,110061),(2577806,132413),(4720465,242474),(7298271,374887),(26615278,1367135),(113759383,5843427),(2188043555,112392248),(8865933603,455412419),(28785844364,1478629505),(37651777967,1934041924),(66437622331,3412671429),(104089400298,5346713353),(482795223523,24799524841),(586884623821,30146238194),(7525410709375,386554383169),(45739348880071,2349472537208),(99004108469517,5085499457585),(243747565819105,12520471452378),(830246805926832,42646913814719),(6055475207306929,311048868155411),(12941197220540690,664744650125541),(497820969587853149,25571345572925969)],[(2,1),(10610,545),(12889030,662065),(154971203,7960336),(15657583034,804276017),(188258889835,9670209620),(228696744400355,11747362686040),(226055827956498659,11611707920289608)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked379 : NoPoint 379 := by
  apply packed (width:=48) pack379 [8,8,8,8,8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack380 : Packet := ⟨39,2,[(39,2),(1501,77)],[(2,1),(682,35)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked380 : NoPoint 380 := by
  apply packed (width:=48) pack380 [25,25] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack381 : Packet := ⟨1015,52,[(20,1),(39,2),(488,25),(527,27),(1015,52),(39097,2003)],[(2,1),(17782,911)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked381 : NoPoint 381 := by
  apply packed (width:=48) pack381 [17,17] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack382 : Packet := ⟨164998439999,8442054600,[(20,1),(39,2),(215,11),(2619,134),(2834,145),(16789,859),(19623,1004),(36412,1863),(92447,4730),(313753,16053),(406200,20783),(7625353,390147),(8031553,410930),(31720012,1622937),(71471577,3656804),(103191589,5279741),(174663166,8936545),(976507419,49962466),(1151170585,58899011),(14790554439,756750598),(75103942780,3842652001),(89894497219,4599402599),(164998439999,8442054600),(6359835217181,325397477399)],[(2,1),(762,39),(7642,391),(663918,33969),(46970718,2403231),(4080692842,208786409),(40918151562,2093554761),(2894867977202,148114330799)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked382 : NoPoint 382 := by
  apply packed (width:=48) pack382 [24,24,24,24,24,24,24,24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack383 : Packet := ⟨18768,959,[(20,1),(39,2),(137,7),(2642,135),(8063,412),(10705,547),(18768,959),(723889,36989)],[(2,1),(329761,16850)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked383 : NoPoint 383 := by
  apply packed (width:=48) pack383 [11,11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range368 (k : ℕ) (lo : 368≤k) (hi : k<384) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked368
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 369) h)
  · exact fun _ => checked370
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 371) h)
  · exact fun _ => checked372
  · exact fun _ => checked373
  · exact fun _ => checked374
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 375) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 376) h)
  · exact fun _ => checked377
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 378) h)
  · exact fun _ => checked379
  · exact fun _ => checked380
  · exact fun _ => checked381
  · exact fun _ => checked382
  · exact fun _ => checked383

#print axioms range320
#print axioms range336
#print axioms range352
#print axioms range368
end OrdowskiExternalHigh.OrdowskiHighOrbit
