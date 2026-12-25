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

private def pack643 : Packet := ⟨1988960193026,78436933185,[(51,2),(76,3),(279,11),(355,14),(5959,235),(48027,1894),(102013,4023),(150040,5917),(252053,9940),(1410305,55617),(35509678,1400365),(178958695,7057442),(214468373,8457807),(393427068,15515249),(1001322509,39488305),(8404007140,331421689),(135465436749,5342235329),(143869443889,5673657018),(567073768416,22363206383),(710943212305,28036863401),(1988960193026,78436933185),(100158952863605,3949883522651)],[(2,1),(1927,76),(1962438,77391),(323818017,12770136),(329758923478,13004422481),(46457027651903,1832086326656)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked643 : NoPoint 643 := by
  apply packed (width:=48) pack643 [2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack652 : Packet := ⟨8212499464321351,321626301297510,[(26,1),(51,2),(332,13),(383,15),(1481,58),(1864,73),(7073,277),(16010,627),(87123,3412),(103133,4039),(1737251,68036),(8789388,344219),(10526639,412255),(19316027,756474),(29842666,1168729),(49158693,1925203),(128160052,5019135),(1587079317,62154823),(3302318686,129328781),(4889398003,191483604),(8191716689,320812385),(13081114692,512295989),(21272831381,833108374),(119445271597,4677837859),(1932397176933,75678514118),(2051842448530,80356351977),(12191609419583,477460274003),(26435061287696,1035276899983),(91496793282671,3583290973952),(117931854570367,4618567873935),(445292356993772,17438994595757),(563224211564139,22057562469692),(3824637626378606,149784369413909),(4387861837942745,171841931883601),(8212499464321351,321626301297510),(415012835054010295,16253156996759101)],[(2,1),(1302,51),(144090,5643),(15944658,624441),(1508077958,59060891),(1764398062,69099161),(166880332362,6535538211),(18466582036770,723207167793),(2043468198403518,80028391030881),(193275349517333818,7569246861726331)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked652 : NoPoint 652 := by
  apply packed (width:=48) pack652 [7,7,7,7,7,7,7,7,7,7] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range640 (k : ℕ) (lo : 640≤k) (hi : k<656) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 640) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 641) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 642) h)
  · exact fun _ => checked643
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 644) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 645) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 646) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 647) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 648) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 649) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 650) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 651) h)
  · exact fun _ => checked652
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 653) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 654) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 655) h)

private def pack661 : Packet := ⟨16421658242965910275055840472270471049,638728478116949861246791167518480580,[(26,1),(77,3),(180,7),(797,31),(3368,131),(54685,2127),(58053,2258),(577162,22449),(1212377,47156),(1789539,69605),(22686845,882416),(115223764,4481685),(137910609,5364101),(253134373,9845786),(391044982,15209887),(1035224337,40265560),(1426269319,55475447),(5314032294,206691901),(6740301613,262167348),(12054333907,468859249),(42903303334,1668745095),(54957637241,2137604344),(152818577816,5943953783),(207776215057,8081558127),(360594792873,14025511910),(568371007930,22107070037),(3202449832523,124560862095),(38997768998206,1516837415177),(42200218830729,1641398277272),(123398206659664,4799633969721),(1152784078767705,44838104004761),(1276182285427369,49637737974482),(21571700645605609,839041911596473),(87562984867849805,3405805384360374),(371823640117004829,14462263449037969),(831210265101859463,32330332282436312),(2034244170320723755,79122928013910593),(2865454435422583218,111453260296346905),(145306965941449884655,5651785942831255843),(148172420376872467873,5763239203127602748),(441651806695194820401,17178264349086461339),(1031476033767262108675,40119767901300525426),(4567555941764243255101,177657335954288563043),(19301699800824235129079,750749111718454777598),(313394752754952005320365,12189643123449565004611),(332696452555776240449444,12940392235168019782209),(3307662825756938169365361,128653173239961743044492),(6948022104069652579180166,270246738715091505871193),(10255684929826590748545527,398899911955053248915685),(130016241261988741561726490,5057045682175730492859413),(660336891239770298557177977,25684128322833705713212750),(790353132501759040118904467,30741174005009436206072163),(1450690023741529338676082444,56425302327843141919284913),(2241043156243288378794986911,87166476332852578125357076),(5932776336228106096266056266,230758254993548298169999065),(8173819492471394475061043177,317924731326400876295356141),(30454234813642289521449185797,1184532448972750927056067488),(38628054306113683996510228974,1502457180299151803351423629),(69082289119755973517959414771,2686989629271902730407491117),(245874921665381604550388473287,9563426068114859994573896980),(314957210785137578068347888058,12250415697386762724981388097),(875789343235656760687084249403,34064257462888385444536673174),(1190746554020794338755432137461,46314673160275148169518061271),(2066535897256451099442516386864,80378930623163533614054734445),(3257282451277245438197948524325,126693603783438681783572795716),(18352948153642678290432259008489,713846949540356942531918713025),(223492660294989384923385056626193,8692856998267721992166597352016),(241845608448632063213817315634682,9406703947808078934698516065041),(707183877192253511351019687895557,27506264893883879861563629482098),(6606500503178913665372994506694695,256963087992762997688771181403923),(7313684380371167176724014194590252,284469352886646877550334810886021),(123625450589117588492957221620138727,4808472734179113038494128155580259),(501815486736841521148552900675145160,19518360289603099031526847433207057),(2130887397536483673087168824320719367,82881913892591509164601517888408487),(4763590281809808867322890549316583894,185282188074786117360729883210024031),(11658067961156101407732949922953887155,453446290042163743886061284308456549),(16421658242965910275055840472270471049,638728478116949861246791167518480580),(832740980109451615160524973536477439605,32389870195889656806225619660232485549)],[(2,1),(209550222,8150559),(3169355604153058,123273645797569),(1702085662380529672505378,66203459399277008466241),(25743302399432825927515240306542,1001298414570122691543600977631),(389356207549372037734017280785174721282,15144201286732010552562258137233509889)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked661 : NoPoint 661 := by
  apply packed (width:=48) pack661 [2,2,2,2,2,2] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack670 : Packet := ⟨5791211,223734,[(26,1),(207,8),(233,9),(440,17),(673,26),(3805,147),(38723,1496),(197420,7627),(236143,9123),(433563,16750),(669706,25873),(5121505,197861),(5791211,223734),(294682055,11384561)],[(2,1),(802,31),(5358,207),(359922,13905),(2403958,92873),(138319358,5343743)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked670 : NoPoint 670 := by
  apply packed (width:=48) pack670 [3,3,3,3,3,3] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range656 (k : ℕ) (lo : 656≤k) (hi : k<672) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 656) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 657) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 658) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 659) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 660) h)
  · exact fun _ => checked661
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 662) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 663) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 664) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 665) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 666) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 667) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 668) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 669) h)
  · exact fun _ => checked670
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 671) h)

private def pack679 : Packet := ⟨17792625320,682818291,[(443,17),(912,35),(1355,52),(7687,295),(62851,2412),(70538,2707),(133389,5119),(3405263,130682),(3538652,135801),(6943915,266483),(59089972,2267665),(302393775,11604808),(361483747,13872473),(1025361269,39349754),(17792625320,682818291),(926241877909,35545900886)],[(2,1),(390,15),(677,26),(10866,417),(352690,13535),(611781,23478),(9815622,376689),(17026315,653410),(552641493,21208434),(8866767674,340275313),(15380419035,590246310),(428048368949,16426988738)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked679 : NoPoint 679 := by
  apply packed (width:=48) pack679 [5,5,5,5,5,5,5,5,5,5,5,5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range672 (k : ℕ) (lo : 672≤k) (hi : k<688) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 672) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 673) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 674) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 675) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 676) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 677) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 678) h)
  · exact fun _ => checked679
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 680) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 681) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 682) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 683) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 684) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 685) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 686) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 687) h)

private def pack697 : Packet := ⟨34849,1320,[(53,2),(132,5),(6917,262),(13966,529),(34849,1320),(1826114,69169)],[(2,1),(818,31),(14758,559),(850342,32209)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked697 : NoPoint 697 := by
  apply packed (width:=48) pack697 [9,9,9,9] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range688 (k : ℕ) (lo : 688≤k) (hi : k<704) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 688) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 689) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 690) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 691) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 692) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 693) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 694) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 695) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 696) h)
  · exact fun _ => checked697
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 698) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 699) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 700) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 701) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 702) h)
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 703) h)

#print axioms range640
#print axioms range656
#print axioms range672
#print axioms range688
end OrdowskiExternalHigh.OrdowskiHighOrbit
