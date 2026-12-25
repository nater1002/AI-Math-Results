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

private def pack257 : Packet := ⟨513,32,[(513,32),(16432,1025)],[(2,1),(7198,449)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked257 : NoPoint 257 := by
  apply packed (width:=48) pack257 [128,128] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack258 : Packet := ⟨257,16,[(257,16),(8240,513)],[(2,1),(3614,225)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked258 : NoPoint 258 := by
  apply packed (width:=48) pack258 [132,132] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack259 : Packet := ⟨847225,52644,[(161,10),(177,11),(515,32),(1722,107),(7403,460),(23931,1487),(55265,3434),(79196,4921),(847225,52644),(27190396,1689529)],[(2,1),(257,16),(1223,76),(3106,193),(34778,2161),(88321,5488),(419911,26092),(11940346,741937)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked259 : NoPoint 259 := by
  apply packed (width:=48) pack259 [56,56,56,56,56,56,56,56] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack260 : Packet := ⟨129,8,[(129,8),(4144,257)],[(2,1),(28,2),(128,8),(548,34),(1822,113)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked260 : NoPoint 260 := by
  apply packed (width:=48) pack260 [143,143,143,143,143] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack261 : Packet := ⟨192119201,11891880,[(97,6),(210,13),(727,45),(5299,328),(6026,373),(23377,1447),(29403,1820),(82183,5087),(111586,6907),(416941,25808),(528527,32715),(4116630,254813),(12878417,797154),(29873464,1849121),(192119201,11891880),(6177687896,382389281)],[(2,1),(2719542278,168335441)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked261 : NoPoint 261 := by
  apply packed (width:=48) pack261 [39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack262 : Packet := ⟨104980517,6485718,[(81,5),(178,11),(259,16),(696,43),(955,59),(10246,633),(164891,10187),(1659156,102503),(1824047,112690),(5307250,327883),(7131297,440573),(19569844,1209029),(104980517,6485718),(3378946388,208752005)],[(2,1),(1570,97),(8625562,532889),(1489297082,92009081)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked262 : NoPoint 262 := by
  apply packed (width:=48) pack262 [40,40,40,40] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack263 : Packet := ⟨139128,8579,[(65,4),(81,5),(146,9),(227,14),(373,23),(5822,359),(6195,382),(12017,741),(18212,1123),(30229,1864),(139128,8579),(4482325,276392)],[(2,1),(1054,65),(17093,1054),(1978021,121970)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked263 : NoPoint 263 := by
  apply packed (width:=48) pack263 [61,61,61,61] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack264 : Packet := ⟨65,4,[(65,4),(2096,129)],[(2,1),(46,3),(178,11),(926,57)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked264 : NoPoint 264 := by
  apply packed (width:=48) pack264 [156,156,156,156] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack265 : Packet := ⟨73738369,4529712,[(49,3),(65,4),(114,7),(293,18),(700,43),(993,61),(1693,104),(6072,373),(195997,12040),(594063,36493),(790060,48533),(1384123,85026),(3558306,218585),(8500735,522196),(12059041,740781),(20559776,1262977),(73738369,4529712),(2380187584,146213761)],[(2,1),(1058,65),(8058,495),(1194198,73359),(9094798,558689),(1052896942,64678945)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked265 : NoPoint 265 := by
  apply packed (width:=48) pack265 [39,39,39,39,39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack266 : Packet := ⟨685,42,[(49,3),(212,13),(685,42),(22132,1357)],[(2,1),(9802,601)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked266 : NoPoint 266 := by
  apply packed (width:=48) pack266 [101,101] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack267 : Packet := ⟨2402,147,[(33,2),(49,3),(768,47),(817,50),(2402,147),(77681,4754)],[(2,1),(34445,2108)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked267 : NoPoint 267 := by
  apply packed (width:=48) pack267 [86,86] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack268 : Packet := ⟨4771081927,291440214,[(33,2),(49,3),(131,8),(442,27),(1457,89),(1899,116),(7154,437),(9053,553),(97684,5967),(790525,48289),(8002934,488857),(8793459,537146),(34383311,2100295),(43176770,2637441),(163913621,10012618),(534917633,32675295),(1233748887,75363208),(1768666520,108038503),(4771081927,291440214),(154443288184,9434125351)],[(2,1),(802,49),(8038,491),(701894,42875),(897262,54809),(78350606,4786025),(785184794,47962795),(68563813498,4188201499)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked268 : NoPoint 268 := by
  apply packed (width:=48) pack268 [32,32,32,32,32,32,32,32] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack269 : Packet := ⟨13449,820,[(33,2),(82,5),(2657,162),(5396,329),(13449,820),(435764,26569)],[(2,1),(193682,11809)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked269 : NoPoint 269 := by
  apply packed (width:=48) pack269 [72,72] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack270 : Packet := ⟨5291,322,[(33,2),(115,7),(723,44),(2284,139),(5291,322),(171596,10443)],[(2,1),(542,33),(1298,79),(76358,4647)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked270 : NoPoint 270 := by
  apply packed (width:=48) pack270 [79,79,79,79] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack271 : Packet := ⟨115974983600,7044978537,[(33,2),(214,13),(2173,132),(2387,145),(11721,712),(14108,857),(25829,1569),(65766,3995),(91595,5564),(248956,15123),(340551,20687),(5357221,325428),(5697772,346115),(16752765,1017658),(22450537,1363773),(61653839,3745204),(84104376,5108977),(145758215,8854181),(667137236,40525701),(812895451,49379882),(8796091746,534324521),(53589445927,3255327008),(115974983600,7044978537),(3764788921127,228694640192)],[(2,1),(563678,34241),(27467207,1668514),(1677239216327,101885026526)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked271 : NoPoint 271 := by
  apply packed (width:=48) pack271 [28,28,28,28] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range256 (k : ℕ) (lo : 256≤k) (hi : k<272) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 256) h)
  · exact fun _ => checked257
  · exact fun _ => checked258
  · exact fun _ => checked259
  · exact fun _ => checked260
  · exact fun _ => checked261
  · exact fun _ => checked262
  · exact fun _ => checked263
  · exact fun _ => checked264
  · exact fun _ => checked265
  · exact fun _ => checked266
  · exact fun _ => checked267
  · exact fun _ => checked268
  · exact fun _ => checked269
  · exact fun _ => checked270
  · exact fun _ => checked271

private def pack272 : Packet := ⟨33,2,[(33,2),(1072,65)],[(2,1),(478,29)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked272 : NoPoint 272 := by
  apply packed (width:=48) pack272 [174,174] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack273 : Packet := ⟨727,44,[(17,1),(33,2),(347,21),(380,23),(727,44),(23644,1431)],[(2,1),(10558,639)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked273 : NoPoint 273 := by
  apply packed (width:=48) pack273 [96,96] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack274 : Packet := ⟨3959299,239190,[(17,1),(33,2),(149,9),(629,38),(778,47),(1407,85),(45802,2767),(47209,2852),(93011,5619),(419253,25328),(1770023,106931),(2189276,132259),(3959299,239190),(128886844,7786339)],[(2,1),(546,33),(978726,59127),(57619462,3480919)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked274 : NoPoint 274 := by
  apply packed (width:=48) pack274 [44,44,44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack275 : Packet := ⟨199,12,[(17,1),(33,2),(83,5),(116,7),(199,12),(6484,391)],[(2,1),(2902,175)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked275 : NoPoint 275 := by
  apply packed (width:=48) pack275 [117,117] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack276 : Packet := ⟨7775,468,[(17,1),(33,2),(50,3),(83,5),(216,13),(515,31),(1246,75),(1761,106),(3007,181),(4768,287),(7775,468),(253568,15263)],[(2,1),(182,11),(232,14),(4552,274),(5798,349),(113618,6839)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked276 : NoPoint 276 := by
  apply packed (width:=48) pack276 [72,72,72,72,72,72] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack277 : Packet := ⟨159150073798980475849,9562401173878027020,[(17,1),(33,2),(50,3),(233,14),(2380,143),(2613,157),(20671,1242),(43955,2641),(108581,6524),(369698,22213),(1217675,73163),(2805048,168539),(6827771,410241),(50599445,3040226),(57427216,3450467),(624871605,37544896),(2556913636,153630051),(3181785241,191174947),(5738698877,344804998),(8920484118,535979945),(291194190653,17496163238),(300114674771,18032143183),(591308865424,35528306421),(891423540195,53560449604),(4157003026204,249770104837),(42461453802235,2551261497974),(46618456828439,2801031602811),(368790651601308,22158482717651),(784199760031055,47117997038113),(1937190171663418,116394476793877),(6595770275021309,396301427419744),(21724500996727345,1305298759053109),(50044772268475999,3006898945525962),(121814045533679343,7319096650105033),(902743091004231400,54240575496261193),(1024557136537910743,61559672146366226),(11148314456383338830,669837296959923453),(45617814962071266063,2740908859986060038),(56766129418454604893,3410746156945983491),(102383944380525870956,6151655016932043529),(159150073798980475849,9562401173878027020),(5195186305947901098124,312148492581028908169)],[(2,1),(13298,799),(674770,40543),(962607130,57837457),(22567862211410,1355971423393),(32194651615075490,1934389140060607),(1633627364206307458,98155155396891391),(2330484977566252532842,140025271451224421809)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked277 : NoPoint 277 := by
  apply packed (width:=48) pack277 [15,15,15,15,15,15,15,15] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack278 : Packet := ⟨2501,150,[(17,1),(50,3),(817,49),(1684,101),(2501,150),(81716,4901)],[(2,1),(36698,2201)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked278 : NoPoint 278 := by
  apply packed (width:=48) pack278 [82,82] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack279 : Packet := ⟨1520,91,[(17,1),(50,3),(117,7),(167,10),(451,27),(1069,64),(1520,91),(49709,2976)],[(2,1),(29,2),(250,15),(835,50),(6698,401),(22349,1338)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked279 : NoPoint 279 := by
  apply packed (width:=48) pack279 [87,87,87,87,87,87] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack280 : Packet := ⟨251,15,[(17,1),(50,3),(67,4),(184,11),(251,15),(8216,491)],[(2,1),(82,5),(418,25),(3698,221)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked280 : NoPoint 280 := by
  apply packed (width:=48) pack280 [112,112,112,112] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack281 : Packet := ⟨2262200630049,134951575480,[(17,1),(67,4),(285,17),(352,21),(637,38),(4174,249),(25681,1532),(29855,1781),(55536,3313),(251999,15033),(811533,48412),(1063532,63445),(34844557,2078652),(35908089,2142097),(142568824,8504943),(606183385,36161869),(748752209,44666812),(1354935594,80828681),(8878365773,529638898),(54625130232,3258662069),(63503496005,3788300967),(118128626237,7046963036),(536018000953,31976153111),(1726182629096,102975422369),(2262200630049,134951575480),(74116602790664,4421425837729)],[(2,1),(33396991449782,1992297479089)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked281 : NoPoint 281 := by
  apply packed (width:=48) pack281 [24,24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack282 : Packet := ⟨2351,140,[(17,1),(67,4),(84,5),(403,24),(487,29),(1864,111),(2351,140),(77096,4591)],[(2,1),(34778,2071)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked282 : NoPoint 282 := by
  apply packed (width:=48) pack282 [83,83] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack283 : Packet := ⟨138274082,8219541,[(17,1),(84,5),(101,6),(185,11),(286,17),(1043,62),(10716,637),(11759,699),(187101,11122),(198860,11821),(2175701,129332),(6725963,399817),(8901664,529149),(15627627,928966),(24529291,1458115),(113744791,6761426),(138274082,8219541),(4538515415,269786738)],[(2,1),(1413,84),(71597,4256),(269414,16015),(13650786,811455),(2049581939,121835000)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked283 : NoPoint 283 := by
  apply packed (width:=48) pack283 [36,36,36,36,36,36] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack284 : Packet := ⟨24220799,1437240,[(17,1),(101,6),(118,7),(455,27),(1028,61),(1483,88),(6960,413),(57163,3392),(235612,13981),(292775,17373),(821162,48727),(2756261,163554),(3577423,212281),(20643376,1224959),(24220799,1437240),(795708944,47216639)],[(2,1),(286,17),(1702,101),(51686,3067),(65606,3893),(1992262,118219),(11846206,702943),(359734562,21346319)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked284 : NoPoint 284 := by
  apply packed (width:=48) pack284 [40,40,40,40,40,40,40,40] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack285 : Packet := ⟨2431,144,[(17,1),(135,8),(287,17),(2144,127),(2431,144),(79936,4735)],[(2,1),(36178,2143)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked285 : NoPoint 285 := by
  apply packed (width:=48) pack285 [82,82] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack286 : Packet := ⟨561835,33222,[(17,1),(186,11),(575,34),(1911,113),(4397,260),(15102,893),(49703,2939),(512132,30283),(561835,33222),(18490852,1093387)],[(2,1),(2858,169),(27718,1639),(8377822,495391)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked286 : NoPoint 286 := by
  apply packed (width:=48) pack286 [50,50,50,50] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack287 : Packet := ⟨288,17,[(17,1),(271,16),(288,17),(9487,560)],[(2,1),(4303,254)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked287 : NoPoint 287 := by
  apply packed (width:=48) pack287 [110,110] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range272 (k : ℕ) (lo : 272≤k) (hi : k<288) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked272
  · exact fun _ => checked273
  · exact fun _ => checked274
  · exact fun _ => checked275
  · exact fun _ => checked276
  · exact fun _ => checked277
  · exact fun _ => checked278
  · exact fun _ => checked279
  · exact fun _ => checked280
  · exact fun _ => checked281
  · exact fun _ => checked282
  · exact fun _ => checked283
  · exact fun _ => checked284
  · exact fun _ => checked285
  · exact fun _ => checked286
  · exact fun _ => checked287

private def pack288 : Packet := ⟨17,1,[(17,1),(560,33)],[(2,1),(254,15)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked288 : NoPoint 288 := by
  apply packed (width:=48) pack288 [198,198] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack290 : Packet := ⟨579,34,[(579,34),(19703,1157)],[(2,1),(118,7),(698,41),(8702,511)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked290 : NoPoint 290 := by
  apply packed (width:=48) pack290 [99,99,99,99] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack291 : Packet := ⟨290,17,[(290,17),(9877,579)],[(2,1),(4367,256)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked291 : NoPoint 291 := by
  apply packed (width:=48) pack291 [105,105] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack292 : Packet := ⟨2281249,133500,[(188,11),(393,23),(581,34),(2136,125),(17669,1034),(55143,3227),(72812,4261),(200767,11749),(2281249,133500),(77763233,4550749)],[(2,1),(290,17),(2922,171),(112422,6579),(1131790,66233),(34419502,2014249)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked292 : NoPoint 292 := by
  apply packed (width:=48) pack292 [44,44,44,44,44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack293 : Packet := ⟨12320649,719780,[(137,8),(154,9),(291,17),(2482,145),(84679,4947),(679914,39721),(764593,44668),(1444507,84389),(12320649,719780),(420346573,24556909)],[(2,1),(42194,2465),(186254242,10881089)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked293 : NoPoint 293 := by
  apply packed (width:=48) pack293 [19,19,19] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack294 : Packet := ⟨4801,280,[(103,6),(120,7),(583,34),(703,41),(4801,280),(163937,9561)],[(2,1),(394,23),(1766,103),(72718,4241)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked294 : NoPoint 294 := by
  apply packed (width:=48) pack294 [34,34,34,34] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack295 : Packet := ⟨2024999,117900,[(86,5),(103,6),(292,17),(979,57),(2250,131),(14479,843),(31208,1817),(108103,6294),(247414,14405),(355517,20699),(2024999,117900),(69205483,4029299)],[(2,1),(1477,86),(199477,11614),(30730502,1789199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked295 : NoPoint 295 := by
  apply packed (width:=48) pack295 [44,44,44,44] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack296 : Packet := ⟨3699,215,[(69,4),(86,5),(671,39),(757,44),(3699,215),(126523,7354)],[(2,1),(56242,3269)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked296 : NoPoint 296 := by
  apply packed (width:=48) pack296 [75,75] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack297 : Packet := ⟨48599,2820,[(69,4),(224,13),(293,17),(517,30),(1327,77),(1844,107),(3171,184),(11357,659),(48599,2820),(1663723,96539)],[(2,1),(740342,42959)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked297 : NoPoint 297 := by
  apply packed (width:=48) pack297 [58,58] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack298 : Packet := ⟨335473872499,19433479650,[(52,3),(69,4),(328,19),(1709,99),(2037,118),(3746,217),(20767,1203),(86814,5029),(107581,6232),(409557,23725),(14032519,812882),(42507114,2462371),(56539633,3275253),(268665646,15563383),(1399867863,81092168),(1668533509,96655551),(3068401372,177747719),(17010540369,985394146),(71110562848,4119324303),(88121103217,5104718449),(335473872499,19433479650),(11494232768183,665843026549)],[(2,1),(26222,1519),(690766,40015),(71391266,4135585),(1880659522,108943681),(5120229190702,296606913199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked298 : NoPoint 298 := by
  apply packed (width:=48) pack298 [25,25,25,25,25,25] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack299 : Packet := ⟨415,24,[(52,3),(121,7),(415,24),(14231,823)],[(2,1),(67,4),(899,52),(6346,367)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked299 : NoPoint 299 := by
  apply packed (width:=48) pack299 [46,46,46,46] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack300 : Packet := ⟨1351,78,[(52,3),(433,25),(1351,78),(46367,2677)],[(2,1),(398,23),(502,29),(20698,1195)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked300 : NoPoint 300 := by
  apply packed (width:=48) pack300 [42,42,42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack301 : Packet := ⟨5883392537695,339113108232,[(35,2),(52,3),(347,20),(1093,63),(1440,83),(3973,229),(9386,541),(13359,770),(22745,1311),(195319,11258),(2171254,125149),(4537827,261556),(20322562,1171373),(45182951,2604302),(517335023,29818695),(4183863135,241153862),(4701198158,270972557),(8885061293,512126419),(22471320744,1295225395),(53827702781,3102577209),(76299023525,4397802604),(282724773356,16295985021),(1772647663661,102173712730),(2055372437017,118469697751),(5883392537695,339113108232),(202090718718647,11648315377639)],[(2,1),(2238,129),(517722,29841),(7295038,420479),(119764118,6903089),(1687553922,97268991),(390380178918,22501139439),(90306260502442,5205166321231)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked301 : NoPoint 301 := by
  apply packed (width:=48) pack301 [23,23,23,23,23,23,23,23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack302 : Packet := ⟨4276623,246092,[(35,2),(52,3),(87,5),(139,8),(643,37),(1425,82),(2068,119),(34513,1986),(36581,2105),(107675,6196),(467281,26889),(574956,33085),(1042237,59974),(1617193,93059),(4276623,246092),(147022375,8460187)],[(2,1),(65766538,3784439)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked302 : NoPoint 302 := by
  apply packed (width:=48) pack302 [42,42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack303 : Packet := ⟨2524,145,[(35,2),(87,5),(470,27),(1027,59),(2524,145),(86843,4989)],[(2,1),(103,6),(3638,209),(38887,2234)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked303 : NoPoint 303 := by
  apply packed (width:=48) pack303 [78,78,78,78] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range288 (k : ℕ) (lo : 288≤k) (hi : k<304) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked288
  · exact fun h => False.elim ((by decide +kernel : ¬0<OrdowskiHigh.height 289) h)
  · exact fun _ => checked290
  · exact fun _ => checked291
  · exact fun _ => checked292
  · exact fun _ => checked293
  · exact fun _ => checked294
  · exact fun _ => checked295
  · exact fun _ => checked296
  · exact fun _ => checked297
  · exact fun _ => checked298
  · exact fun _ => checked299
  · exact fun _ => checked300
  · exact fun _ => checked301
  · exact fun _ => checked302
  · exact fun _ => checked303

private def pack304 : Packet := ⟨57799,3315,[(35,2),(122,7),(279,16),(401,23),(680,39),(1081,62),(1761,101),(2842,163),(7445,427),(25177,1444),(57799,3315),(1990343,114154)],[(2,1),(226,13),(610,35),(14210,815),(38306,2197),(892162,51169)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked304 : NoPoint 304 := by
  apply packed (width:=48) pack304 [57,57,57,57,57,57] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack305 : Packet := ⟨489,28,[(35,2),(227,13),(489,28),(16853,965)],[(2,1),(7562,433)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked305 : NoPoint 305 := by
  apply packed (width:=48) pack305 [45,45] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack306 : Packet := ⟨35,2,[(35,2),(1207,69)],[(2,1),(542,31)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked306 : NoPoint 306 := by
  apply packed (width:=48) pack306 [82,82] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack307 : Packet := ⟨88529282,5052633,[(18,1),(35,2),(403,23),(2050,117),(2453,140),(9409,537),(162406,9269),(496627,28344),(659033,37613),(3791792,216409),(42368745,2418112),(46160537,2634521),(88529282,5052633),(3056156125,174424043)],[(2,1),(15962,911),(840257,47956),(1374099767,78424016)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked307 : NoPoint 307 := by
  apply packed (width:=48) pack307 [35,35,35,35] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack308 : Packet := ⟨351,20,[(18,1),(35,2),(158,9),(193,11),(351,20),(12127,691)],[(2,1),(68,4),(86,5),(614,35),(772,44),(5458,311)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked308 : NoPoint 308 := by
  apply packed (width:=48) pack308 [22,22,22,22,22,22] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack309 : Packet := ⟨64202725495,3652365444,[(18,1),(35,2),(88,5),(123,7),(334,19),(1459,83),(1793,102),(3252,185),(5045,287),(43612,2481),(266717,15173),(310329,17654),(3370007,191713),(3680336,209367),(25452023,1447915),(207296520,11792687),(232748543,13240602),(440045063,25033289),(672793606,38273891),(3131219487,178128853),(6935232580,394531597),(10066452067,572660450),(27068136714,1539852497),(37134588781,2112512947),(64202725495,3652365444),(2220027255611,126292938043)],[(2,1),(826,47),(11852084342,674241521),(1000175471206,56897994607)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked309 : NoPoint 309 := by
  apply packed (width:=48) pack309 [26,26,26,26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack310 : Packet := ⟨848719,48204,[(18,1),(35,2),(53,3),(88,5),(493,28),(1567,89),(2060,117),(5687,323),(7747,440),(28928,1643),(152387,8655),(181315,10298),(333702,18953),(515017,29251),(848719,48204),(29371463,1668187)],[(2,1),(122,7),(3222,183),(40302,2289),(1058962,60145),(13245802,752311)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked310 : NoPoint 310 := by
  apply packed (width:=48) pack310 [47,47,47,47,47,47] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack311 : Packet := ⟨16883880,957397,[(18,1),(35,2),(53,3),(141,8),(194,11),(1305,74),(4109,233),(71158,4035),(217583,12338),(1376656,78063),(1594239,90401),(4565134,258865),(6159373,349266),(10724507,608131),(16883880,957397),(584776427,33159629)],[(2,1),(263982707,14969086)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked311 : NoPoint 311 := by
  apply packed (width:=48) pack311 [39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack312 : Packet := ⟨53,3,[(18,1),(35,2),(53,3),(1837,104)],[(2,1),(50,3),(158,9),(830,47)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked312 : NoPoint 312 := by
  apply packed (width:=48) pack312 [143,143,143,143] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack313 : Packet := ⟨32188120829134849,1819380158564160,[(18,1),(53,3),(230,13),(2583,146),(2813,159),(5396,305),(19001,1074),(43398,2453),(105797,5980),(360789,20393),(466586,26373),(827375,46766),(9567711,540799),(39098219,2209962),(87764149,4960723),(126862368,7170685),(4401084661,248764013),(4527947029,255934698),(13456978719,760633409),(58355861905,3298468334),(655371459674,37043785083),(713727321579,40342253417),(1369098781253,77386038500),(4821023665338,272500368917),(11011146111929,622386776334),(26843315889196,1517273921585),(91541093779517,5174208541089),(118384409668713,6691482462674),(209925503448230,11865691003763),(2427564947599243,137214083504067),(9920185293845202,560722025020031),(22267935535289647,1258658133544129),(32188120829134849,1819380158564160),(1116664043725874513,63117583524725569)],[(2,1),(553382,31279),(8986675871002,507956952751),(505089747972312382,28549360512006529)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked313 : NoPoint 313 := by
  apply packed (width:=48) pack313 [8,8,8,8] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack314 : Packet := ⟨392499,22150,[(18,1),(53,3),(71,4),(124,7),(319,18),(443,25),(15381,868),(15824,893),(47029,2654),(62853,3547),(109882,6201),(282617,15949),(392499,22150),(13627583,769049)],[(2,1),(1258,71),(48358,2729),(6170102,348199)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked314 : NoPoint 314 := by
  apply packed (width:=48) pack314 [23,23,23,23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack315 : Packet := ⟨71,4,[(18,1),(53,3),(71,4),(2467,139)],[(2,1),(1118,63)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked315 : NoPoint 315 := by
  apply packed (width:=48) pack315 [60,60] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack316 : Packet := ⟨12799,720,[(18,1),(71,4),(160,9),(1351,76),(2862,161),(9937,559),(12799,720),(445103,25039)],[(2,1),(1262,71),(1582,89),(201922,11359)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked316 : NoPoint 316 := by
  apply packed (width:=48) pack316 [66,66,66,66] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack317 : Packet := ⟨248678907849,13967198980,[(18,1),(89,5),(730,41),(819,46),(2368,133),(5555,312),(7923,445),(68939,3872),(283679,15933),(352618,19805),(12272691,689303),(12625309,709108),(62773927,3525735),(514816725,28914988),(577590652,32440723),(1669998029,93796434),(3917586710,220033591),(5587584739,313830025),(48618264622,2730673791),(200060643227,11236525189),(248678907849,13967198980),(8655143510093,486121290509)],[(2,1),(3930244260962,220744509889)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked317 : NoPoint 317 := by
  apply packed (width:=48) pack317 [25,25] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack318 : Packet := ⟨107,6,[(18,1),(89,5),(107,6),(3727,209)],[(2,1),(1694,95)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked318 : NoPoint 318 := by
  apply packed (width:=48) pack318 [124,124] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


private def pack319 : Packet := ⟨12901780,722361,[(18,1),(125,7),(643,36),(768,43),(3715,208),(11913,667),(15628,875),(58797,3292),(250816,14043),(309613,17335),(1798881,100718),(11102899,621643),(12901780,722361),(449763419,25181917)],[(2,1),(31,2),(321,18),(607,34),(2554,143),(24594,1377),(82623,4626),(795617,44546),(3346946,187393),(6325482,354159),(60911138,3410369),(204629599,11457058)]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked319 : NoPoint 319 := by
  apply packed (width:=48) pack319 [39,39,39,39,39,39,39,39,39,39,39,39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · intro i
    fin_cases i <;> as_aux_lemma => decide +kernel
  · intro i
    fin_cases i <;> intro j <;> fin_cases j <;> as_aux_lemma => decide +kernel


theorem range304 (k : ℕ) (lo : 304≤k) (hi : k<320) : 0<OrdowskiHigh.height k → NoPoint k := by
  interval_cases k
  · exact fun _ => checked304
  · exact fun _ => checked305
  · exact fun _ => checked306
  · exact fun _ => checked307
  · exact fun _ => checked308
  · exact fun _ => checked309
  · exact fun _ => checked310
  · exact fun _ => checked311
  · exact fun _ => checked312
  · exact fun _ => checked313
  · exact fun _ => checked314
  · exact fun _ => checked315
  · exact fun _ => checked316
  · exact fun _ => checked317
  · exact fun _ => checked318
  · exact fun _ => checked319

#print axioms range256
#print axioms range272
#print axioms range288
#print axioms range304
end OrdowskiExternalHigh.OrdowskiHighOrbit
