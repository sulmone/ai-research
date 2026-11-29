import Bounds
open Ledger Bounds
namespace Contact17Limits
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (⟨391078739055243/200000000000000, 244424211909527/125000000000000, true⟩ : I)
def radical0 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical0
def radical1 : I := (⟨1398353923467236888061310101689/1000000000000000000000000000000, 55934156938689489824983161381/40000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck c radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical2 : I := (⟨307604791271752639789699835319/1000000000000000000000000000000, 61520958254352109301787352909/200000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((c * c) - (((pt (8)) * radical1) / (pt (3)))) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def b : I := ((c - radical2) / (pt (2)))
def j : I := (c - b)
def size : I := ((((pt (9)) * b) * j) * j)
def span : I := (⟨5, 146/25, true⟩ : I)
def zz : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / span)))
def deriv : I := ((((((((((pt (4)) * ((pt (66)) / (pt (25)))) * size) * size) * zz) * zz) * zz) - (((pt (2)) * size) * zz)) * (zz / span)) * (zz / span))
def radical3 : I := (⟨1398353923467236888061310101689/1000000000000000000000000000000, 55934156938689489824983161381/40000000000000000000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck c radical3 (1/1000000000000000000000000000000) = true := by decide +kernel
def noIncrease : I := (((c * c) / (pt (2))) - (((pt (4)) * radical3) / (pt (3))))
theorem unchangedCutoff :
  (pt (0)).ok = true ∧
  noIncrease.ok = true ∧
  (pt (0)).hi < noIncrease.lo ∧
  c.ok = true ∧
  ((pt (2)) / ((pt (9)) * noIncrease)).ok = true ∧
  c.hi < ((pt (2)) / ((pt (9)) * noIncrease)).lo := by decide +kernel
theorem contraction :
  (pt (0)).ok = true ∧
  deriv.ok = true ∧
  (pt (0)).hi < deriv.lo ∧
  ((pt (1)) / (pt (2))).ok = true ∧
  deriv.hi < ((pt (1)) / (pt (2))).lo := by decide +kernel
def loZ0 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span))))
def loH0 : I := (((((pt (6)) / (pt (5))) * size) * loZ0) * loZ0)
def loParent0 : I := ((loH0 * (((((pt (11)) / (pt (5))) * size) * loZ0) * loZ0)) - ((size * loZ0) * loZ0))
def hiZ0 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span))))
def hiH0 : I := (((((pt (6)) / (pt (5))) * size) * hiZ0) * hiZ0)
def hiParent0 : I := ((hiH0 * (((((pt (11)) / (pt (5))) * size) * hiZ0) * hiZ0)) - ((size * hiZ0) * hiZ0))
theorem stationaryEnds :
  (lower span).ok = true ∧
  loParent0.ok = true ∧
  (lower span).hi < loParent0.lo ∧
  hiParent0.ok = true ∧
  (upper span).ok = true ∧
  hiParent0.hi < (upper span).lo := by decide +kernel
def span1 : I := (⟨138081034325188777218702937/25000000000000000000000000, 583739869963224818904747589/100000000000000000000000000, true⟩ : I)
theorem outward1 :
  loParent0.ok = true ∧
  hiParent0.ok = true ∧
  span1.lo = down (loParent0.lo * 10^26) / 10^26 ∧
  span1.hi = up (hiParent0.hi * 10^26) / 10^26 := by decide +kernel
def loZ1 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span1))))
def loH1 : I := (((((pt (6)) / (pt (5))) * size) * loZ1) * loZ1)
def loParent1 : I := ((loH1 * (((((pt (11)) / (pt (5))) * size) * loZ1) * loZ1)) - ((size * loZ1) * loZ1))
def hiZ1 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span1))))
def hiH1 : I := (((((pt (6)) / (pt (5))) * size) * hiZ1) * hiZ1)
def hiParent1 : I := ((hiH1 * (((((pt (11)) / (pt (5))) * size) * hiZ1) * hiZ1)) - ((size * hiZ1) * hiZ1))
def span2 : I := (⟨286395387440802886165557893/50000000000000000000000000, 36478367006718154968508827/6250000000000000000000000, true⟩ : I)
theorem outward2 :
  loParent1.ok = true ∧
  hiParent1.ok = true ∧
  span2.lo = down (loParent1.lo * 10^26) / 10^26 ∧
  span2.hi = up (hiParent1.hi * 10^26) / 10^26 := by decide +kernel
def loZ2 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span2))))
def loH2 : I := (((((pt (6)) / (pt (5))) * size) * loZ2) * loZ2)
def loParent2 : I := ((loH2 * (((((pt (11)) / (pt (5))) * size) * loZ2) * loZ2)) - ((size * loZ2) * loZ2))
def hiZ2 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span2))))
def hiH2 : I := (((((pt (6)) / (pt (5))) * size) * hiZ2) * hiZ2)
def hiParent2 : I := ((hiH2 * (((((pt (11)) / (pt (5))) * size) * hiZ2) * hiZ2)) - ((size * hiZ2) * hiZ2))
def span3 : I := (⟨579976970941438589824648487/100000000000000000000000000, 291812713965209840567246727/50000000000000000000000000, true⟩ : I)
theorem outward3 :
  loParent2.ok = true ∧
  hiParent2.ok = true ∧
  span3.lo = down (loParent2.lo * 10^26) / 10^26 ∧
  span3.hi = up (hiParent2.hi * 10^26) / 10^26 := by decide +kernel
def loZ3 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span3))))
def loH3 : I := (((((pt (6)) / (pt (5))) * size) * loZ3) * loZ3)
def loParent3 : I := ((loH3 * (((((pt (11)) / (pt (5))) * size) * loZ3) * loZ3)) - ((size * loZ3) * loZ3))
def hiZ3 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span3))))
def hiH3 : I := (((((pt (6)) / (pt (5))) * size) * hiZ3) * hiZ3)
def hiParent3 : I := ((hiH3 * (((((pt (11)) / (pt (5))) * size) * hiZ3) * hiZ3)) - ((size * hiZ3) * hiZ3))
def span4 : I := (⟨116480578260719670627785273/20000000000000000000000000, 583616018396365978510583009/100000000000000000000000000, true⟩ : I)
theorem outward4 :
  loParent3.ok = true ∧
  hiParent3.ok = true ∧
  span4.lo = down (loParent3.lo * 10^26) / 10^26 ∧
  span4.hi = up (hiParent3.hi * 10^26) / 10^26 := by decide +kernel
def loZ4 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span4))))
def loH4 : I := (((((pt (6)) / (pt (5))) * size) * loZ4) * loZ4)
def loParent4 : I := ((loH4 * (((((pt (11)) / (pt (5))) * size) * loZ4) * loZ4)) - ((size * loZ4) * loZ4))
def hiZ4 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span4))))
def hiH4 : I := (((((pt (6)) / (pt (5))) * size) * hiZ4) * hiZ4)
def hiParent4 : I := ((hiH4 * (((((pt (11)) / (pt (5))) * size) * hiZ4) * hiZ4)) - ((size * hiZ4) * hiZ4))
def span5 : I := (⟨291605445564454277742121083/50000000000000000000000000, 583612905492666856394604353/100000000000000000000000000, true⟩ : I)
theorem outward5 :
  loParent4.ok = true ∧
  hiParent4.ok = true ∧
  span5.lo = down (loParent4.lo * 10^26) / 10^26 ∧
  span5.hi = up (hiParent4.hi * 10^26) / 10^26 := by decide +kernel
def loZ5 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span5))))
def loH5 : I := (((((pt (6)) / (pt (5))) * size) * loZ5) * loZ5)
def loParent5 : I := ((loH5 * (((((pt (11)) / (pt (5))) * size) * loZ5) * loZ5)) - ((size * loZ5) * loZ5))
def hiZ5 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span5))))
def hiH5 : I := (((((pt (6)) / (pt (5))) * size) * hiZ5) * hiZ5)
def hiParent5 : I := ((hiH5 * (((((pt (11)) / (pt (5))) * size) * hiZ5) * hiZ5)) - ((size * hiZ5) * hiZ5))
def span6 : I := (⟨72934850290325383737099929/12500000000000000000000000, 58361187565018509311445569/10000000000000000000000000, true⟩ : I)
theorem outward6 :
  loParent5.ok = true ∧
  hiParent5.ok = true ∧
  span6.lo = down (loParent5.lo * 10^26) / 10^26 ∧
  span6.hi = up (hiParent5.hi * 10^26) / 10^26 := by decide +kernel
def loZ6 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span6))))
def loH6 : I := (((((pt (6)) / (pt (5))) * size) * loZ6) * loZ6)
def loParent6 : I := ((loH6 * (((((pt (11)) / (pt (5))) * size) * loZ6) * loZ6)) - ((size * loZ6) * loZ6))
def hiZ6 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span6))))
def hiH6 : I := (((((pt (6)) / (pt (5))) * size) * hiZ6) * hiZ6)
def hiParent6 : I := ((hiH6 * (((((pt (11)) / (pt (5))) * size) * hiZ6) * hiZ6)) - ((size * hiZ6) * hiZ6))
def span7 : I := (⟨116713500364334243840457943/20000000000000000000000000, 583611534945255063164656741/100000000000000000000000000, true⟩ : I)
theorem outward7 :
  loParent6.ok = true ∧
  hiParent6.ok = true ∧
  span7.lo = down (loParent6.lo * 10^26) / 10^26 ∧
  span7.hi = up (hiParent6.hi * 10^26) / 10^26 := by decide +kernel
def loZ7 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span7))))
def loH7 : I := (((((pt (6)) / (pt (5))) * size) * loZ7) * loZ7)
def loParent7 : I := ((loH7 * (((((pt (11)) / (pt (5))) * size) * loZ7) * loZ7)) - ((size * loZ7) * loZ7))
def hiZ7 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span7))))
def hiH7 : I := (((((pt (6)) / (pt (5))) * size) * hiZ7) * hiZ7)
def hiParent7 : I := ((hiH7 * (((((pt (11)) / (pt (5))) * size) * hiZ7) * hiZ7)) - ((size * hiZ7) * hiZ7))
def span8 : I := (⟨291798426866923490144823057/50000000000000000000000000, 583611422228920020997190321/100000000000000000000000000, true⟩ : I)
theorem outward8 :
  loParent7.ok = true ∧
  hiParent7.ok = true ∧
  span8.lo = down (loParent7.lo * 10^26) / 10^26 ∧
  span8.hi = up (hiParent7.hi * 10^26) / 10^26 := by decide +kernel
def loZ8 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span8))))
def loH8 : I := (((((pt (6)) / (pt (5))) * size) * loZ8) * loZ8)
def loParent8 : I := ((loH8 * (((((pt (11)) / (pt (5))) * size) * loZ8) * loZ8)) - ((size * loZ8) * loZ8))
def hiZ8 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span8))))
def hiH8 : I := (((((pt (6)) / (pt (5))) * size) * hiZ8) * hiZ8)
def hiParent8 : I := ((hiH8 * (((((pt (11)) / (pt (5))) * size) * hiZ8) * hiZ8)) - ((size * hiZ8) * hiZ8))
def span9 : I := (⟨291803282551327741188961913/50000000000000000000000000, 583611384938646053444623859/100000000000000000000000000, true⟩ : I)
theorem outward9 :
  loParent8.ok = true ∧
  hiParent8.ok = true ∧
  span9.lo = down (loParent8.lo * 10^26) / 10^26 ∧
  span9.hi = up (hiParent8.hi * 10^26) / 10^26 := by decide +kernel
def loZ9 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span9))))
def loH9 : I := (((((pt (6)) / (pt (5))) * size) * loZ9) * loZ9)
def loParent9 : I := ((loH9 * (((((pt (11)) / (pt (5))) * size) * loZ9) * loZ9)) - ((size * loZ9) * loZ9))
def hiZ9 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span9))))
def hiH9 : I := (((((pt (6)) / (pt (5))) * size) * hiZ9) * hiZ9)
def hiParent9 : I := ((hiH9 * (((((pt (11)) / (pt (5))) * size) * hiZ9) * hiZ9)) - ((size * hiZ9) * hiZ9))
def span10 : I := (⟨291804889015140620055681251/50000000000000000000000000, 583611372601793354628822261/100000000000000000000000000, true⟩ : I)
theorem outward10 :
  loParent9.ok = true ∧
  hiParent9.ok = true ∧
  span10.lo = down (loParent9.lo * 10^26) / 10^26 ∧
  span10.hi = up (hiParent9.hi * 10^26) / 10^26 := by decide +kernel
def loZ10 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span10))))
def loH10 : I := (((((pt (6)) / (pt (5))) * size) * loZ10) * loZ10)
def loParent10 : I := ((loH10 * (((((pt (11)) / (pt (5))) * size) * loZ10) * loZ10)) - ((size * loZ10) * loZ10))
def hiZ10 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span10))))
def hiH10 : I := (((((pt (6)) / (pt (5))) * size) * hiZ10) * hiZ10)
def hiParent10 : I := ((hiH10 * (((((pt (11)) / (pt (5))) * size) * hiZ10) * hiZ10)) - ((size * hiZ10) * hiZ10))
def span11 : I := (⟨583610840982261544428961707/100000000000000000000000000, 583611368520355252813611567/100000000000000000000000000, true⟩ : I)
theorem outward11 :
  loParent10.ok = true ∧
  hiParent10.ok = true ∧
  span11.lo = down (loParent10.lo * 10^26) / 10^26 ∧
  span11.hi = up (hiParent10.hi * 10^26) / 10^26 := by decide +kernel
def loZ11 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span11))))
def loH11 : I := (((((pt (6)) / (pt (5))) * size) * loZ11) * loZ11)
def loParent11 : I := ((loH11 * (((((pt (11)) / (pt (5))) * size) * loZ11) * loZ11)) - ((size * loZ11) * loZ11))
def hiZ11 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span11))))
def hiH11 : I := (((((pt (6)) / (pt (5))) * size) * hiZ11) * hiZ11)
def hiParent11 : I := ((hiH11 * (((((pt (11)) / (pt (5))) * size) * hiZ11) * hiZ11)) - ((size * hiZ11) * hiZ11))
def span12 : I := (⟨291805596321453911148262111/50000000000000000000000000, 583611367170080773144669893/100000000000000000000000000, true⟩ : I)
theorem outward12 :
  loParent11.ok = true ∧
  hiParent11.ok = true ∧
  span12.lo = down (loParent11.lo * 10^26) / 10^26 ∧
  span12.hi = up (hiParent11.hi * 10^26) / 10^26 := by decide +kernel
def loZ12 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span12))))
def loH12 : I := (((((pt (6)) / (pt (5))) * size) * loZ12) * loZ12)
def loParent12 : I := ((loH12 * (((((pt (11)) / (pt (5))) * size) * loZ12) * loZ12)) - ((size * loZ12) * loZ12))
def hiZ12 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span12))))
def hiH12 : I := (((((pt (6)) / (pt (5))) * size) * hiZ12) * hiZ12)
def hiParent12 : I := ((hiH12 * (((((pt (11)) / (pt (5))) * size) * hiZ12) * hiZ12)) - ((size * hiZ12) * hiZ12))
def span13 : I := (⟨2279731675718650604277669/390625000000000000000000, 29180568336168269515186339/5000000000000000000000000, true⟩ : I)
theorem outward13 :
  loParent12.ok = true ∧
  hiParent12.ok = true ∧
  span13.lo = down (loParent12.lo * 10^26) / 10^26 ∧
  span13.hi = up (hiParent12.hi * 10^26) / 10^26 := by decide +kernel
def loZ13 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span13))))
def loH13 : I := (((((pt (6)) / (pt (5))) * size) * loZ13) * loZ13)
def loParent13 : I := ((loH13 * (((((pt (11)) / (pt (5))) * size) * loZ13) * loZ13)) - ((size * loZ13) * loZ13))
def hiZ13 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span13))))
def hiH13 : I := (((((pt (6)) / (pt (5))) * size) * hiZ13) * hiZ13)
def hiParent13 : I := ((hiH13 * (((((pt (11)) / (pt (5))) * size) * hiZ13) * hiZ13)) - ((size * hiZ13) * hiZ13))
def span14 : I := (⟨72951418434181678055309409/12500000000000000000000000, 583611366575577191112183653/100000000000000000000000000, true⟩ : I)
theorem outward14 :
  loParent13.ok = true ∧
  hiParent13.ok = true ∧
  span14.lo = down (loParent13.lo * 10^26) / 10^26 ∧
  span14.hi = up (hiParent13.hi * 10^26) / 10^26 := by decide +kernel
def loZ14 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span14))))
def loH14 : I := (((((pt (6)) / (pt (5))) * size) * loZ14) * loZ14)
def loParent14 : I := ((loH14 * (((((pt (11)) / (pt (5))) * size) * loZ14) * loZ14)) - ((size * loZ14) * loZ14))
def hiZ14 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span14))))
def hiH14 : I := (((((pt (6)) / (pt (5))) * size) * hiZ14) * hiZ14)
def hiParent14 : I := ((hiH14 * (((((pt (11)) / (pt (5))) * size) * hiZ14) * hiZ14)) - ((size * hiZ14) * hiZ14))
def span15 : I := (⟨583611360207045326563529253/100000000000000000000000000, 116722273305336794962201051/20000000000000000000000000, true⟩ : I)
theorem outward15 :
  loParent14.ok = true ∧
  hiParent14.ok = true ∧
  span15.lo = down (loParent14.lo * 10^26) / 10^26 ∧
  span15.hi = up (hiParent14.hi * 10^26) / 10^26 := by decide +kernel
def loZ15 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span15))))
def loH15 : I := (((((pt (6)) / (pt (5))) * size) * loZ15) * loZ15)
def loParent15 : I := ((loH15 * (((((pt (11)) / (pt (5))) * size) * loZ15) * loZ15)) - ((size * loZ15) * loZ15))
def hiZ15 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span15))))
def hiH15 : I := (((((pt (6)) / (pt (5))) * size) * hiZ15) * hiZ15)
def hiParent15 : I := ((hiH15 * (((((pt (11)) / (pt (5))) * size) * hiZ15) * hiZ15)) - ((size * hiZ15) * hiZ15))
def span16 : I := (⟨145902841104934536115296873/25000000000000000000000000, 291805683255254242193084627/50000000000000000000000000, true⟩ : I)
theorem outward16 :
  loParent15.ok = true ∧
  hiParent15.ok = true ∧
  span16.lo = down (loParent15.lo * 10^26) / 10^26 ∧
  span16.hi = up (hiParent15.hi * 10^26) / 10^26 := by decide +kernel
def loZ16 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span16))))
def loH16 : I := (((((pt (6)) / (pt (5))) * size) * loZ16) * loZ16)
def loParent16 : I := ((loH16 * (((((pt (11)) / (pt (5))) * size) * loZ16) * loZ16)) - ((size * loZ16) * loZ16))
def hiZ16 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span16))))
def hiH16 : I := (((((pt (6)) / (pt (5))) * size) * hiZ16) * hiZ16)
def hiParent16 : I := ((hiH16 * (((((pt (11)) / (pt (5))) * size) * hiZ16) * hiZ16)) - ((size * hiZ16) * hiZ16))
def span17 : I := (⟨72951420726679506215395433/12500000000000000000000000, 116722273301031419606473527/20000000000000000000000000, true⟩ : I)
theorem outward17 :
  loParent16.ok = true ∧
  hiParent16.ok = true ∧
  span17.lo = down (loParent16.lo * 10^26) / 10^26 ∧
  span17.hi = up (hiParent16.hi * 10^26) / 10^26 := by decide +kernel
def loZ17 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span17))))
def loH17 : I := (((((pt (6)) / (pt (5))) * size) * loZ17) * loZ17)
def loParent17 : I := ((loH17 * (((((pt (11)) / (pt (5))) * size) * loZ17) * loZ17)) - ((size * loZ17) * loZ17))
def hiZ17 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span17))))
def hiH17 : I := (((((pt (6)) / (pt (5))) * size) * hiZ17) * hiZ17)
def hiParent17 : I := ((hiH17 * (((((pt (11)) / (pt (5))) * size) * hiZ17) * hiZ17)) - ((size * hiZ17) * hiZ17))
def span18 : I := (⟨291805683137258669524898967/50000000000000000000000000, 583611366503386682721525499/100000000000000000000000000, true⟩ : I)
theorem outward18 :
  loParent17.ok = true ∧
  hiParent17.ok = true ∧
  span18.lo = down (loParent17.lo * 10^26) / 10^26 ∧
  span18.hi = up (hiParent17.hi * 10^26) / 10^26 := by decide +kernel
def loZ18 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span18))))
def loH18 : I := (((((pt (6)) / (pt (5))) * size) * loZ18) * loZ18)
def loParent18 : I := ((loH18 * (((((pt (11)) / (pt (5))) * size) * loZ18) * loZ18)) - ((size * loZ18) * loZ18))
def hiZ18 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span18))))
def hiH18 : I := (((((pt (6)) / (pt (5))) * size) * hiZ18) * hiZ18)
def hiParent18 : I := ((hiH18 * (((((pt (11)) / (pt (5))) * size) * hiZ18) * hiZ18)) - ((size * hiZ18) * hiZ18))
def span19 : I := (⟨145902841606764563712893709/25000000000000000000000000, 583611366502800970876842747/100000000000000000000000000, true⟩ : I)
theorem outward19 :
  loParent18.ok = true ∧
  hiParent18.ok = true ∧
  span19.lo = down (loParent18.lo * 10^26) / 10^26 ∧
  span19.hi = up (hiParent18.hi * 10^26) / 10^26 := by decide +kernel
def loZ19 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span19))))
def loH19 : I := (((((pt (6)) / (pt (5))) * size) * loZ19) * loZ19)
def loParent19 : I := ((loH19 * (((((pt (11)) / (pt (5))) * size) * loZ19) * loZ19)) - ((size * loZ19) * loZ19))
def hiZ19 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span19))))
def hiH19 : I := (((((pt (6)) / (pt (5))) * size) * hiZ19) * hiZ19)
def hiParent19 : I := ((hiH19 * (((((pt (11)) / (pt (5))) * size) * hiZ19) * hiZ19)) - ((size * hiZ19) * hiZ19))
def span20 : I := (⟨145902841619380956696332787/25000000000000000000000000, 145902841625651799514542567/25000000000000000000000000, true⟩ : I)
theorem outward20 :
  loParent19.ok = true ∧
  hiParent19.ok = true ∧
  span20.lo = down (loParent19.lo * 10^26) / 10^26 ∧
  span20.hi = up (hiParent19.hi * 10^26) / 10^26 := by decide +kernel
def loZ20 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span20))))
def loH20 : I := (((((pt (6)) / (pt (5))) * size) * loZ20) * loZ20)
def loParent20 : I := ((loH20 * (((((pt (11)) / (pt (5))) * size) * loZ20) * loZ20)) - ((size * loZ20) * loZ20))
def hiZ20 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span20))))
def hiH20 : I := (((((pt (6)) / (pt (5))) * size) * hiZ20) * hiZ20)
def hiParent20 : I := ((hiH20 * (((((pt (11)) / (pt (5))) * size) * hiZ20) * hiZ20)) - ((size * hiZ20) * hiZ20))
def span21 : I := (⟨116722273298843900875556017/20000000000000000000000000, 291805683251271545805646691/50000000000000000000000000, true⟩ : I)
theorem outward21 :
  loParent20.ok = true ∧
  hiParent20.ok = true ∧
  span21.lo = down (loParent20.lo * 10^26) / 10^26 ∧
  span21.hi = up (hiParent20.hi * 10^26) / 10^26 := by decide +kernel
def loZ21 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span21))))
def loH21 : I := (((((pt (6)) / (pt (5))) * size) * loZ21) * loZ21)
def loParent21 : I := ((loH21 * (((((pt (11)) / (pt (5))) * size) * loZ21) * loZ21)) - ((size * loZ21) * loZ21))
def hiZ21 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span21))))
def hiH21 : I := (((((pt (6)) / (pt (5))) * size) * hiZ21) * hiZ21)
def hiParent21 : I := ((hiH21 * (((((pt (11)) / (pt (5))) * size) * hiZ21) * hiZ21)) - ((size * hiZ21) * hiZ21))
def span22 : I := (⟨58361136649974298582392137/10000000000000000000000000, 291805683251260941540922321/50000000000000000000000000, true⟩ : I)
theorem outward22 :
  loParent21.ok = true ∧
  hiParent21.ok = true ∧
  span22.lo = down (loParent21.lo * 10^26) / 10^26 ∧
  span22.hi = up (hiParent21.hi * 10^26) / 10^26 := by decide +kernel
def loZ22 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span22))))
def loH22 : I := (((((pt (6)) / (pt (5))) * size) * loZ22) * loZ22)
def loParent22 : I := ((loH22 * (((((pt (11)) / (pt (5))) * size) * loZ22) * loZ22)) - ((size * loZ22) * loZ22))
def hiZ22 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span22))))
def hiH22 : I := (((((pt (6)) / (pt (5))) * size) * hiZ22) * hiZ22)
def hiParent22 : I := ((hiH22 * (((((pt (11)) / (pt (5))) * size) * hiZ22) * hiZ22)) - ((size * hiZ22) * hiZ22))
def span23 : I := (⟨583611366501570335874016033/100000000000000000000000000, 583611366502514866599988427/100000000000000000000000000, true⟩ : I)
theorem outward23 :
  loParent22.ok = true ∧
  hiParent22.ok = true ∧
  span23.lo = down (loParent22.lo * 10^26) / 10^26 ∧
  span23.hi = up (hiParent22.hi * 10^26) / 10^26 := by decide +kernel
def loZ23 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span23))))
def loH23 : I := (((((pt (6)) / (pt (5))) * size) * loZ23) * loZ23)
def loParent23 : I := ((loH23 * (((((pt (11)) / (pt (5))) * size) * loZ23) * loZ23)) - ((size * loZ23) * loZ23))
def hiZ23 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span23))))
def hiH23 : I := (((((pt (6)) / (pt (5))) * size) * hiZ23) * hiZ23)
def hiParent23 : I := ((hiH23 * (((((pt (11)) / (pt (5))) * size) * hiZ23) * hiZ23)) - ((size * hiZ23) * hiZ23))
def span24 : I := (⟨583611366502174883610458539/100000000000000000000000000, 291805683251256272658051603/50000000000000000000000000, true⟩ : I)
theorem outward24 :
  loParent23.ok = true ∧
  hiParent23.ok = true ∧
  span24.lo = down (loParent23.lo * 10^26) / 10^26 ∧
  span24.hi = up (hiParent23.hi * 10^26) / 10^26 := by decide +kernel
def loZ24 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span24))))
def loH24 : I := (((((pt (6)) / (pt (5))) * size) * loZ24) * loZ24)
def loParent24 : I := ((loH24 * (((((pt (11)) / (pt (5))) * size) * loZ24) * loZ24)) - ((size * loZ24) * loZ24))
def hiZ24 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span24))))
def hiH24 : I := (((((pt (6)) / (pt (5))) * size) * hiZ24) * hiZ24)
def hiParent24 : I := ((hiH24 * (((((pt (11)) / (pt (5))) * size) * hiZ24) * hiZ24)) - ((size * hiZ24) * hiZ24))
def span25 : I := (⟨583611366502374887964094883/100000000000000000000000000, 583611366502511777358744203/100000000000000000000000000, true⟩ : I)
theorem outward25 :
  loParent24.ok = true ∧
  hiParent24.ok = true ∧
  span25.lo = down (loParent24.lo * 10^26) / 10^26 ∧
  span25.hi = up (hiParent24.hi * 10^26) / 10^26 := by decide +kernel
def loZ25 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span25))))
def loH25 : I := (((((pt (6)) / (pt (5))) * size) * loZ25) * loZ25)
def loParent25 : I := ((loH25 * (((((pt (11)) / (pt (5))) * size) * loZ25) * loZ25)) - ((size * loZ25) * loZ25))
def hiZ25 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span25))))
def hiH25 : I := (((((pt (6)) / (pt (5))) * size) * hiZ25) * hiZ25)
def hiParent25 : I := ((hiH25 * (((((pt (11)) / (pt (5))) * size) * hiZ25) * hiZ25)) - ((size * hiZ25) * hiZ25))
def span26 : I := (⟨2918056832512205280042529/500000000000000000000000, 58361136650251152329309157/10000000000000000000000000, true⟩ : I)
theorem outward26 :
  loParent25.ok = true ∧
  hiParent25.ok = true ∧
  span26.lo = down (loParent25.lo * 10^26) / 10^26 ∧
  span26.hi = up (hiParent25.hi * 10^26) / 10^26 := by decide +kernel
def loZ26 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span26))))
def loH26 : I := (((((pt (6)) / (pt (5))) * size) * loZ26) * loZ26)
def loParent26 : I := ((loH26 * (((((pt (11)) / (pt (5))) * size) * loZ26) * loZ26)) - ((size * loZ26) * loZ26))
def hiZ26 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span26))))
def hiH26 : I := (((((pt (6)) / (pt (5))) * size) * hiZ26) * hiZ26)
def hiParent26 : I := ((hiH26 * (((((pt (11)) / (pt (5))) * size) * hiZ26) * hiZ26)) - ((size * hiZ26) * hiZ26))
def span27 : I := (⟨72951420812807868322811703/12500000000000000000000000, 145902841625627859809946081/25000000000000000000000000, true⟩ : I)
theorem outward27 :
  loParent26.ok = true ∧
  hiParent26.ok = true ∧
  span27.lo = down (loParent26.lo * 10^26) / 10^26 ∧
  span27.hi = up (hiParent26.hi * 10^26) / 10^26 := by decide +kernel
def loZ27 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span27))))
def loH27 : I := (((((pt (6)) / (pt (5))) * size) * loZ27) * loZ27)
def loParent27 : I := ((loH27 * (((((pt (11)) / (pt (5))) * size) * loZ27) * loZ27)) - ((size * loZ27) * loZ27))
def hiZ27 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span27))))
def hiH27 : I := (((((pt (6)) / (pt (5))) * size) * hiZ27) * hiZ27)
def hiParent27 : I := ((hiH27 * (((((pt (11)) / (pt (5))) * size) * hiZ27) * hiZ27)) - ((size * hiZ27) * hiZ27))
def span28 : I := (⟨18237855203202193397100149/3125000000000000000000000, 583611366502511411432174811/100000000000000000000000000, true⟩ : I)
theorem outward28 :
  loParent27.ok = true ∧
  hiParent27.ok = true ∧
  span28.lo = down (loParent27.lo * 10^26) / 10^26 ∧
  span28.hi = up (hiParent27.hi * 10^26) / 10^26 := by decide +kernel
def loZ28 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span28))))
def loH28 : I := (((((pt (6)) / (pt (5))) * size) * loZ28) * loZ28)
def loParent28 : I := ((loH28 * (((((pt (11)) / (pt (5))) * size) * loZ28) * loZ28)) - ((size * loZ28) * loZ28))
def hiZ28 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span28))))
def hiH28 : I := (((((pt (6)) / (pt (5))) * size) * hiZ28) * hiZ28)
def hiParent28 : I := ((hiH28 * (((((pt (11)) / (pt (5))) * size) * hiZ28) * hiZ28)) - ((size * hiZ28) * hiZ28))
def span29 : I := (⟨291805683251236292320598611/50000000000000000000000000, 116722273300502280446499873/20000000000000000000000000, true⟩ : I)
theorem outward29 :
  loParent28.ok = true ∧
  hiParent28.ok = true ∧
  span29.lo = down (loParent28.lo * 10^26) / 10^26 ∧
  span29.hi = up (hiParent28.hi * 10^26) / 10^26 := by decide +kernel
def loZ29 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span29))))
def loH29 : I := (((((pt (6)) / (pt (5))) * size) * loZ29) * loZ29)
def loParent29 : I := ((loH29 * (((((pt (11)) / (pt (5))) * size) * loZ29) * loZ29)) - ((size * loZ29) * loZ29))
def hiZ29 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span29))))
def hiH29 : I := (((((pt (6)) / (pt (5))) * size) * hiZ29) * hiZ29)
def hiParent29 : I := ((hiH29 * (((((pt (11)) / (pt (5))) * size) * hiZ29) * hiZ29)) - ((size * hiZ29) * hiZ29))
def span30 : I := (⟨23344454660098935091811067/4000000000000000000000000, 583611366502511399188942951/100000000000000000000000000, true⟩ : I)
theorem outward30 :
  loParent29.ok = true ∧
  hiParent29.ok = true ∧
  span30.lo = down (loParent29.lo * 10^26) / 10^26 ∧
  span30.hi = up (hiParent29.hi * 10^26) / 10^26 := by decide +kernel
def loZ30 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span30))))
def loH30 : I := (((((pt (6)) / (pt (5))) * size) * loZ30) * loZ30)
def loParent30 : I := ((loH30 * (((((pt (11)) / (pt (5))) * size) * loZ30) * loZ30)) - ((size * loZ30) * loZ30))
def hiZ30 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span30))))
def hiH30 : I := (((((pt (6)) / (pt (5))) * size) * hiZ30) * hiZ30)
def hiParent30 : I := ((hiH30 * (((((pt (11)) / (pt (5))) * size) * hiZ30) * hiZ30)) - ((size * hiZ30) * hiZ30))
def span31 : I := (⟨58361136650247363953141993/10000000000000000000000000, 583611366502511398182033989/100000000000000000000000000, true⟩ : I)
theorem outward31 :
  loParent30.ok = true ∧
  hiParent30.ok = true ∧
  span31.lo = down (loParent30.lo * 10^26) / 10^26 ∧
  span31.hi = up (hiParent30.hi * 10^26) / 10^26 := by decide +kernel
def loZ31 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span31))))
def loH31 : I := (((((pt (6)) / (pt (5))) * size) * loZ31) * loZ31)
def loParent31 : I := ((loH31 * (((((pt (11)) / (pt (5))) * size) * loZ31) * loZ31)) - ((size * loZ31) * loZ31))
def hiZ31 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span31))))
def hiH31 : I := (((((pt (6)) / (pt (5))) * size) * hiZ31) * hiZ31)
def hiParent31 : I := ((hiH31 * (((((pt (11)) / (pt (5))) * size) * hiZ31) * hiZ31)) - ((size * hiZ31) * hiZ31))
def span32 : I := (⟨291805683251236863143897633/50000000000000000000000000, 72951420812813924731114407/12500000000000000000000000, true⟩ : I)
theorem outward32 :
  loParent31.ok = true ∧
  hiParent31.ok = true ∧
  span32.lo = down (loParent31.lo * 10^26) / 10^26 ∧
  span32.hi = up (hiParent31.hi * 10^26) / 10^26 := by decide +kernel
def loZ32 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span32))))
def loH32 : I := (((((pt (6)) / (pt (5))) * size) * loZ32) * loZ32)
def loParent32 : I := ((loH32 * (((((pt (11)) / (pt (5))) * size) * loZ32) * loZ32)) - ((size * loZ32) * loZ32))
def hiZ32 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span32))))
def hiH32 : I := (((((pt (6)) / (pt (5))) * size) * hiZ32) * hiZ32)
def hiParent32 : I := ((hiH32 * (((((pt (11)) / (pt (5))) * size) * hiZ32) * hiZ32)) - ((size * hiZ32) * hiZ32))
def span33 : I := (⟨3647571040640460968685431/625000000000000000000000, 29180568325125569886935429/5000000000000000000000000, true⟩ : I)
theorem outward33 :
  loParent32.ok = true ∧
  hiParent32.ok = true ∧
  span33.lo = down (loParent32.lo * 10^26) / 10^26 ∧
  span33.hi = up (hiParent32.hi * 10^26) / 10^26 := by decide +kernel
def loZ33 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span33))))
def loH33 : I := (((((pt (6)) / (pt (5))) * size) * loZ33) * loZ33)
def loParent33 : I := ((loH33 * (((((pt (11)) / (pt (5))) * size) * loZ33) * loZ33)) - ((size * loZ33) * loZ33))
def hiZ33 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span33))))
def hiH33 : I := (((((pt (6)) / (pt (5))) * size) * hiZ33) * hiZ33)
def hiParent33 : I := ((hiH33 * (((((pt (11)) / (pt (5))) * size) * hiZ33) * hiZ33)) - ((size * hiZ33) * hiZ33))
def span34 : I := (⟨23344454660098950579407861/4000000000000000000000000, 145902841625627849425562143/25000000000000000000000000, true⟩ : I)
theorem outward34 :
  loParent33.ok = true ∧
  hiParent33.ok = true ∧
  span34.lo = down (loParent33.lo * 10^26) / 10^26 ∧
  span34.hi = up (hiParent33.hi * 10^26) / 10^26 := by decide +kernel
def loZ34 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span34))))
def loH34 : I := (((((pt (6)) / (pt (5))) * size) * loZ34) * loZ34)
def loParent34 : I := ((loH34 * (((((pt (11)) / (pt (5))) * size) * loZ34) * loZ34)) - ((size * loZ34) * loZ34))
def hiZ34 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span34))))
def hiH34 : I := (((((pt (6)) / (pt (5))) * size) * hiZ34) * hiZ34)
def hiParent34 : I := ((hiH34 * (((((pt (11)) / (pt (5))) * size) * hiZ34) * hiZ34)) - ((size * hiZ34) * hiZ34))
def span35 : I := (⟨58361136650247376762663059/10000000000000000000000000, 291805683251255698845093199/50000000000000000000000000, true⟩ : I)
theorem outward35 :
  loParent34.ok = true ∧
  hiParent34.ok = true ∧
  span35.lo = down (loParent34.lo * 10^26) / 10^26 ∧
  span35.hi = up (hiParent34.hi * 10^26) / 10^26 := by decide +kernel
def loZ35 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span35))))
def loH35 : I := (((((pt (6)) / (pt (5))) * size) * loZ35) * loZ35)
def loParent35 : I := ((loH35 * (((((pt (11)) / (pt (5))) * size) * loZ35) * loZ35)) - ((size * loZ35) * loZ35))
def hiZ35 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span35))))
def hiH35 : I := (((((pt (6)) / (pt (5))) * size) * hiZ35) * hiZ35)
def hiParent35 : I := ((hiH35 * (((((pt (11)) / (pt (5))) * size) * hiZ35) * hiZ35)) - ((size * hiZ35) * hiZ35))
def span36 : I := (⟨58361136650247376866592071/10000000000000000000000000, 72951420812813924710774479/12500000000000000000000000, true⟩ : I)
theorem outward36 :
  loParent35.ok = true ∧
  hiParent35.ok = true ∧
  span36.lo = down (loParent35.lo * 10^26) / 10^26 ∧
  span36.hi = up (hiParent35.hi * 10^26) / 10^26 := by decide +kernel
def loZ36 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span36))))
def loH36 : I := (((((pt (6)) / (pt (5))) * size) * loZ36) * loZ36)
def loParent36 : I := ((loH36 * (((((pt (11)) / (pt (5))) * size) * loZ36) * loZ36)) - ((size * loZ36) * loZ36))
def hiZ36 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span36))))
def hiH36 : I := (((((pt (6)) / (pt (5))) * size) * hiZ36) * hiZ36)
def hiParent36 : I := ((hiH36 * (((((pt (11)) / (pt (5))) * size) * hiZ36) * hiZ36)) - ((size * hiZ36) * hiZ36))
def span37 : I := (⟨2918056832512368845048761/500000000000000000000000, 583611366502511397684875621/100000000000000000000000000, true⟩ : I)
theorem outward37 :
  loParent36.ok = true ∧
  hiParent36.ok = true ∧
  span37.lo = down (loParent36.lo * 10^26) / 10^26 ∧
  span37.hi = up (hiParent36.hi * 10^26) / 10^26 := by decide +kernel
def loZ37 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span37))))
def loH37 : I := (((((pt (6)) / (pt (5))) * size) * loZ37) * loZ37)
def loParent37 : I := ((loH37 * (((((pt (11)) / (pt (5))) * size) * loZ37) * loZ37)) - ((size * loZ37) * loZ37))
def hiZ37 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span37))))
def hiH37 : I := (((((pt (6)) / (pt (5))) * size) * hiZ37) * hiZ37)
def hiParent37 : I := ((hiH37 * (((((pt (11)) / (pt (5))) * size) * hiZ37) * hiZ37)) - ((size * hiZ37) * hiZ37))
def span38 : I := (⟨58361136650247376912350301/10000000000000000000000000, 145902841625627849421109713/25000000000000000000000000, true⟩ : I)
theorem outward38 :
  loParent37.ok = true ∧
  hiParent37.ok = true ∧
  span38.lo = down (loParent37.lo * 10^26) / 10^26 ∧
  span38.hi = up (hiParent37.hi * 10^26) / 10^26 := by decide +kernel
def loZ38 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span38))))
def loH38 : I := (((((pt (6)) / (pt (5))) * size) * loZ38) * loZ38)
def loParent38 : I := ((loH38 * (((((pt (11)) / (pt (5))) * size) * loZ38) * loZ38)) - ((size * loZ38) * loZ38))
def hiZ38 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span38))))
def hiH38 : I := (((((pt (6)) / (pt (5))) * size) * hiZ38) * hiZ38)
def hiParent38 : I := ((hiH38 * (((((pt (11)) / (pt (5))) * size) * hiZ38) * hiZ38)) - ((size * hiZ38) * hiZ38))
def span39 : I := (⟨291805683251236884580567767/50000000000000000000000000, 291805683251255698842147177/50000000000000000000000000, true⟩ : I)
theorem outward39 :
  loParent38.ok = true ∧
  hiParent38.ok = true ∧
  span39.lo = down (loParent38.lo * 10^26) / 10^26 ∧
  span39.hi = up (hiParent38.hi * 10^26) / 10^26 := by decide +kernel
def loZ39 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span39))))
def loH39 : I := (((((pt (6)) / (pt (5))) * size) * loZ39) * loZ39)
def loParent39 : I := ((loH39 * (((((pt (11)) / (pt (5))) * size) * loZ39) * loZ39)) - ((size * loZ39) * loZ39))
def hiZ39 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span39))))
def hiH39 : I := (((((pt (6)) / (pt (5))) * size) * hiZ39) * hiZ39)
def hiParent39 : I := ((hiH39 * (((((pt (11)) / (pt (5))) * size) * hiZ39) * hiZ39)) - ((size * hiZ39) * hiZ39))
def span40 : I := (⟨36475710406404610573349101/6250000000000000000000000, 583611366502511397684246549/100000000000000000000000000, true⟩ : I)
theorem outward40 :
  loParent39.ok = true ∧
  hiParent39.ok = true ∧
  span40.lo = down (loParent39.lo * 10^26) / 10^26 ∧
  span40.hi = up (hiParent39.hi * 10^26) / 10^26 := by decide +kernel
def loZ40 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span40))))
def loH40 : I := (((((pt (6)) / (pt (5))) * size) * loZ40) * loZ40)
def loParent40 : I := ((loH40 * (((((pt (11)) / (pt (5))) * size) * loZ40) * loZ40)) - ((size * loZ40) * loZ40))
def hiZ40 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span40))))
def hiH40 : I := (((((pt (6)) / (pt (5))) * size) * hiZ40) * hiZ40)
def hiParent40 : I := ((hiH40 * (((((pt (11)) / (pt (5))) * size) * hiZ40) * hiZ40)) - ((size * hiZ40) * hiZ40))
def span41 : I := (⟨291805683251236884588852257/50000000000000000000000000, 291805683251255698842115367/50000000000000000000000000, true⟩ : I)
theorem outward41 :
  loParent40.ok = true ∧
  hiParent40.ok = true ∧
  span41.lo = down (loParent40.lo * 10^26) / 10^26 ∧
  span41.hi = up (hiParent40.hi * 10^26) / 10^26 := by decide +kernel
def loZ41 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span41))))
def loH41 : I := (((((pt (6)) / (pt (5))) * size) * loZ41) * loZ41)
def loParent41 : I := ((loH41 * (((((pt (11)) / (pt (5))) * size) * loZ41) * loZ41)) - ((size * loZ41) * loZ41))
def hiZ41 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span41))))
def hiH41 : I := (((((pt (6)) / (pt (5))) * size) * hiZ41) * hiZ41)
def hiParent41 : I := ((hiH41 * (((((pt (11)) / (pt (5))) * size) * hiZ41) * hiZ41)) - ((size * hiZ41) * hiZ41))
def span42 : I := (⟨291805683251236884589533591/50000000000000000000000000, 291805683251255698842112751/50000000000000000000000000, true⟩ : I)
theorem outward42 :
  loParent41.ok = true ∧
  hiParent41.ok = true ∧
  span42.lo = down (loParent41.lo * 10^26) / 10^26 ∧
  span42.hi = up (hiParent41.hi * 10^26) / 10^26 := by decide +kernel
def loZ42 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span42))))
def loH42 : I := (((((pt (6)) / (pt (5))) * size) * loZ42) * loZ42)
def loParent42 : I := ((loH42 * (((((pt (11)) / (pt (5))) * size) * loZ42) * loZ42)) - ((size * loZ42) * loZ42))
def hiZ42 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span42))))
def hiH42 : I := (((((pt (6)) / (pt (5))) * size) * hiZ42) * hiZ42)
def hiParent42 : I := ((hiH42 * (((((pt (11)) / (pt (5))) * size) * hiZ42) * hiZ42)) - ((size * hiZ42) * hiZ42))
def span43 : I := (⟨583611366502473769179517997/100000000000000000000000000, 583611366502511397684223771/100000000000000000000000000, true⟩ : I)
theorem outward43 :
  loParent42.ok = true ∧
  hiParent42.ok = true ∧
  span43.lo = down (loParent42.lo * 10^26) / 10^26 ∧
  span43.hi = up (hiParent42.hi * 10^26) / 10^26 := by decide +kernel
def loZ43 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span43))))
def loH43 : I := (((((pt (6)) / (pt (5))) * size) * loZ43) * loZ43)
def loParent43 : I := ((loH43 * (((((pt (11)) / (pt (5))) * size) * loZ43) * loZ43)) - ((size * loZ43) * loZ43))
def hiZ43 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span43))))
def hiH43 : I := (((((pt (6)) / (pt (5))) * size) * hiZ43) * hiZ43)
def hiParent43 : I := ((hiH43 * (((((pt (11)) / (pt (5))) * size) * hiZ43) * hiZ43)) - ((size * hiZ43) * hiZ43))
def span44 : I := (⟨291805683251236884589833571/50000000000000000000000000, 291805683251255698842111599/50000000000000000000000000, true⟩ : I)
theorem outward44 :
  loParent43.ok = true ∧
  hiParent43.ok = true ∧
  span44.lo = down (loParent43.lo * 10^26) / 10^26 ∧
  span44.hi = up (hiParent43.hi * 10^26) / 10^26 := by decide +kernel
def loZ44 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span44))))
def loH44 : I := (((((pt (6)) / (pt (5))) * size) * loZ44) * loZ44)
def loParent44 : I := ((loH44 * (((((pt (11)) / (pt (5))) * size) * loZ44) * loZ44)) - ((size * loZ44) * loZ44))
def hiZ44 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span44))))
def hiH44 : I := (((((pt (6)) / (pt (5))) * size) * hiZ44) * hiZ44)
def hiParent44 : I := ((hiH44 * (((((pt (11)) / (pt (5))) * size) * hiZ44) * hiZ44)) - ((size * hiZ44) * hiZ44))
def span45 : I := (⟨145902841625618442294929121/25000000000000000000000000, 583611366502511397684223009/100000000000000000000000000, true⟩ : I)
theorem outward45 :
  loParent44.ok = true ∧
  hiParent44.ok = true ∧
  span45.lo = down (loParent44.lo * 10^26) / 10^26 ∧
  span45.hi = up (hiParent44.hi * 10^26) / 10^26 := by decide +kernel
def loZ45 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span45))))
def loH45 : I := (((((pt (6)) / (pt (5))) * size) * loZ45) * loZ45)
def loParent45 : I := ((loH45 * (((((pt (11)) / (pt (5))) * size) * loZ45) * loZ45)) - ((size * loZ45) * loZ45))
def hiZ45 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span45))))
def hiH45 : I := (((((pt (6)) / (pt (5))) * size) * hiZ45) * hiZ45)
def hiParent45 : I := ((hiH45 * (((((pt (11)) / (pt (5))) * size) * hiZ45) * hiZ45)) - ((size * hiZ45) * hiZ45))
def span46 : I := (⟨72951420812809221147466601/12500000000000000000000000, 291805683251255698842111473/50000000000000000000000000, true⟩ : I)
theorem outward46 :
  loParent45.ok = true ∧
  hiParent45.ok = true ∧
  span46.lo = down (loParent45.lo * 10^26) / 10^26 ∧
  span46.hi = up (hiParent45.hi * 10^26) / 10^26 := by decide +kernel
def loZ46 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span46))))
def loH46 : I := (((((pt (6)) / (pt (5))) * size) * loZ46) * loZ46)
def loParent46 : I := ((loH46 * (((((pt (11)) / (pt (5))) * size) * loZ46) * loZ46)) - ((size * loZ46) * loZ46))
def hiZ46 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span46))))
def hiH46 : I := (((((pt (6)) / (pt (5))) * size) * hiZ46) * hiZ46)
def hiParent46 : I := ((hiH46 * (((((pt (11)) / (pt (5))) * size) * hiZ46) * hiZ46)) - ((size * hiZ46) * hiZ46))
def span47 : I := (⟨18237855203202305286866819/3125000000000000000000000, 23344454660100455907368917/4000000000000000000000000, true⟩ : I)
theorem outward47 :
  loParent46.ok = true ∧
  hiParent46.ok = true ∧
  span47.lo = down (loParent46.lo * 10^26) / 10^26 ∧
  span47.hi = up (hiParent46.hi * 10^26) / 10^26 := by decide +kernel
def loZ47 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span47))))
def loH47 : I := (((((pt (6)) / (pt (5))) * size) * loZ47) * loZ47)
def loParent47 : I := ((loH47 * (((((pt (11)) / (pt (5))) * size) * loZ47) * loZ47)) - ((size * loZ47) * loZ47))
def hiZ47 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span47))))
def hiH47 : I := (((((pt (6)) / (pt (5))) * size) * hiZ47) * hiZ47)
def hiParent47 : I := ((hiH47 * (((((pt (11)) / (pt (5))) * size) * hiZ47) * hiZ47)) - ((size * hiZ47) * hiZ47))
def span48 : I := (⟨116722273300494753835947999/20000000000000000000000000, 291805683251255698842111459/50000000000000000000000000, true⟩ : I)
theorem outward48 :
  loParent47.ok = true ∧
  hiParent47.ok = true ∧
  span48.lo = down (loParent47.lo * 10^26) / 10^26 ∧
  span48.hi = up (hiParent47.hi * 10^26) / 10^26 := by decide +kernel
def loZ48 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span48))))
def loH48 : I := (((((pt (6)) / (pt (5))) * size) * loZ48) * loZ48)
def loParent48 : I := ((loH48 * (((((pt (11)) / (pt (5))) * size) * loZ48) * loZ48)) - ((size * loZ48) * loZ48))
def hiZ48 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span48))))
def hiH48 : I := (((((pt (6)) / (pt (5))) * size) * hiZ48) * hiZ48)
def hiParent48 : I := ((hiH48 * (((((pt (11)) / (pt (5))) * size) * hiZ48) * hiZ48)) - ((size * hiZ48) * hiZ48))
def span49 : I := (⟨291805683251236884589870293/50000000000000000000000000, 145902841625627849421055729/25000000000000000000000000, true⟩ : I)
theorem outward49 :
  loParent48.ok = true ∧
  hiParent48.ok = true ∧
  span49.lo = down (loParent48.lo * 10^26) / 10^26 ∧
  span49.hi = up (hiParent48.hi * 10^26) / 10^26 := by decide +kernel
def loZ49 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span49))))
def loH49 : I := (((((pt (6)) / (pt (5))) * size) * loZ49) * loZ49)
def loParent49 : I := ((loH49 * (((((pt (11)) / (pt (5))) * size) * loZ49) * loZ49)) - ((size * loZ49) * loZ49))
def hiZ49 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span49))))
def hiH49 : I := (((((pt (6)) / (pt (5))) * size) * hiZ49) * hiZ49)
def hiParent49 : I := ((hiH49 * (((((pt (11)) / (pt (5))) * size) * hiZ49) * hiZ49)) - ((size * hiZ49) * hiZ49))
def span50 : I := (⟨291805683251236884589870391/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward50 :
  loParent49.ok = true ∧
  hiParent49.ok = true ∧
  span50.lo = down (loParent49.lo * 10^26) / 10^26 ∧
  span50.hi = up (hiParent49.hi * 10^26) / 10^26 := by decide +kernel
def loZ50 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span50))))
def loH50 : I := (((((pt (6)) / (pt (5))) * size) * loZ50) * loZ50)
def loParent50 : I := ((loH50 * (((((pt (11)) / (pt (5))) * size) * loZ50) * loZ50)) - ((size * loZ50) * loZ50))
def hiZ50 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span50))))
def hiH50 : I := (((((pt (6)) / (pt (5))) * size) * hiZ50) * hiZ50)
def hiParent50 : I := ((hiH50 * (((((pt (11)) / (pt (5))) * size) * hiZ50) * hiZ50)) - ((size * hiZ50) * hiZ50))
def span51 : I := (⟨291805683251236884589870423/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward51 :
  loParent50.ok = true ∧
  hiParent50.ok = true ∧
  span51.lo = down (loParent50.lo * 10^26) / 10^26 ∧
  span51.hi = up (hiParent50.hi * 10^26) / 10^26 := by decide +kernel
def loZ51 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span51))))
def loH51 : I := (((((pt (6)) / (pt (5))) * size) * loZ51) * loZ51)
def loParent51 : I := ((loH51 * (((((pt (11)) / (pt (5))) * size) * loZ51) * loZ51)) - ((size * loZ51) * loZ51))
def hiZ51 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span51))))
def hiH51 : I := (((((pt (6)) / (pt (5))) * size) * hiZ51) * hiZ51)
def hiParent51 : I := ((hiH51 * (((((pt (11)) / (pt (5))) * size) * hiZ51) * hiZ51)) - ((size * hiZ51) * hiZ51))
def span52 : I := (⟨145902841625618442294935217/25000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward52 :
  loParent51.ok = true ∧
  hiParent51.ok = true ∧
  span52.lo = down (loParent51.lo * 10^26) / 10^26 ∧
  span52.hi = up (hiParent51.hi * 10^26) / 10^26 := by decide +kernel
def loZ52 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span52))))
def loH52 : I := (((((pt (6)) / (pt (5))) * size) * loZ52) * loZ52)
def loParent52 : I := ((loH52 * (((((pt (11)) / (pt (5))) * size) * loZ52) * loZ52)) - ((size * loZ52) * loZ52))
def hiZ52 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span52))))
def hiH52 : I := (((((pt (6)) / (pt (5))) * size) * hiZ52) * hiZ52)
def hiParent52 : I := ((hiH52 * (((((pt (11)) / (pt (5))) * size) * hiZ52) * hiZ52)) - ((size * hiZ52) * hiZ52))
def span53 : I := (⟨4668890932019790153437927/800000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward53 :
  loParent52.ok = true ∧
  hiParent52.ok = true ∧
  span53.lo = down (loParent52.lo * 10^26) / 10^26 ∧
  span53.hi = up (hiParent52.hi * 10^26) / 10^26 := by decide +kernel
def loZ53 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span53))))
def loH53 : I := (((((pt (6)) / (pt (5))) * size) * loZ53) * loZ53)
def loParent53 : I := ((loH53 * (((((pt (11)) / (pt (5))) * size) * loZ53) * loZ53)) - ((size * loZ53) * loZ53))
def hiZ53 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span53))))
def hiH53 : I := (((((pt (6)) / (pt (5))) * size) * hiZ53) * hiZ53)
def hiParent53 : I := ((hiH53 * (((((pt (11)) / (pt (5))) * size) * hiZ53) * hiZ53)) - ((size * hiZ53) * hiZ53))
def span54 : I := (⟨583611366502473769179740877/100000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward54 :
  loParent53.ok = true ∧
  hiParent53.ok = true ∧
  span54.lo = down (loParent53.lo * 10^26) / 10^26 ∧
  span54.hi = up (hiParent53.hi * 10^26) / 10^26 := by decide +kernel
def loZ54 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span54))))
def loH54 : I := (((((pt (6)) / (pt (5))) * size) * loZ54) * loZ54)
def loParent54 : I := ((loH54 * (((((pt (11)) / (pt (5))) * size) * loZ54) * loZ54)) - ((size * loZ54) * loZ54))
def hiZ54 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span54))))
def hiH54 : I := (((((pt (6)) / (pt (5))) * size) * hiZ54) * hiZ54)
def hiParent54 : I := ((hiH54 * (((((pt (11)) / (pt (5))) * size) * hiZ54) * hiZ54)) - ((size * hiZ54) * hiZ54))
def span55 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward55 :
  loParent54.ok = true ∧
  hiParent54.ok = true ∧
  span55.lo = down (loParent54.lo * 10^26) / 10^26 ∧
  span55.hi = up (hiParent54.hi * 10^26) / 10^26 := by decide +kernel
def loZ55 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span55))))
def loH55 : I := (((((pt (6)) / (pt (5))) * size) * loZ55) * loZ55)
def loParent55 : I := ((loH55 * (((((pt (11)) / (pt (5))) * size) * loZ55) * loZ55)) - ((size * loZ55) * loZ55))
def hiZ55 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span55))))
def hiH55 : I := (((((pt (6)) / (pt (5))) * size) * hiZ55) * hiZ55)
def hiParent55 : I := ((hiH55 * (((((pt (11)) / (pt (5))) * size) * hiZ55) * hiZ55)) - ((size * hiZ55) * hiZ55))
def span56 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward56 :
  loParent55.ok = true ∧
  hiParent55.ok = true ∧
  span56.lo = down (loParent55.lo * 10^26) / 10^26 ∧
  span56.hi = up (hiParent55.hi * 10^26) / 10^26 := by decide +kernel
def loZ56 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span56))))
def loH56 : I := (((((pt (6)) / (pt (5))) * size) * loZ56) * loZ56)
def loParent56 : I := ((loH56 * (((((pt (11)) / (pt (5))) * size) * loZ56) * loZ56)) - ((size * loZ56) * loZ56))
def hiZ56 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span56))))
def hiH56 : I := (((((pt (6)) / (pt (5))) * size) * hiZ56) * hiZ56)
def hiParent56 : I := ((hiH56 * (((((pt (11)) / (pt (5))) * size) * hiZ56) * hiZ56)) - ((size * hiZ56) * hiZ56))
def span57 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward57 :
  loParent56.ok = true ∧
  hiParent56.ok = true ∧
  span57.lo = down (loParent56.lo * 10^26) / 10^26 ∧
  span57.hi = up (hiParent56.hi * 10^26) / 10^26 := by decide +kernel
def loZ57 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span57))))
def loH57 : I := (((((pt (6)) / (pt (5))) * size) * loZ57) * loZ57)
def loParent57 : I := ((loH57 * (((((pt (11)) / (pt (5))) * size) * loZ57) * loZ57)) - ((size * loZ57) * loZ57))
def hiZ57 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span57))))
def hiH57 : I := (((((pt (6)) / (pt (5))) * size) * hiZ57) * hiZ57)
def hiParent57 : I := ((hiH57 * (((((pt (11)) / (pt (5))) * size) * hiZ57) * hiZ57)) - ((size * hiZ57) * hiZ57))
def span58 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward58 :
  loParent57.ok = true ∧
  hiParent57.ok = true ∧
  span58.lo = down (loParent57.lo * 10^26) / 10^26 ∧
  span58.hi = up (hiParent57.hi * 10^26) / 10^26 := by decide +kernel
def loZ58 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span58))))
def loH58 : I := (((((pt (6)) / (pt (5))) * size) * loZ58) * loZ58)
def loParent58 : I := ((loH58 * (((((pt (11)) / (pt (5))) * size) * loZ58) * loZ58)) - ((size * loZ58) * loZ58))
def hiZ58 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span58))))
def hiH58 : I := (((((pt (6)) / (pt (5))) * size) * hiZ58) * hiZ58)
def hiParent58 : I := ((hiH58 * (((((pt (11)) / (pt (5))) * size) * hiZ58) * hiZ58)) - ((size * hiZ58) * hiZ58))
def span59 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward59 :
  loParent58.ok = true ∧
  hiParent58.ok = true ∧
  span59.lo = down (loParent58.lo * 10^26) / 10^26 ∧
  span59.hi = up (hiParent58.hi * 10^26) / 10^26 := by decide +kernel
def loZ59 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span59))))
def loH59 : I := (((((pt (6)) / (pt (5))) * size) * loZ59) * loZ59)
def loParent59 : I := ((loH59 * (((((pt (11)) / (pt (5))) * size) * loZ59) * loZ59)) - ((size * loZ59) * loZ59))
def hiZ59 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span59))))
def hiH59 : I := (((((pt (6)) / (pt (5))) * size) * hiZ59) * hiZ59)
def hiParent59 : I := ((hiH59 * (((((pt (11)) / (pt (5))) * size) * hiZ59) * hiZ59)) - ((size * hiZ59) * hiZ59))
def span60 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward60 :
  loParent59.ok = true ∧
  hiParent59.ok = true ∧
  span60.lo = down (loParent59.lo * 10^26) / 10^26 ∧
  span60.hi = up (hiParent59.hi * 10^26) / 10^26 := by decide +kernel
def loZ60 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span60))))
def loH60 : I := (((((pt (6)) / (pt (5))) * size) * loZ60) * loZ60)
def loParent60 : I := ((loH60 * (((((pt (11)) / (pt (5))) * size) * loZ60) * loZ60)) - ((size * loZ60) * loZ60))
def hiZ60 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span60))))
def hiH60 : I := (((((pt (6)) / (pt (5))) * size) * hiZ60) * hiZ60)
def hiParent60 : I := ((hiH60 * (((((pt (11)) / (pt (5))) * size) * hiZ60) * hiZ60)) - ((size * hiZ60) * hiZ60))
def span61 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward61 :
  loParent60.ok = true ∧
  hiParent60.ok = true ∧
  span61.lo = down (loParent60.lo * 10^26) / 10^26 ∧
  span61.hi = up (hiParent60.hi * 10^26) / 10^26 := by decide +kernel
def loZ61 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span61))))
def loH61 : I := (((((pt (6)) / (pt (5))) * size) * loZ61) * loZ61)
def loParent61 : I := ((loH61 * (((((pt (11)) / (pt (5))) * size) * loZ61) * loZ61)) - ((size * loZ61) * loZ61))
def hiZ61 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span61))))
def hiH61 : I := (((((pt (6)) / (pt (5))) * size) * hiZ61) * hiZ61)
def hiParent61 : I := ((hiH61 * (((((pt (11)) / (pt (5))) * size) * hiZ61) * hiZ61)) - ((size * hiZ61) * hiZ61))
def span62 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward62 :
  loParent61.ok = true ∧
  hiParent61.ok = true ∧
  span62.lo = down (loParent61.lo * 10^26) / 10^26 ∧
  span62.hi = up (hiParent61.hi * 10^26) / 10^26 := by decide +kernel
def loZ62 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span62))))
def loH62 : I := (((((pt (6)) / (pt (5))) * size) * loZ62) * loZ62)
def loParent62 : I := ((loH62 * (((((pt (11)) / (pt (5))) * size) * loZ62) * loZ62)) - ((size * loZ62) * loZ62))
def hiZ62 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span62))))
def hiH62 : I := (((((pt (6)) / (pt (5))) * size) * hiZ62) * hiZ62)
def hiParent62 : I := ((hiH62 * (((((pt (11)) / (pt (5))) * size) * hiZ62) * hiZ62)) - ((size * hiZ62) * hiZ62))
def span63 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward63 :
  loParent62.ok = true ∧
  hiParent62.ok = true ∧
  span63.lo = down (loParent62.lo * 10^26) / 10^26 ∧
  span63.hi = up (hiParent62.hi * 10^26) / 10^26 := by decide +kernel
def loZ63 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (lower span63))))
def loH63 : I := (((((pt (6)) / (pt (5))) * size) * loZ63) * loZ63)
def loParent63 : I := ((loH63 * (((((pt (11)) / (pt (5))) * size) * loZ63) * loZ63)) - ((size * loZ63) * loZ63))
def hiZ63 : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / (upper span63))))
def hiH63 : I := (((((pt (6)) / (pt (5))) * size) * hiZ63) * hiZ63)
def hiParent63 : I := ((hiH63 * (((((pt (11)) / (pt (5))) * size) * hiZ63) * hiZ63)) - ((size * hiZ63) * hiZ63))
def span64 : I := (⟨291805683251236884589870439/50000000000000000000000000, 116722273300502279536844583/20000000000000000000000000, true⟩ : I)
theorem outward64 :
  loParent63.ok = true ∧
  hiParent63.ok = true ∧
  span64.lo = down (loParent63.lo * 10^26) / 10^26 ∧
  span64.hi = up (hiParent63.hi * 10^26) / 10^26 := by decide +kernel
def v : I := span64
def radical4 : I := (⟨535075269053099548413845032689/250000000000000000000000000000, 267537634526551104266908400971/125000000000000000000000000000, true⟩ : I)
theorem radical4Bracket :
  sqrtCheck (((pt (2)) * c) * ((pt (1)) + ((pt (1)) / v))) radical4 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical5 : I := (⟨5168100219266799280609308403/7812500000000000000000000000, 661516828066170078832119246269/1000000000000000000000000000000, true⟩ : I)
theorem radical5Bracket :
  sqrtCheck ((((pt (2)) * b) * j) - (((pt (2)) * radical4) / (pt (3)))) radical5 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical5
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
theorem endpointGuards :
  slopeP.ok = true ∧
  (pt (0)).ok = true ∧
  slopeP.hi < (pt (0)).lo ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).ok = true ∧
  ((-(pt (7))) / (pt (10))).ok = true ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).hi < ((-(pt (7))) / (pt (10))).lo ∧
  ((pt (9)) / (pt (100))).ok = true ∧
  (((pt (2)) - (((pt (3)) * ((pt (1)) + ((pt (2)) / v))) / (((pt (11)) / (pt (5))) + ((pt (1)) / v)))) - ((pt (2)) / size)).ok = true ∧
  ((pt (9)) / (pt (100))).hi < (((pt (2)) - (((pt (3)) * ((pt (1)) + ((pt (2)) / v))) / (((pt (11)) / (pt (5))) + ((pt (1)) / v)))) - ((pt (2)) / size)).lo ∧
  (size / (pt (2))).ok = true ∧
  v.ok = true ∧
  (size / (pt (2))).hi < v.lo ∧
  (((pt (3)) * b) - c).ok = true ∧
  (pt (0)).hi < (((pt (3)) * b) - c).lo := by decide +kernel
def low : I := (pt (391078739055243/200000000000000))
def goal : I := (pt (34/25))
def radical6 : I := (⟨1094562737612827886204411674629/1000000000000000000000000000000, 1094562737612833327809298088031/1000000000000000000000000000000, true⟩ : I)
theorem radical6Bracket :
  sqrtCheck (((pt (2)) * ((pt (1)) + ((pt (1)) / v))) / c) radical6 (1/1000000000000000000000000000000) = true := by decide +kernel
def k : I := radical6
def ratio : I := (pt (16/25))
def shrink : I := (pt (8/25))
def slopeOld : I := (pt (51/100))
def h : I := (((((pt (3)) * k) * t) * t) / (pt (4)))
def rho : I := ((pt (1)) / (((pt (3)) * k) * b))
def width : I := ((b + (rho * (((pt (1)) + ((pt (2)) * h)) + ((pt (1)) / v)))) / (((pt (2)) * b) - (k / (pt (3)))))
def xOld : I := (ratio * h)
def nearPoint : I := (((k * width) / (pt (3))) + (((pt (1)) + ((pt (2)) * h)) * rho))
def near : I := (nearPoint + (rho / v))
def farA : I := ((k * slopeOld) / ((pt (3)) * shrink))
def topA : I := (k / ((pt (3)) * ratio))
def far : I := (farA + (rho * ((pt (1)) + (slopeOld * xOld))))
def topJ : I := (topA + rho)
def radical7 : I := (⟨211685384981167/1000000000000000, 8467415399247/40000000000000, true⟩ : I)
theorem radical7Bracket :
  sqrtCheck ((((pt (2)) * shrink) * xOld) / ((pt (3)) * k)) radical7 (1/1000000000000000) = true := by decide +kernel
def radical8 : I := (⟨374210427995671/1000000000000000, 74842085599137/200000000000000, true⟩ : I)
theorem radical8Bracket :
  sqrtCheck (((pt (2)) * xOld) / ((pt (3)) * k)) radical8 (1/1000000000000000) = true := by decide +kernel
theorem limitingOldGuards1 :
  far.ok = true ∧
  near.ok = true ∧
  far.hi < near.lo ∧
  topJ.ok = true ∧
  topJ.hi < near.lo ∧
  farA.ok = true ∧
  nearPoint.ok = true ∧
  farA.hi < nearPoint.lo ∧
  topA.ok = true ∧
  topA.hi < nearPoint.lo ∧
  (pt (1)).ok = true ∧
  width.ok = true ∧
  (pt (1)).hi < width.lo ∧
  (k / (pt (3))).ok = true ∧
  ((pt (2)) * b).ok = true ∧
  (k / (pt (3))).hi < ((pt (2)) * b).lo ∧
  (slopeOld * xOld).ok = true ∧
  h.ok = true ∧
  (slopeOld * xOld).hi < h.lo ∧
  (pt (0)).ok = true ∧
  ((pt (15)) - ((pt (33)) * xOld)).ok = true ∧
  (pt (0)).hi < ((pt (15)) - ((pt (33)) * xOld)).lo ∧
  (((pt (15)) * ((pt (1)) - h)) - ((pt (33)) * xOld)).ok = true ∧
  (pt (0)).hi < (((pt (15)) * ((pt (1)) - h)) - ((pt (33)) * xOld)).lo := by decide +kernel
theorem limitingOldGuards2 :
  (((pt (2)) * h) - ((pt (3)) * xOld)).ok = true ∧
  (pt (0)).hi < (((pt (2)) * h) - ((pt (3)) * xOld)).lo ∧
  (((pt (1)) + ((pt (2)) * h)) / ((k * k) * k)).ok = true ∧
  ((pt (15)) / (pt (4))).ok = true ∧
  (((pt (1)) + ((pt (2)) * h)) / ((k * k) * k)).hi < ((pt (15)) / (pt (4))).lo ∧
  ((pt (2)) * h).ok = true ∧
  ((pt (2)) * h).hi < (pt (1)).lo ∧
  (pt (33)).ok = true ∧
  ((pt (15)) * (((pt (1)) + ((pt (2)) * h)) + (((width * b) * k) * k))).ok = true ∧
  (pt (33)).hi < ((pt (15)) * (((pt (1)) + ((pt (2)) * h)) + (((width * b) * k) * k))).lo ∧
  ((((pt (2)) * h) / ((k * k) * k)) + ((width * b) / k)).ok = true ∧
  (pt (0)).hi < ((((pt (2)) * h) / ((k * k) * k)) + ((width * b) / k)).lo ∧
  (rho * ((pt (1)) + (slopeOld * xOld))).ok = true ∧
  ((((pt (2)) * width) - (pt (1))) * b).ok = true ∧
  (rho * ((pt (1)) + (slopeOld * xOld))).hi < ((((pt (2)) * width) - (pt (1))) * b).lo ∧
  (((pt (36)) * k) / (pt (25))).ok = true ∧
  nearPoint.hi < (((pt (36)) * k) / (pt (25))).lo ∧
  (((pt (25)) * k) / (pt (12))).ok = true ∧
  near.hi < (((pt (25)) * k) / (pt (12))).lo ∧
  slopeOld.ok = true ∧
  (shrink * (width + (((pt (1)) + ((pt (2)) * h)) / ((k * k) * b)))).ok = true ∧
  slopeOld.hi < (shrink * (width + (((pt (1)) + ((pt (2)) * h)) / ((k * k) * b)))).lo ∧
  (rt * t).ok = true ∧
  j.ok = true := by decide +kernel
theorem limitingOldGuards3 :
  (rt * t).hi < j.lo ∧
  (rho / v).ok = true ∧
  b.ok = true ∧
  (rho / v).hi < b.lo ∧
  (b + far).ok = true ∧
  low.ok = true ∧
  (b + far).hi < low.lo ∧
  (b + topJ).ok = true ∧
  (b + topJ).hi < low.lo ∧
  ((pt (2)) * b).hi < low.lo ∧
  (((pt (35)) * b) / (pt (17))).ok = true ∧
  (((pt (35)) * b) / (pt (17))).hi < low.lo ∧
  ((b + farA) + (((pt (201)) / (pt (100))) * radical7)).ok = true ∧
  ((b + farA) + (((pt (201)) / (pt (100))) * radical7)).hi < low.lo ∧
  ((b + topA) + (rt * radical8)).ok = true ∧
  ((b + topA) + (rt * radical8)).hi < low.lo ∧
  (b + nearPoint).ok = true ∧
  (b + nearPoint).hi < low.lo := by decide +kernel
def childRange : I := (⟨1, 34/25, true⟩ : I)
theorem childRangeEndpoints :
  childRange.lo = 1 ∧
  childRange.hi = goal.hi := by decide +kernel
def ka : I := (((pt (2)) * ((pt (1)) + ((pt (1)) / childRange))) / (((pt (3)) * b) * j))
def ga : I := (((pt (3)) * j) / ((pt (2)) * ka))
def aa : I := ((j / (pt (2))) + ((pt (1)) / (((pt (3)) * ka) * b)))
theorem ordinaryGuards :
  (pt (1)).ok = true ∧
  ga.ok = true ∧
  (pt (1)).hi < ga.lo ∧
  (((((pt (15)) * ka) * ka) * ka) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * ka) * ka) * ka) / (pt (4))).lo ∧
  (pt (33)).ok = true ∧
  ((pt (15)) * ((pt (2)) + ((pt (1)) / (upper childRange)))).ok = true ∧
  (pt (33)).hi < ((pt (15)) * ((pt (2)) + ((pt (1)) / (upper childRange)))).lo ∧
  aa.ok = true ∧
  (((pt (36)) * ka) / (pt (25))).ok = true ∧
  aa.hi < (((pt (36)) * ka) / (pt (25))).lo ∧
  j.ok = true ∧
  (((pt (25)) * ka) / (pt (12))).ok = true ∧
  j.hi < (((pt (25)) * ka) / (pt (12))).lo := by decide +kernel
theorem chainStart :
  goal.ok = true ∧
  (j / b).ok = true ∧
  goal.hi < (j / b).lo ∧
  (pt (0)).ok = true ∧
  (((((pt (9)) * b) * j) / (pt (2))) - ((pt (1)) / b)).ok = true ∧
  (pt (0)).hi < (((((pt (9)) * b) * j) / (pt (2))) - ((pt (1)) / b)).lo := by decide +kernel
def parent1 : I := (pt (38/25))
def kd1 : I := (pt (597/500))
def ht1 : I := (pt (27/20))
def entry1 : I := (pt (107/50))
def clean1 : I := (pt (341/250))
def unit1 : I := ((pt (1)) / (((pt (3)) * kd1) * b))
theorem bankOrder1 :
  (pt (1)).ok = true ∧
  ht1.ok = true ∧
  (pt (1)).hi < ht1.lo ∧
  goal.ok = true ∧
  ht1.hi < goal.lo ∧
  parent1.ok = true ∧
  goal.hi < parent1.lo ∧
  entry1.ok = true ∧
  parent1.hi < entry1.lo ∧
  clean1.ok = true ∧
  ht1.hi < clean1.lo ∧
  (unit1 / goal).ok = true ∧
  b.ok = true ∧
  (unit1 / goal).hi < b.lo ∧
  (((((pt (15)) * kd1) * kd1) * kd1) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kd1) * kd1) * kd1) / (pt (4))).lo := by decide +kernel
def pointEntry1 : I := ((((kd1 * entry1) / (pt (3))) + unit1) / ht1)
def jointEntry1 : I := (pointEntry1 + (unit1 / goal))
theorem bankEntry1 :
  jointEntry1.ok = true ∧
  j.ok = true ∧
  jointEntry1.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * entry1) - (parent1 + ht1)) * b) - jointEntry1).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * entry1) - (parent1 + ht1)) * b) - jointEntry1).lo ∧
  entry1.ok = true ∧
  ((pt (3)) * ht1).ok = true ∧
  entry1.hi < ((pt (3)) * ht1).lo ∧
  ((pt (2)) * pointEntry1).ok = true ∧
  (((pt (8)) * ht1) * b).ok = true ∧
  ((pt (2)) * pointEntry1).hi < (((pt (8)) * ht1) * b).lo ∧
  pointEntry1.ok = true ∧
  (((pt (36)) * kd1) / (pt (25))).ok = true ∧
  pointEntry1.hi < (((pt (36)) * kd1) / (pt (25))).lo ∧
  (((pt (25)) * kd1) / (pt (12))).ok = true ∧
  jointEntry1.hi < (((pt (25)) * kd1) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entry1 * b) * kd1) * kd1).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entry1 * b) * kd1) * kd1).lo := by decide +kernel
def pointCleanup1 : I := ((((kd1 * clean1) / (pt (3))) + unit1) / (pt (1)))
def jointCleanup1 : I := (pointCleanup1 + (unit1 / goal))
theorem bankCleanup1 :
  jointCleanup1.ok = true ∧
  j.ok = true ∧
  jointCleanup1.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * clean1) - ht1) * b) - jointCleanup1).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * clean1) - ht1) * b) - jointCleanup1).lo ∧
  clean1.ok = true ∧
  ((pt (3)) * (pt (1))).ok = true ∧
  clean1.hi < ((pt (3)) * (pt (1))).lo ∧
  ((pt (2)) * pointCleanup1).ok = true ∧
  (((pt (8)) * (pt (1))) * b).ok = true ∧
  ((pt (2)) * pointCleanup1).hi < (((pt (8)) * (pt (1))) * b).lo ∧
  pointCleanup1.ok = true ∧
  (((pt (36)) * kd1) / (pt (25))).ok = true ∧
  pointCleanup1.hi < (((pt (36)) * kd1) / (pt (25))).lo ∧
  (((pt (25)) * kd1) / (pt (12))).ok = true ∧
  jointCleanup1.hi < (((pt (25)) * kd1) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((clean1 * b) * kd1) * kd1).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((clean1 * b) * kd1) * kd1).lo := by decide +kernel
def parent2 : I := (pt (2))
def kd2 : I := (pt (1103/1000))
def ht2 : I := (pt (709/500))
def entry2 : I := (pt (1217/500))
def clean2 : I := (pt (711/500))
def unit2 : I := ((pt (1)) / (((pt (3)) * kd2) * b))
theorem bankOrder2 :
  (pt (1)).ok = true ∧
  ht2.ok = true ∧
  (pt (1)).hi < ht2.lo ∧
  parent1.ok = true ∧
  ht2.hi < parent1.lo ∧
  parent2.ok = true ∧
  parent1.hi < parent2.lo ∧
  entry2.ok = true ∧
  parent2.hi < entry2.lo ∧
  clean2.ok = true ∧
  ht2.hi < clean2.lo ∧
  (unit2 / parent1).ok = true ∧
  b.ok = true ∧
  (unit2 / parent1).hi < b.lo ∧
  (((((pt (15)) * kd2) * kd2) * kd2) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kd2) * kd2) * kd2) / (pt (4))).lo := by decide +kernel
def pointEntry2 : I := ((((kd2 * entry2) / (pt (3))) + unit2) / ht2)
def jointEntry2 : I := (pointEntry2 + (unit2 / parent1))
theorem bankEntry2 :
  jointEntry2.ok = true ∧
  j.ok = true ∧
  jointEntry2.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * entry2) - (parent2 + ht2)) * b) - jointEntry2).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * entry2) - (parent2 + ht2)) * b) - jointEntry2).lo ∧
  entry2.ok = true ∧
  ((pt (3)) * ht2).ok = true ∧
  entry2.hi < ((pt (3)) * ht2).lo ∧
  ((pt (2)) * pointEntry2).ok = true ∧
  (((pt (8)) * ht2) * b).ok = true ∧
  ((pt (2)) * pointEntry2).hi < (((pt (8)) * ht2) * b).lo ∧
  pointEntry2.ok = true ∧
  (((pt (36)) * kd2) / (pt (25))).ok = true ∧
  pointEntry2.hi < (((pt (36)) * kd2) / (pt (25))).lo ∧
  (((pt (25)) * kd2) / (pt (12))).ok = true ∧
  jointEntry2.hi < (((pt (25)) * kd2) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entry2 * b) * kd2) * kd2).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entry2 * b) * kd2) * kd2).lo := by decide +kernel
def pointCleanup2 : I := ((((kd2 * clean2) / (pt (3))) + unit2) / (pt (1)))
def jointCleanup2 : I := (pointCleanup2 + (unit2 / parent1))
theorem bankCleanup2 :
  jointCleanup2.ok = true ∧
  j.ok = true ∧
  jointCleanup2.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * clean2) - ht2) * b) - jointCleanup2).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * clean2) - ht2) * b) - jointCleanup2).lo ∧
  clean2.ok = true ∧
  ((pt (3)) * (pt (1))).ok = true ∧
  clean2.hi < ((pt (3)) * (pt (1))).lo ∧
  ((pt (2)) * pointCleanup2).ok = true ∧
  (((pt (8)) * (pt (1))) * b).ok = true ∧
  ((pt (2)) * pointCleanup2).hi < (((pt (8)) * (pt (1))) * b).lo ∧
  pointCleanup2.ok = true ∧
  (((pt (36)) * kd2) / (pt (25))).ok = true ∧
  pointCleanup2.hi < (((pt (36)) * kd2) / (pt (25))).lo ∧
  (((pt (25)) * kd2) / (pt (12))).ok = true ∧
  jointCleanup2.hi < (((pt (25)) * kd2) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((clean2 * b) * kd2) * kd2).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((clean2 * b) * kd2) * kd2).lo := by decide +kernel
def parent3 : I := (pt (14/5))
def kd3 : I := (pt (991/1000))
def ht3 : I := (pt (783/500))
def entry3 : I := (pt (3159/1000))
def clean3 : I := (pt (157/100))
def unit3 : I := ((pt (1)) / (((pt (3)) * kd3) * b))
theorem bankOrder3 :
  (pt (1)).ok = true ∧
  ht3.ok = true ∧
  (pt (1)).hi < ht3.lo ∧
  parent2.ok = true ∧
  ht3.hi < parent2.lo ∧
  parent3.ok = true ∧
  parent2.hi < parent3.lo ∧
  entry3.ok = true ∧
  parent3.hi < entry3.lo ∧
  clean3.ok = true ∧
  ht3.hi < clean3.lo ∧
  (unit3 / parent2).ok = true ∧
  b.ok = true ∧
  (unit3 / parent2).hi < b.lo ∧
  (((((pt (15)) * kd3) * kd3) * kd3) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kd3) * kd3) * kd3) / (pt (4))).lo := by decide +kernel
def pointEntry3 : I := ((((kd3 * entry3) / (pt (3))) + unit3) / ht3)
def jointEntry3 : I := (pointEntry3 + (unit3 / parent2))
theorem bankEntry3 :
  jointEntry3.ok = true ∧
  j.ok = true ∧
  jointEntry3.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * entry3) - (parent3 + ht3)) * b) - jointEntry3).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * entry3) - (parent3 + ht3)) * b) - jointEntry3).lo ∧
  entry3.ok = true ∧
  ((pt (3)) * ht3).ok = true ∧
  entry3.hi < ((pt (3)) * ht3).lo ∧
  ((pt (2)) * pointEntry3).ok = true ∧
  (((pt (8)) * ht3) * b).ok = true ∧
  ((pt (2)) * pointEntry3).hi < (((pt (8)) * ht3) * b).lo ∧
  pointEntry3.ok = true ∧
  (((pt (36)) * kd3) / (pt (25))).ok = true ∧
  pointEntry3.hi < (((pt (36)) * kd3) / (pt (25))).lo ∧
  (((pt (25)) * kd3) / (pt (12))).ok = true ∧
  jointEntry3.hi < (((pt (25)) * kd3) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entry3 * b) * kd3) * kd3).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entry3 * b) * kd3) * kd3).lo := by decide +kernel
def pointCleanup3 : I := ((((kd3 * clean3) / (pt (3))) + unit3) / (pt (1)))
def jointCleanup3 : I := (pointCleanup3 + (unit3 / parent2))
theorem bankCleanup3 :
  jointCleanup3.ok = true ∧
  j.ok = true ∧
  jointCleanup3.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * clean3) - ht3) * b) - jointCleanup3).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * clean3) - ht3) * b) - jointCleanup3).lo ∧
  clean3.ok = true ∧
  ((pt (3)) * (pt (1))).ok = true ∧
  clean3.hi < ((pt (3)) * (pt (1))).lo ∧
  ((pt (2)) * pointCleanup3).ok = true ∧
  (((pt (8)) * (pt (1))) * b).ok = true ∧
  ((pt (2)) * pointCleanup3).hi < (((pt (8)) * (pt (1))) * b).lo ∧
  pointCleanup3.ok = true ∧
  (((pt (36)) * kd3) / (pt (25))).ok = true ∧
  pointCleanup3.hi < (((pt (36)) * kd3) / (pt (25))).lo ∧
  (((pt (25)) * kd3) / (pt (12))).ok = true ∧
  jointCleanup3.hi < (((pt (25)) * kd3) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((clean3 * b) * kd3) * kd3).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((clean3 * b) * kd3) * kd3).lo := by decide +kernel
def parent4 : I := (pt (37/10))
def kd4 : I := (pt (917/1000))
def ht4 : I := (pt (1737/1000))
def entry4 : I := (pt (4089/1000))
def clean4 : I := (pt (1741/1000))
def unit4 : I := ((pt (1)) / (((pt (3)) * kd4) * b))
theorem bankOrder4 :
  (pt (1)).ok = true ∧
  ht4.ok = true ∧
  (pt (1)).hi < ht4.lo ∧
  parent3.ok = true ∧
  ht4.hi < parent3.lo ∧
  parent4.ok = true ∧
  parent3.hi < parent4.lo ∧
  entry4.ok = true ∧
  parent4.hi < entry4.lo ∧
  clean4.ok = true ∧
  ht4.hi < clean4.lo ∧
  (unit4 / parent3).ok = true ∧
  b.ok = true ∧
  (unit4 / parent3).hi < b.lo ∧
  (((((pt (15)) * kd4) * kd4) * kd4) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kd4) * kd4) * kd4) / (pt (4))).lo := by decide +kernel
def pointEntry4 : I := ((((kd4 * entry4) / (pt (3))) + unit4) / ht4)
def jointEntry4 : I := (pointEntry4 + (unit4 / parent3))
theorem bankEntry4 :
  jointEntry4.ok = true ∧
  j.ok = true ∧
  jointEntry4.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * entry4) - (parent4 + ht4)) * b) - jointEntry4).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * entry4) - (parent4 + ht4)) * b) - jointEntry4).lo ∧
  entry4.ok = true ∧
  ((pt (3)) * ht4).ok = true ∧
  entry4.hi < ((pt (3)) * ht4).lo ∧
  ((pt (2)) * pointEntry4).ok = true ∧
  (((pt (8)) * ht4) * b).ok = true ∧
  ((pt (2)) * pointEntry4).hi < (((pt (8)) * ht4) * b).lo ∧
  pointEntry4.ok = true ∧
  (((pt (36)) * kd4) / (pt (25))).ok = true ∧
  pointEntry4.hi < (((pt (36)) * kd4) / (pt (25))).lo ∧
  (((pt (25)) * kd4) / (pt (12))).ok = true ∧
  jointEntry4.hi < (((pt (25)) * kd4) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entry4 * b) * kd4) * kd4).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entry4 * b) * kd4) * kd4).lo := by decide +kernel
def pointCleanup4 : I := ((((kd4 * clean4) / (pt (3))) + unit4) / (pt (1)))
def jointCleanup4 : I := (pointCleanup4 + (unit4 / parent3))
theorem bankCleanup4 :
  jointCleanup4.ok = true ∧
  j.ok = true ∧
  jointCleanup4.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * clean4) - ht4) * b) - jointCleanup4).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * clean4) - ht4) * b) - jointCleanup4).lo ∧
  clean4.ok = true ∧
  ((pt (3)) * (pt (1))).ok = true ∧
  clean4.hi < ((pt (3)) * (pt (1))).lo ∧
  ((pt (2)) * pointCleanup4).ok = true ∧
  (((pt (8)) * (pt (1))) * b).ok = true ∧
  ((pt (2)) * pointCleanup4).hi < (((pt (8)) * (pt (1))) * b).lo ∧
  pointCleanup4.ok = true ∧
  (((pt (36)) * kd4) / (pt (25))).ok = true ∧
  pointCleanup4.hi < (((pt (36)) * kd4) / (pt (25))).lo ∧
  (((pt (25)) * kd4) / (pt (12))).ok = true ∧
  jointCleanup4.hi < (((pt (25)) * kd4) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((clean4 * b) * kd4) * kd4).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((clean4 * b) * kd4) * kd4).lo := by decide +kernel
def parent5 : I := (pt (9/2))
def kd5 : I := (pt (443/500))
def ht5 : I := (pt (1861/1000))
def entry5 : I := (pt (1201/250))
def clean5 : I := (pt (373/200))
def unit5 : I := ((pt (1)) / (((pt (3)) * kd5) * b))
theorem bankOrder5 :
  (pt (1)).ok = true ∧
  ht5.ok = true ∧
  (pt (1)).hi < ht5.lo ∧
  parent4.ok = true ∧
  ht5.hi < parent4.lo ∧
  parent5.ok = true ∧
  parent4.hi < parent5.lo ∧
  entry5.ok = true ∧
  parent5.hi < entry5.lo ∧
  clean5.ok = true ∧
  ht5.hi < clean5.lo ∧
  (unit5 / parent4).ok = true ∧
  b.ok = true ∧
  (unit5 / parent4).hi < b.lo ∧
  (((((pt (15)) * kd5) * kd5) * kd5) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kd5) * kd5) * kd5) / (pt (4))).lo := by decide +kernel
def pointEntry5 : I := ((((kd5 * entry5) / (pt (3))) + unit5) / ht5)
def jointEntry5 : I := (pointEntry5 + (unit5 / parent4))
theorem bankEntry5 :
  jointEntry5.ok = true ∧
  j.ok = true ∧
  jointEntry5.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * entry5) - (parent5 + ht5)) * b) - jointEntry5).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * entry5) - (parent5 + ht5)) * b) - jointEntry5).lo ∧
  entry5.ok = true ∧
  ((pt (3)) * ht5).ok = true ∧
  entry5.hi < ((pt (3)) * ht5).lo ∧
  ((pt (2)) * pointEntry5).ok = true ∧
  (((pt (8)) * ht5) * b).ok = true ∧
  ((pt (2)) * pointEntry5).hi < (((pt (8)) * ht5) * b).lo ∧
  pointEntry5.ok = true ∧
  (((pt (36)) * kd5) / (pt (25))).ok = true ∧
  pointEntry5.hi < (((pt (36)) * kd5) / (pt (25))).lo ∧
  (((pt (25)) * kd5) / (pt (12))).ok = true ∧
  jointEntry5.hi < (((pt (25)) * kd5) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entry5 * b) * kd5) * kd5).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entry5 * b) * kd5) * kd5).lo := by decide +kernel
def pointCleanup5 : I := ((((kd5 * clean5) / (pt (3))) + unit5) / (pt (1)))
def jointCleanup5 : I := (pointCleanup5 + (unit5 / parent4))
theorem bankCleanup5 :
  jointCleanup5.ok = true ∧
  j.ok = true ∧
  jointCleanup5.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * clean5) - ht5) * b) - jointCleanup5).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * clean5) - ht5) * b) - jointCleanup5).lo ∧
  clean5.ok = true ∧
  ((pt (3)) * (pt (1))).ok = true ∧
  clean5.hi < ((pt (3)) * (pt (1))).lo ∧
  ((pt (2)) * pointCleanup5).ok = true ∧
  (((pt (8)) * (pt (1))) * b).ok = true ∧
  ((pt (2)) * pointCleanup5).hi < (((pt (8)) * (pt (1))) * b).lo ∧
  pointCleanup5.ok = true ∧
  (((pt (36)) * kd5) / (pt (25))).ok = true ∧
  pointCleanup5.hi < (((pt (36)) * kd5) / (pt (25))).lo ∧
  (((pt (25)) * kd5) / (pt (12))).ok = true ∧
  jointCleanup5.hi < (((pt (25)) * kd5) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((clean5 * b) * kd5) * kd5).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((clean5 * b) * kd5) * kd5).lo := by decide +kernel
def parent6 : I := (pt (5))
def kd6 : I := (pt (869/1000))
def ht6 : I := (pt (242/125))
def entry6 : I := (pt (2631/500))
def clean6 : I := (pt (97/50))
def unit6 : I := ((pt (1)) / (((pt (3)) * kd6) * b))
theorem bankOrder6 :
  (pt (1)).ok = true ∧
  ht6.ok = true ∧
  (pt (1)).hi < ht6.lo ∧
  parent5.ok = true ∧
  ht6.hi < parent5.lo ∧
  parent6.ok = true ∧
  parent5.hi < parent6.lo ∧
  entry6.ok = true ∧
  parent6.hi < entry6.lo ∧
  clean6.ok = true ∧
  ht6.hi < clean6.lo ∧
  (unit6 / parent5).ok = true ∧
  b.ok = true ∧
  (unit6 / parent5).hi < b.lo ∧
  (((((pt (15)) * kd6) * kd6) * kd6) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kd6) * kd6) * kd6) / (pt (4))).lo := by decide +kernel
def pointEntry6 : I := ((((kd6 * entry6) / (pt (3))) + unit6) / ht6)
def jointEntry6 : I := (pointEntry6 + (unit6 / parent5))
theorem bankEntry6 :
  jointEntry6.ok = true ∧
  j.ok = true ∧
  jointEntry6.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * entry6) - (parent6 + ht6)) * b) - jointEntry6).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * entry6) - (parent6 + ht6)) * b) - jointEntry6).lo ∧
  entry6.ok = true ∧
  ((pt (3)) * ht6).ok = true ∧
  entry6.hi < ((pt (3)) * ht6).lo ∧
  ((pt (2)) * pointEntry6).ok = true ∧
  (((pt (8)) * ht6) * b).ok = true ∧
  ((pt (2)) * pointEntry6).hi < (((pt (8)) * ht6) * b).lo ∧
  pointEntry6.ok = true ∧
  (((pt (36)) * kd6) / (pt (25))).ok = true ∧
  pointEntry6.hi < (((pt (36)) * kd6) / (pt (25))).lo ∧
  (((pt (25)) * kd6) / (pt (12))).ok = true ∧
  jointEntry6.hi < (((pt (25)) * kd6) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entry6 * b) * kd6) * kd6).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entry6 * b) * kd6) * kd6).lo := by decide +kernel
def pointCleanup6 : I := ((((kd6 * clean6) / (pt (3))) + unit6) / (pt (1)))
def jointCleanup6 : I := (pointCleanup6 + (unit6 / parent5))
theorem bankCleanup6 :
  jointCleanup6.ok = true ∧
  j.ok = true ∧
  jointCleanup6.hi < j.lo ∧
  (pt (0)).ok = true ∧
  (((((pt (2)) * clean6) - ht6) * b) - jointCleanup6).ok = true ∧
  (pt (0)).hi < (((((pt (2)) * clean6) - ht6) * b) - jointCleanup6).lo ∧
  clean6.ok = true ∧
  ((pt (3)) * (pt (1))).ok = true ∧
  clean6.hi < ((pt (3)) * (pt (1))).lo ∧
  ((pt (2)) * pointCleanup6).ok = true ∧
  (((pt (8)) * (pt (1))) * b).ok = true ∧
  ((pt (2)) * pointCleanup6).hi < (((pt (8)) * (pt (1))) * b).lo ∧
  pointCleanup6.ok = true ∧
  (((pt (36)) * kd6) / (pt (25))).ok = true ∧
  pointCleanup6.hi < (((pt (36)) * kd6) / (pt (25))).lo ∧
  (((pt (25)) * kd6) / (pt (12))).ok = true ∧
  jointCleanup6.hi < (((pt (25)) * kd6) / (pt (12))).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((clean6 * b) * kd6) * kd6).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((clean6 * b) * kd6) * kd6).lo := by decide +kernel
def zStar : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / span)))
def kdStar : I := ((pt (1)) / ((((pt (3)) * b) * j) * zStar))
def htStar : I := (((((pt (6)) / (pt (5))) * size) * zStar) * zStar)
def entryStar : I := (((((((((pt (66)) / (pt (25))) * size) * size) * zStar) * zStar) * zStar) * zStar) - ((size * zStar) * zStar))
def unitStar : I := ((pt (1)) / (((pt (3)) * kdStar) * b))
theorem stationaryBankGuards1 :
  (pt (1)).ok = true ∧
  htStar.ok = true ∧
  (pt (1)).hi < htStar.lo ∧
  span.ok = true ∧
  htStar.hi < span.lo ∧
  (unitStar / span).ok = true ∧
  b.ok = true ∧
  (unitStar / span).hi < b.lo ∧
  j.ok = true ∧
  (htStar * b).ok = true ∧
  j.hi < (htStar * b).lo ∧
  ((entryStar - htStar) * b).ok = true ∧
  j.hi < ((entryStar - htStar) * b).lo ∧
  ((pt (6)) / (pt (5))).ok = true ∧
  (((entryStar * b) * kdStar) * kdStar).ok = true ∧
  ((pt (6)) / (pt (5))).hi < (((entryStar * b) * kdStar) * kdStar).lo ∧
  (((((pt (15)) * kdStar) * kdStar) * kdStar) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kdStar) * kdStar) * kdStar) / (pt (4))).lo ∧
  (j - (unitStar / span)).ok = true ∧
  (((pt (36)) * kdStar) / (pt (25))).ok = true ∧
  (j - (unitStar / span)).hi < (((pt (36)) * kdStar) / (pt (25))).lo ∧
  (((pt (25)) * kdStar) / (pt (12))).ok = true ∧
  j.hi < (((pt (25)) * kdStar) / (pt (12))).lo ∧
  entryStar.ok = true := by decide +kernel
theorem stationaryBankGuards2 :
  ((pt (3)) * htStar).ok = true ∧
  entryStar.hi < ((pt (3)) * htStar).lo ∧
  (pt (3)).ok = true ∧
  htStar.hi < (pt (3)).lo ∧
  ((pt (2)) * j).ok = true ∧
  ((pt (8)) * b).ok = true ∧
  ((pt (2)) * j).hi < ((pt (8)) * b).lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms unchangedCutoff
#print axioms contraction
#print axioms stationaryEnds
#print axioms outward1
#print axioms outward2
#print axioms outward3
#print axioms outward4
#print axioms outward5
#print axioms outward6
#print axioms outward7
#print axioms outward8
#print axioms outward9
#print axioms outward10
#print axioms outward11
#print axioms outward12
#print axioms outward13
#print axioms outward14
#print axioms outward15
#print axioms outward16
#print axioms outward17
#print axioms outward18
#print axioms outward19
#print axioms outward20
#print axioms outward21
#print axioms outward22
#print axioms outward23
#print axioms outward24
#print axioms outward25
#print axioms outward26
#print axioms outward27
#print axioms outward28
#print axioms outward29
#print axioms outward30
#print axioms outward31
#print axioms outward32
#print axioms outward33
#print axioms outward34
#print axioms outward35
#print axioms outward36
#print axioms outward37
#print axioms outward38
#print axioms outward39
#print axioms outward40
#print axioms outward41
#print axioms outward42
#print axioms outward43
#print axioms outward44
#print axioms outward45
#print axioms outward46
#print axioms outward47
#print axioms outward48
#print axioms outward49
#print axioms outward50
#print axioms outward51
#print axioms outward52
#print axioms outward53
#print axioms outward54
#print axioms outward55
#print axioms outward56
#print axioms outward57
#print axioms outward58
#print axioms outward59
#print axioms outward60
#print axioms outward61
#print axioms outward62
#print axioms outward63
#print axioms outward64
#print axioms radical4Bracket
#print axioms radical5Bracket
#print axioms endpointGuards
#print axioms radical6Bracket
#print axioms radical7Bracket
#print axioms radical8Bracket
#print axioms limitingOldGuards1
#print axioms limitingOldGuards2
#print axioms limitingOldGuards3
#print axioms childRangeEndpoints
#print axioms ordinaryGuards
#print axioms chainStart
#print axioms bankOrder1
#print axioms bankEntry1
#print axioms bankCleanup1
#print axioms bankOrder2
#print axioms bankEntry2
#print axioms bankCleanup2
#print axioms bankOrder3
#print axioms bankEntry3
#print axioms bankCleanup3
#print axioms bankOrder4
#print axioms bankEntry4
#print axioms bankCleanup4
#print axioms bankOrder5
#print axioms bankEntry5
#print axioms bankCleanup5
#print axioms bankOrder6
#print axioms bankEntry6
#print axioms bankCleanup6
#print axioms stationaryBankGuards1
#print axioms stationaryBankGuards2
end Contact17Limits
