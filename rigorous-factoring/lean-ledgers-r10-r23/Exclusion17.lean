import Bounds
open Ledger Bounds
namespace Exclusion17
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (pt (195539/100000))
def b : I := (pt (411950743/500000000))
def v : I := (pt (29181/5000))
def j : I := (c - b)
def size : I := ((((pt (9)) * b) * j) * j)
def z : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / v)))
def radical0 : I := (⟨267537092262967838109485618641/125000000000000000000000000000, 2140296738103742704875884949129/1000000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (((pt (2)) * c) * ((pt (1)) + ((pt (1)) / v))) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical1 : I := (⟨661517682366769244283700307319/1000000000000000000000000000000, 661517682366769244283700307321/1000000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck ((((pt (2)) * b) * j) - (((pt (2)) * radical0) / (pt (3)))) radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical1
def radical2 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck (pt (2)) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical2
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
def radical3 : I := (⟨699176301085784800501011952923/500000000000000000000000000000, 1398352602171569601002023905847/1000000000000000000000000000000, true⟩ : I)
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
theorem baseTests :
  (c / (pt (3))).ok = true ∧
  b.ok = true ∧
  (c / (pt (3))).hi < b.lo ∧
  (c / (pt (2))).ok = true ∧
  b.hi < (c / (pt (2))).lo ∧
  (((((pt (9)) * b) * b) * j) * j).ok = true ∧
  ((pt (4)) * c).ok = true ∧
  (((((pt (9)) * b) * b) * j) * j).hi < ((pt (4)) * c).lo ∧
  (size / (pt (2))).ok = true ∧
  v.ok = true ∧
  (size / (pt (2))).hi < v.lo ∧
  (((pt (1)) + ((pt (1)) / v)) * z).ok = true ∧
  (pt (1)).ok = true ∧
  (((pt (1)) + ((pt (1)) / v)) * z).hi < (pt (1)).lo ∧
  slopeP.ok = true ∧
  (pt (0)).ok = true ∧
  slopeP.hi < (pt (0)).lo ∧
  residual.ok = true ∧
  ((-(pt (1))) / (pt (100000))).ok = true ∧
  residual.hi < ((-(pt (1))) / (pt (100000))).lo ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).ok = true ∧
  ((-(pt (7))) / (pt (10))).ok = true ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).hi < ((-(pt (7))) / (pt (10))).lo := by decide +kernel
def parent : I := ((((((size * size) * z) * z) * ((pt (1)) - (z / v))) * ((pt (1)) - (((pt (1)) + ((pt (1)) / v)) * z))) - ((size * z) * z))
theorem parentBounds :
  ((pt (9)) / (pt (100))).ok = true ∧
  (((pt (2)) - (((pt (3)) * ((pt (1)) + ((pt (2)) / v))) * z)) - ((pt (2)) / size)).ok = true ∧
  ((pt (9)) / (pt (100))).hi < (((pt (2)) - (((pt (3)) * ((pt (1)) + ((pt (2)) / v))) * z)) - ((pt (2)) / size)).lo ∧
  parent.ok = true ∧
  (pt (583601/100000)).ok = true ∧
  parent.hi < (pt (583601/100000)).lo ∧
  v.ok = true ∧
  (pt (583601/100000)).hi < v.lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms unchangedCutoff
#print axioms baseTests
#print axioms parentBounds
end Exclusion17
