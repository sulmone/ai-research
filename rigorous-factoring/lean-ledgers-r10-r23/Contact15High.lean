import Bounds
open Ledger Bounds
namespace Contact15High
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (pt (998195229059003/500000000000000))
def radical0 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical0
def radical1 : I := (⟨706468410142662712958140159679/500000000000000000000000000000, 1412936820285325425916280319359/1000000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck c radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical2 : I := (⟨93325953625720657051495357257/200000000000000000000000000000, 466629768128603285257476786289/1000000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((c * c) - (((pt (8)) * radical1) / (pt (3)))) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def b : I := ((c - radical2) / (pt (2)))
def j : I := (c - b)
def radical3 : I := (⟨1175004426185856407425604113957/500000000000000000000000000000, 470001770474342562970241645583/200000000000000000000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck ((pt (2)) * (c + b)) radical3 (1/1000000000000000000000000000000) = true := by decide +kernel
def rad : I := radical3
def radical4 : I := (⟨70405432155993980650680705147/125000000000000000000000000000, 17601358038998495162670176287/31250000000000000000000000000, true⟩ : I)
theorem radical4Bracket :
  sqrtCheck ((((pt (2)) * b) * j) - (((pt (2)) * rad) / (pt (3)))) radical4 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical4
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
def radical5 : I := (⟨706468410142662712958140159679/500000000000000000000000000000, 1412936820285325425916280319359/1000000000000000000000000000000, true⟩ : I)
theorem radical5Bracket :
  sqrtCheck c radical5 (1/1000000000000000000000000000000) = true := by decide +kernel
def noIncrease : I := (((c * c) / (pt (2))) - (((pt (4)) * radical5) / (pt (3))))
theorem unchangedCutoff :
  (pt (0)).ok = true ∧
  noIncrease.ok = true ∧
  (pt (0)).hi < noIncrease.lo ∧
  c.ok = true ∧
  ((pt (2)) / ((pt (9)) * noIncrease)).ok = true ∧
  c.hi < ((pt (2)) / ((pt (9)) * noIncrease)).lo := by decide +kernel
def radical6 : I := (⟨706468410142662712958140159679/500000000000000000000000000000, 1412936820285325425916280319359/1000000000000000000000000000000, true⟩ : I)
theorem radical6Bracket :
  sqrtCheck c radical6 (1/1000000000000000000000000000000) = true := by decide +kernel
theorem derivatives :
  slopeP.ok = true ∧
  (pt (0)).ok = true ∧
  slopeP.hi < (pt (0)).lo ∧
  ((-(pt (1))) - ((slopeP * (((pt (2)) * (c - ((pt (2)) * b))) - ((pt (2)) / ((pt (3)) * rad)))) / ((pt (2)) * t))).ok = true ∧
  ((-(pt (1))) / (pt (10))).ok = true ∧
  ((-(pt (1))) - ((slopeP * (((pt (2)) * (c - ((pt (2)) * b))) - ((pt (2)) / ((pt (3)) * rad)))) / ((pt (2)) * t))).hi < ((-(pt (1))) / (pt (10))).lo ∧
  (pt (1)).ok = true ∧
  ((pt (1)) - ((slopeP * (((pt (2)) * b) - ((pt (2)) / ((pt (3)) * rad)))) / ((pt (2)) * t))).ok = true ∧
  (pt (1)).hi < ((pt (1)) - ((slopeP * (((pt (2)) * b) - ((pt (2)) / ((pt (3)) * rad)))) / ((pt (2)) * t))).lo ∧
  ((((pt (1)) / ((pt (3)) * radical6)) - b) / (c - ((pt (2)) * b))).ok = true ∧
  ((((pt (1)) / ((pt (3)) * radical6)) - b) / (c - ((pt (2)) * b))).hi < (pt (0)).lo := by decide +kernel
theorem sign :
  (pt (0)).ok = true ∧
  residual.ok = true ∧
  (pt (0)).hi < residual.lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms radical4Bracket
#print axioms radical5Bracket
#print axioms unchangedCutoff
#print axioms radical6Bracket
#print axioms derivatives
#print axioms sign
end Contact15High
