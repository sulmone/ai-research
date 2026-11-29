import Bounds
open Ledger Bounds
namespace Exclusion18
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (pt (38928553/20000000))
def radical0 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical0
def radical1 : I := (⟨27902886230639295641417079689/20000000000000000000000000000, 1395144311531964782070853984451/1000000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck c radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical2 : I := (⟨261143190477210059067581405541/1000000000000000000000000000000, 261143190477210059067581405547/1000000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((c * c) - (((pt (8)) * radical1) / (pt (3)))) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def b : I := ((c - radical2) / (pt (2)))
def j : I := (c - b)
def radical3 : I := (⟨27902886230639295641417079689/20000000000000000000000000000, 1395144311531964782070853984451/1000000000000000000000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck c radical3 (1/1000000000000000000000000000000) = true := by decide +kernel
def noIncrease : I := (((c * c) / (pt (2))) - (((pt (4)) * radical3) / (pt (3))))
def radical4 : I := (⟨1973032006836179026307392966833/1000000000000000000000000000000, 986516003418089513153696483417/500000000000000000000000000000, true⟩ : I)
theorem radical4Bracket :
  sqrtCheck ((pt (2)) * c) radical4 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical5 : I := (⟨369065625652076168766980809717/500000000000000000000000000000, 738131251304152337533961619443/1000000000000000000000000000000, true⟩ : I)
theorem radical5Bracket :
  sqrtCheck ((((pt (2)) * b) * j) - (((pt (2)) * radical4) / (pt (3)))) radical5 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical5
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
theorem noFeasibleHeight :
  (pt (0)).ok = true ∧
  noIncrease.ok = true ∧
  (pt (0)).hi < noIncrease.lo ∧
  c.ok = true ∧
  ((pt (2)) / ((pt (9)) * noIncrease)).ok = true ∧
  c.hi < ((pt (2)) / ((pt (9)) * noIncrease)).lo ∧
  slopeP.ok = true ∧
  slopeP.hi < (pt (0)).lo ∧
  residual.ok = true ∧
  ((-(pt (2))) / (pt (100000000))).ok = true ∧
  residual.hi < ((-(pt (2))) / (pt (100000000))).lo ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).ok = true ∧
  ((-(pt (94))) / (pt (100))).ok = true ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).hi < ((-(pt (94))) / (pt (100))).lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms radical4Bracket
#print axioms radical5Bracket
#print axioms noFeasibleHeight
end Exclusion18
