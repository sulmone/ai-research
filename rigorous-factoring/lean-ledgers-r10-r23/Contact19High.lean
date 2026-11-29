import Bounds
open Ledger Bounds
namespace Contact19High
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (pt (1946427657089793/1000000000000000))
def radical0 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical0
def radical1 : I := (⟨1395144314072846372219344975251/1000000000000000000000000000000, 348786078518211593054836243813/250000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck c radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical2 : I := (⟨261143230347773863750679761451/1000000000000000000000000000000, 261143230347773863750679761457/1000000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((c * c) - (((pt (8)) * radical1) / (pt (3)))) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def b : I := ((c - radical2) / (pt (2)))
def j : I := (c - b)
def radical3 : I := (⟨1395144314072846372219344975251/1000000000000000000000000000000, 348786078518211593054836243813/250000000000000000000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck c radical3 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical4 : I := (⟨92266406497038312241245715059/125000000000000000000000000000, 738131251976306497929965720473/1000000000000000000000000000000, true⟩ : I)
theorem radical4Bracket :
  sqrtCheck ((((pt (4)) - ((pt (2)) * rt)) * radical3) / (pt (3))) radical4 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical4
def radical5 : I := (⟨1013668298044794949187864210389/1000000000000000000000000000000, 101366829804479494918786421039/100000000000000000000000000000, true⟩ : I)
theorem radical5Bracket :
  sqrtCheck ((pt (2)) / c) radical5 (1/1000000000000000000000000000000) = true := by decide +kernel
def k : I := radical5
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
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
#print axioms sign
end Contact19High
