import Bounds
open Ledger Bounds
namespace Exclusion16
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (pt (391/200))
def b : I := (pt (103/125))
def v : I := (pt (117/20))
def j : I := (c - b)
def size : I := ((((pt (9)) * b) * j) * j)
def z : I := ((pt (1)) / (((pt (11)) / (pt (5))) + ((pt (1)) / v)))
def radical0 : I := (⟨1069857007779084977479668278211/500000000000000000000000000000, 2139714015558169954959336556423/1000000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (((pt (2)) * c) * ((pt (1)) + ((pt (1)) / v))) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical1 : I := (⟨661371294832098603300877119287/1000000000000000000000000000000, 82671411854012325412609639911/125000000000000000000000000000, true⟩ : I)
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
def radical3 : I := (⟨1398213145410956290512887048879/1000000000000000000000000000000, 17477664317636953631411088111/12500000000000000000000000000, true⟩ : I)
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
  ((-(pt (1))) / (pt (2000))).ok = true ∧
  residual.hi < ((-(pt (1))) / (pt (2000))).lo ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).ok = true ∧
  ((-(pt (7))) / (pt (10))).ok = true ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).hi < ((-(pt (7))) / (pt (10))).lo := by decide +kernel
def polA : I := ((size * size) - size)
def polB : I := (((-size) * size) * ((pt (1)) + ((pt (2)) / v)))
def polE : I := (((size * size) * ((pt (1)) + ((pt (1)) / v))) / v)
def derivFloor : I := (((pt (2)) * polA) + (((pt (3)) * polB) * z))
def parentAtEnd : I := ((z * z) * (polA + (z * (polB + (z * polE)))))
theorem auditEndpoint :
  (pt (0)).ok = true ∧
  derivFloor.ok = true ∧
  (pt (0)).hi < derivFloor.lo ∧
  polB.ok = true ∧
  polB.hi < (pt (0)).lo ∧
  polE.ok = true ∧
  (pt (0)).hi < polE.lo ∧
  parentAtEnd.ok = true ∧
  (pt (5831/1000)).ok = true ∧
  parentAtEnd.hi < (pt (5831/1000)).lo ∧
  v.ok = true ∧
  (pt (5831/1000)).hi < v.lo := by decide +kernel
def worst : I := (pt (3542102942025912516123106033159101/606353353172746240000000000000000))
theorem meshMaximum :
  worst.ok = true ∧
  (pt (2921/500)).ok = true ∧
  worst.hi < (pt (2921/500)).lo ∧
  v.ok = true ∧
  (pt (2921/500)).hi < v.lo := by decide +kernel
theorem meshDomain :
  z.lo = 585/1387 ∧
  z.hi = z.lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms unchangedCutoff
#print axioms baseTests
#print axioms auditEndpoint
#print axioms meshMaximum
#print axioms meshDomain
end Exclusion16
