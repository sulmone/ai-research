import Bounds
open Ledger Bounds
namespace Contact19Limits
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (⟨7603233035507/3906250000000, 1946427657089793/1000000000000000, true⟩ : I)
def radical0 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical0
def radical1 : I := (⟨1395144314072846013833481264601/1000000000000000000000000000000, 348786078518211593054836243813/250000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck c radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical2 : I := (⟨32642903793470801282967363307/125000000000000000000000000000, 261143230347775693581066880809/1000000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((c * c) - (((pt (8)) * radical1) / (pt (3)))) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def b : I := ((c - radical2) / (pt (2)))
def j : I := (c - b)
def radical3 : I := (⟨1395144314072846013833481264601/1000000000000000000000000000000, 348786078518211593054836243813/250000000000000000000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck c radical3 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical4 : I := (⟨2306660162425957509762725961/3125000000000000000000000000, 738131251976306497929965720473/1000000000000000000000000000000, true⟩ : I)
theorem radical4Bracket :
  sqrtCheck ((((pt (4)) - ((pt (2)) * rt)) * radical3) / (pt (3))) radical4 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical4
def radical5 : I := (⟨1013668298044794949187864210389/1000000000000000000000000000000, 1013668298044795209579842908531/1000000000000000000000000000000, true⟩ : I)
theorem radical5Bracket :
  sqrtCheck ((pt (2)) / c) radical5 (1/1000000000000000000000000000000) = true := by decide +kernel
def k : I := radical5
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
def low : I := (pt (7603233035507/3906250000000))
def radical6 : I := (⟨1395144314072846013833481264601/1000000000000000000000000000000, 348786078518211593054836243813/250000000000000000000000000000, true⟩ : I)
theorem radical6Bracket :
  sqrtCheck c radical6 (1/1000000000000000000000000000000) = true := by decide +kernel
def noIncrease : I := (((c * c) / (pt (2))) - (((pt (4)) * radical6) / (pt (3))))
def v : I := (pt (36893488147419103232))
def ka : I := ((pt (4)) / (((pt (3)) * b) * j))
def speed : I := (((pt (9)) * j) / ((pt (4)) * ka))
def bottom : I := (((pt (3)) * j) / ((pt (2)) * ka))
theorem limitingGuards1 :
  slopeP.ok = true ∧
  (pt (0)).ok = true ∧
  slopeP.hi < (pt (0)).lo ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).ok = true ∧
  (-(pt (47/50))).ok = true ∧
  ((-(pt (1))) - ((slopeP * (c - ((pt (2)) * b))) / t)).hi < (-(pt (47/50))).lo ∧
  noIncrease.ok = true ∧
  (pt (0)).hi < noIncrease.lo ∧
  (upper c).ok = true ∧
  ((pt (2)) / ((pt (9)) * noIncrease)).ok = true ∧
  (upper c).hi < ((pt (2)) / ((pt (9)) * noIncrease)).lo ∧
  (pt (1)).ok = true ∧
  bottom.ok = true ∧
  (pt (1)).hi < bottom.lo ∧
  speed.ok = true ∧
  (pt (1)).hi < speed.lo ∧
  (pt (2)).ok = true ∧
  speed.hi < (pt (2)).lo ∧
  (pt (33)).ok = true ∧
  ((pt (15)) * ((pt (1)) + (((bottom * b) * ka) * ka))).ok = true ∧
  (pt (33)).hi < ((pt (15)) * ((pt (1)) + (((bottom * b) * ka) * ka))).lo ∧
  (((((pt (15)) * ka) * ka) * ka) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * ka) * ka) * ka) / (pt (4))).lo ∧
  (j / (pt (4))).ok = true := by decide +kernel
theorem limitingGuards2 :
  b.ok = true ∧
  (j / (pt (4))).hi < b.lo ∧
  (((pt (3)) * j) / (pt (2))).ok = true ∧
  ((pt (8)) * b).ok = true ∧
  (((pt (3)) * j) / (pt (2))).hi < ((pt (8)) * b).lo ∧
  (((pt (3)) * j) / (pt (4))).ok = true ∧
  (((pt (36)) * ka) / (pt (25))).ok = true ∧
  (((pt (3)) * j) / (pt (4))).hi < (((pt (36)) * ka) / (pt (25))).lo ∧
  j.ok = true ∧
  (((pt (25)) * ka) / (pt (12))).ok = true ∧
  j.hi < (((pt (25)) * ka) / (pt (12))).lo := by decide +kernel
def ratio : I := (pt (7/10))
def shrink : I := (pt (8/25))
def slopeOld : I := (pt (51/100))
def h : I := (((((pt (3)) * k) * t) * t) / (pt (4)))
def rho : I := ((pt (1)) / (((pt (3)) * k) * b))
def width : I := ((b + (rho * ((pt (1)) + ((pt (2)) * h)))) / (((pt (2)) * b) - (k / (pt (3)))))
def xOld : I := (ratio * h)
def nearPoint : I := (((k * width) / (pt (3))) + (((pt (1)) + ((pt (2)) * h)) * rho))
def near : I := (nearPoint + (rho / v))
def farA : I := ((k * slopeOld) / ((pt (3)) * shrink))
def topA : I := (k / ((pt (3)) * ratio))
def far : I := (farA + (rho * ((pt (1)) + (slopeOld * xOld))))
def topJ : I := (topA + rho)
def radical7 : I := (⟨4940519302913/20000000000000, 247025965145651/1000000000000000, true⟩ : I)
theorem radical7Bracket :
  sqrtCheck ((((pt (2)) * shrink) * xOld) / ((pt (3)) * k)) radical7 (1/1000000000000000) = true := by decide +kernel
def radical8 : I := (⟨436684337709103/1000000000000000, 27292771106819/62500000000000, true⟩ : I)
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
  (((pt (255)) * ((pt (1)) - h)) - ((pt (513)) * xOld)).ok = true ∧
  (pt (0)).hi < (((pt (255)) * ((pt (1)) - h)) - ((pt (513)) * xOld)).lo := by decide +kernel
theorem limitingOldGuards2 :
  (((pt (2)) * h) - (((pt (2)) + shrink) * xOld)).ok = true ∧
  (pt (0)).hi < (((pt (2)) * h) - (((pt (2)) + shrink) * xOld)).lo ∧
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
  ((pt (12)) / (pt (10000))).ok = true ∧
  ((((pt (255)) * ((pt (1)) - h)) - ((pt (513)) * xOld)) / (pt (512))).ok = true ∧
  ((pt (12)) / (pt (10000))).hi < ((((pt (255)) * ((pt (1)) - h)) - ((pt (513)) * xOld)) / (pt (512))).lo ∧
  ((pt (15)) / (pt (100))).ok = true ∧
  ((pt (15)) / (pt (100))).hi < (((pt (2)) * h) - (((pt (2)) + shrink) * xOld)).lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms radical4Bracket
#print axioms radical5Bracket
#print axioms radical6Bracket
#print axioms limitingGuards1
#print axioms limitingGuards2
#print axioms radical7Bracket
#print axioms radical8Bracket
#print axioms limitingOldGuards1
#print axioms limitingOldGuards2
#print axioms limitingOldGuards3
end Contact19Limits
