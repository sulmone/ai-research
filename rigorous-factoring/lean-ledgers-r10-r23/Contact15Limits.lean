import Bounds
open Ledger Bounds
namespace Contact15Limits
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (⟨399278091623601/200000000000000, 998195229059003/500000000000000, true⟩ : I)
def radical0 : I := (⟨1414213562373095048801688724209/1000000000000000000000000000000, 141421356237309504880168872421/100000000000000000000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000000000000000000) = true := by decide +kernel
def rt : I := radical0
def radical1 : I := (⟨353234205071331268010853946327/250000000000000000000000000000, 1412936820285325425916280319359/1000000000000000000000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck c radical1 (1/1000000000000000000000000000000) = true := by decide +kernel
def radical2 : I := (⟨23331488406429950346982218807/50000000000000000000000000000, 233314884064302148201376780161/500000000000000000000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((c * c) - (((pt (8)) * radical1) / (pt (3)))) radical2 (1/1000000000000000000000000000000) = true := by decide +kernel
def b : I := ((c - radical2) / (pt (2)))
def j : I := (c - b)
def radical3 : I := (⟨2350008852371711961419257806569/1000000000000000000000000000000, 2350008852371713725128169119427/1000000000000000000000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck ((pt (2)) * (c + b)) radical3 (1/1000000000000000000000000000000) = true := by decide +kernel
def rad : I := radical3
def radical4 : I := (⟨563243457247944844894245632671/1000000000000000000000000000000, 281621728623979196511948751183/500000000000000000000000000000, true⟩ : I)
theorem radical4Bracket :
  sqrtCheck ((((pt (2)) * b) * j) - (((pt (2)) * rad) / (pt (3)))) radical4 (1/1000000000000000000000000000000) = true := by decide +kernel
def t : I := radical4
def privateCost : I := (((pt (2)) / (((pt (9)) * t) * t)) + ((((pt (2)) * rt) * t) / (pt (3))))
def slopeP : I := (((-(pt (4))) / ((((pt (9)) * t) * t) * t)) + (((pt (2)) * rt) / (pt (3))))
def residual : I := (j - privateCost)
def radical5 : I := (⟨353234205071331268010853946327/250000000000000000000000000000, 1412936820285325425916280319359/1000000000000000000000000000000, true⟩ : I)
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
def radical6 : I := (⟨353234205071331268010853946327/250000000000000000000000000000, 1412936820285325425916280319359/1000000000000000000000000000000, true⟩ : I)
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
def low : I := (pt (399278091623601/200000000000000))
def v : I := (c / b)
def radical7 : I := (⟨73570554635735619867405462873/62500000000000000000000000000, 1177128874171770964656262323027/1000000000000000000000000000000, true⟩ : I)
theorem radical7Bracket :
  sqrtCheck (((pt (2)) * ((pt (1)) + ((pt (1)) / v))) / c) radical7 (1/1000000000000000000000000000000) = true := by decide +kernel
def k : I := radical7
def goal : I := (pt (8/5))
def stop : I := (pt (161/100))
def reverseStep : I := (((((((pt (9)) * b) * j) * j) * goal) / ((pt (2)) * ((pt (1)) + goal))) - (j / b))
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
def radical8 : I := (⟨90118953159671/500000000000000, 180237906319347/1000000000000000, true⟩ : I)
theorem radical8Bracket :
  sqrtCheck ((((pt (2)) * shrink) * xOld) / ((pt (3)) * k)) radical8 (1/1000000000000000) = true := by decide +kernel
def radical9 : I := (⟨318618614463181/1000000000000000, 31861861446319/100000000000000, true⟩ : I)
theorem radical9Bracket :
  sqrtCheck (((pt (2)) * xOld) / ((pt (3)) * k)) radical9 (1/1000000000000000) = true := by decide +kernel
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
  ((b + farA) + (((pt (201)) / (pt (100))) * radical8)).ok = true ∧
  ((b + farA) + (((pt (201)) / (pt (100))) * radical8)).hi < low.lo ∧
  ((b + topA) + (rt * radical9)).ok = true ∧
  ((b + topA) + (rt * radical9)).hi < low.lo ∧
  (b + nearPoint).ok = true ∧
  (b + nearPoint).hi < low.lo := by decide +kernel
def childRange : I := (⟨1, 161/100, true⟩ : I)
theorem childRangeEndpoints :
  childRange.lo = 1 ∧
  childRange.hi = stop.hi := by decide +kernel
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
theorem initialChain :
  stop.ok = true ∧
  (j / b).ok = true ∧
  stop.hi < (j / b).lo ∧
  goal.ok = true ∧
  reverseStep.ok = true ∧
  goal.hi < reverseStep.lo ∧
  reverseStep.hi < stop.lo ∧
  v.ok = true ∧
  stop.hi < v.lo ∧
  (pt (29/10)).ok = true ∧
  v.hi < (pt (29/10)).lo := by decide +kernel
def kb : I := (pt (21/20))
def pEntry : I := ((((kb * (pt (29/10))) / (pt (3))) + ((pt (1)) / (((pt (3)) * kb) * b))) / (pt (3/2)))
def jEntry : I := (pEntry + ((pt (1)) / ((((pt (3)) * kb) * b) * goal)))
theorem EntryGuards :
  ((pt (1)) / ((((pt (3)) * kb) * b) * goal)).ok = true ∧
  b.ok = true ∧
  ((pt (1)) / ((((pt (3)) * kb) * b) * goal)).hi < b.lo ∧
  (pt (1)).ok = true ∧
  (((((pt (15)) * kb) * kb) * kb) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kb) * kb) * kb) / (pt (4))).lo ∧
  jEntry.ok = true ∧
  j.ok = true ∧
  jEntry.hi < j.lo ∧
  ((pt (6)) / (pt (1000))).ok = true ∧
  (((((pt (2)) * (pt (29/10))) - (v + (pt (3/2)))) * b) - jEntry).ok = true ∧
  ((pt (6)) / (pt (1000))).hi < (((((pt (2)) * (pt (29/10))) - (v + (pt (3/2)))) * b) - jEntry).lo ∧
  (pt (33)).ok = true ∧
  ((pt (15)) * ((pt (1)) + ((((pt (29/10)) * b) * kb) * kb))).ok = true ∧
  (pt (33)).hi < ((pt (15)) * ((pt (1)) + ((((pt (29/10)) * b) * kb) * kb))).lo ∧
  pEntry.ok = true ∧
  (((pt (36)) * kb) / (pt (25))).ok = true ∧
  pEntry.hi < (((pt (36)) * kb) / (pt (25))).lo ∧
  (((pt (25)) * kb) / (pt (12))).ok = true ∧
  jEntry.hi < (((pt (25)) * kb) / (pt (12))).lo := by decide +kernel
def pCleanup : I := ((((kb * (pt (31/20))) / (pt (3))) + ((pt (1)) / (((pt (3)) * kb) * b))) / (pt (1)))
def jCleanup : I := (pCleanup + ((pt (1)) / ((((pt (3)) * kb) * b) * goal)))
theorem CleanupGuards :
  ((pt (1)) / ((((pt (3)) * kb) * b) * goal)).ok = true ∧
  b.ok = true ∧
  ((pt (1)) / ((((pt (3)) * kb) * b) * goal)).hi < b.lo ∧
  (pt (1)).ok = true ∧
  (((((pt (15)) * kb) * kb) * kb) / (pt (4))).ok = true ∧
  (pt (1)).hi < (((((pt (15)) * kb) * kb) * kb) / (pt (4))).lo ∧
  jCleanup.ok = true ∧
  j.ok = true ∧
  jCleanup.hi < j.lo ∧
  ((pt (6)) / (pt (1000))).ok = true ∧
  (((((pt (2)) * (pt (31/20))) - (pt (3/2))) * b) - jCleanup).ok = true ∧
  ((pt (6)) / (pt (1000))).hi < (((((pt (2)) * (pt (31/20))) - (pt (3/2))) * b) - jCleanup).lo ∧
  (pt (33)).ok = true ∧
  ((pt (15)) * ((pt (1)) + ((((pt (31/20)) * b) * kb) * kb))).ok = true ∧
  (pt (33)).hi < ((pt (15)) * ((pt (1)) + ((((pt (31/20)) * b) * kb) * kb))).lo ∧
  pCleanup.ok = true ∧
  (((pt (36)) * kb) / (pt (25))).ok = true ∧
  pCleanup.hi < (((pt (36)) * kb) / (pt (25))).lo ∧
  (((pt (25)) * kb) / (pt (12))).ok = true ∧
  jCleanup.hi < (((pt (25)) * kb) / (pt (12))).lo := by decide +kernel
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms radical4Bracket
#print axioms radical5Bracket
#print axioms unchangedCutoff
#print axioms radical6Bracket
#print axioms derivatives
#print axioms radical7Bracket
#print axioms radical8Bracket
#print axioms radical9Bracket
#print axioms limitingOldGuards1
#print axioms limitingOldGuards2
#print axioms limitingOldGuards3
#print axioms childRangeEndpoints
#print axioms ordinaryGuards
#print axioms initialChain
#print axioms EntryGuards
#print axioms CleanupGuards
end Contact15Limits
