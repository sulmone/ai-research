import Bounds
open Ledger Bounds
namespace Contact13Limits
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (⟨2017895735481803/1000000000000000, 504473933870451/250000000000000, true⟩ : I)
def x : I := (⟨42052789/50000000, 84105579/100000000, true⟩ : I)
def j : I := (((pt (4)) / (((pt (9)) * x) * x)) + (((pt (2)) * x) / (pt (3))))
def b : I := (c - j)
def jp : I := (((pt (2)) / (pt (3))) - ((pt (8)) / ((((pt (9)) * x) * x) * x)))
def jpp : I := ((pt (8)) / (((((pt (3)) * x) * x) * x) * x))
def height : I := ((((pt (2)) * b) * j) - ((x * x) / (pt (2))))
def hp : I := ((((pt (2)) * (b - j)) * jp) - x)
def hpp : I := (((((pt (2)) * (b - j)) * jpp) - (((pt (4)) * jp) * jp)) - (pt (1)))
def y : I := ((((pt (9)) * height) * height) / ((pt (8)) * c))
def yp : I := ((((pt (9)) * height) * hp) / ((pt (4)) * c))
def ypp : I := (((pt (9)) * ((hp * hp) + (height * hpp))) / ((pt (4)) * c))
def d : I := (j / b)
def dp : I := ((c * jp) / (b * b))
def dpp : I := ((c * (jpp + ((((pt (2)) * jp) * jp) / b))) / (b * b))
def a : I := (((((pt (9)) * b) * j) * j) / (pt (2)))
def ap : I := (((((pt (9)) * (((pt (2)) * b) - j)) * j) * jp) / (pt (2)))
def app : I := (((pt (9)) * ((((((pt (2)) * b) - j) * j) * jpp) + (((((pt (2)) * b) - ((pt (4)) * j)) * jp) * jp))) / (pt (2)))
def gy : I := ((((((pt (2)) * y) - (pt (1))) * d) - a) + (pt (1)))
def g : I := (((y - (pt (1))) * ((d * y) - a)) + y)
def gx : I := ((gy * yp) + ((y - (pt (1))) * ((dp * y) - ap)))
def gxx : I := ((((gy * ypp) + ((((pt (2)) * d) * yp) * yp)) + (((pt (2)) * yp) * (((((pt (2)) * y) - (pt (1))) * dp) - ap))) + ((y - (pt (1))) * ((dpp * y) - app)))
def yc : I := ((((pt (9)) * height) * ((((pt (4)) * c) * j) - height)) / (((pt (8)) * c) * c))
def gc : I := ((gy * yc) + ((y - (pt (1))) * ((((-j) * y) / (b * b)) - ((((pt (9)) * j) * j) / (pt (2))))))
def low : I := (pt (2017895735481803/1000000000000000))
def radical0 : I := (⟨282842712474619/200000000000000, 176776695296637/125000000000000, true⟩ : I)
theorem radical0Bracket :
  sqrtCheck (pt (2)) radical0 (1/1000000000000000) = true := by decide +kernel
def rt : I := radical0
def v : I := ((pt (1)) / (y - (pt (1))))
def contraction : I := (a / (((pt (1)) + v) * ((pt (1)) + v)))
def radical1 : I := (⟨12023091207743/10000000000000, 6011545959243/5000000000000, true⟩ : I)
theorem radical1Bracket :
  sqrtCheck (((pt (2)) * y) / c) radical1 (1/1000000000000000) = true := by decide +kernel
def k : I := radical1
def t : I := (x / rt)
theorem contactGuards :
  ((pt (65)) / (pt (100))).ok = true ∧
  (j / (b * v)).ok = true ∧
  ((pt (65)) / (pt (100))).hi < (j / (b * v)).lo ∧
  ((pt (66)) / (pt (100))).ok = true ∧
  (j / (b * v)).hi < ((pt (66)) / (pt (100))).lo ∧
  ((pt (52)) / (pt (100))).ok = true ∧
  contraction.ok = true ∧
  ((pt (52)) / (pt (100))).hi < contraction.lo ∧
  ((pt (53)) / (pt (100))).ok = true ∧
  contraction.hi < ((pt (53)) / (pt (100))).lo ∧
  (pt (1)).ok = true ∧
  v.ok = true ∧
  (pt (1)).hi < v.lo ∧
  (((pt (4)) / (((pt (9)) * ((pt (85)) / (pt (100)))) * ((pt (85)) / (pt (100))))) + (((pt (2)) * ((pt (85)) / (pt (100)))) / (pt (3)))).ok = true ∧
  ((lower c) - ((pt (833)) / (pt (1000)))).ok = true ∧
  (((pt (4)) / (((pt (9)) * ((pt (85)) / (pt (100)))) * ((pt (85)) / (pt (100))))) + (((pt (2)) * ((pt (85)) / (pt (100)))) / (pt (3)))).hi < ((lower c) - ((pt (833)) / (pt (1000)))).lo ∧
  ((upper c) - ((pt (825)) / (pt (1000)))).ok = true ∧
  (((pt (4)) / (((pt (9)) * ((pt (83)) / (pt (100)))) * ((pt (83)) / (pt (100))))) + (((pt (2)) * ((pt (83)) / (pt (100)))) / (pt (3)))).ok = true ∧
  ((upper c) - ((pt (825)) / (pt (1000)))).hi < (((pt (4)) / (((pt (9)) * ((pt (83)) / (pt (100)))) * ((pt (83)) / (pt (100))))) + (((pt (2)) * ((pt (83)) / (pt (100)))) / (pt (3)))).lo ∧
  ((((pt (85)) / (pt (100))) * ((pt (85)) / (pt (100)))) * ((pt (85)) / (pt (100)))).ok = true ∧
  ((pt (4)) / (pt (3))).ok = true ∧
  ((((pt (85)) / (pt (100))) * ((pt (85)) / (pt (100)))) * ((pt (85)) / (pt (100)))).hi < ((pt (4)) / (pt (3))).lo := by decide +kernel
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
def radical2 : I := (⟨190309192901077/1000000000000000, 38061841282783/200000000000000, true⟩ : I)
theorem radical2Bracket :
  sqrtCheck ((((pt (2)) * shrink) * xOld) / ((pt (3)) * k)) radical2 (1/1000000000000000) = true := by decide +kernel
def radical3 : I := (⟨168211151028113/500000000000000, 168211162971887/500000000000000, true⟩ : I)
theorem radical3Bracket :
  sqrtCheck (((pt (2)) * xOld) / ((pt (3)) * k)) radical3 (1/1000000000000000) = true := by decide +kernel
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
  ((b + farA) + (((pt (201)) / (pt (100))) * radical2)).ok = true ∧
  ((b + farA) + (((pt (201)) / (pt (100))) * radical2)).hi < low.lo ∧
  ((b + topA) + (rt * radical3)).ok = true ∧
  ((b + topA) + (rt * radical3)).hi < low.lo ∧
  (b + nearPoint).ok = true ∧
  (b + nearPoint).hi < low.lo ∧
  (b * v).ok = true ∧
  (b * v).hi < low.lo := by decide +kernel
def childRange : I := (⟨1, 287749581073413612674209337177111230039247154182296692193765831284928593867548295000000000000000000000000000000/131927942211505682836028406671803382400673478690158768695221665510244406509462651091919425006679092707613019801, true⟩ : I)
theorem childRangeEndpoints :
  childRange.lo = 1 ∧
  childRange.hi = v.hi := by decide +kernel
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
#print axioms radical0Bracket
#print axioms radical1Bracket
#print axioms contactGuards
#print axioms radical2Bracket
#print axioms radical3Bracket
#print axioms limitingOldGuards1
#print axioms limitingOldGuards2
#print axioms limitingOldGuards3
#print axioms childRangeEndpoints
#print axioms ordinaryGuards
end Contact13Limits
