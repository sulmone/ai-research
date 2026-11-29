import Ledger

open Ledger
namespace Round19Original
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (194643271 / 100000000)
def b : Q := (84263054603 / 100000000000)
def k : Q := (99834919867 / 100000000000)
def t : Q := (36901421597 / 50000000000)
def xi : Q := (1 / 1000000000000)
def scalar : Q := (1767766953 / 2500000000)
def trials : Q := (1767766953 / 2500000000)
def m : Q := 17179869184
def grid : Q := 10000000000000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def v : Q := 17179869184
def ratio : Q := (659973337 / 1000000000)
def shrink : Q := (8 / 25)
def slope : Q := (51 / 100)
def price : Q := (scalar + trials)
def z : Q := (((3 * k) * (t ^ 2)) / 2)
def h : Q := (z * ((1 / 2) + (1 / (100 * m))))
def x : Q := (ratio * h)
def rho : Q := (1 / ((3 * k) * b))
def width : Q := (((b + (rho * ((1 + (2 * h)) + (1 / v)))) + (3 * xi)) / ((2 * b) - (k / 3)))
def nearPoint : Q := (((k * width) / 3) + ((1 + (2 * h)) * rho))
def nearJoint : Q := (nearPoint + (rho / v))
def farPoint : Q := ((k * slope) / (3 * shrink))
def farJoint : Q := (farPoint + (rho * (1 + (slope * x))))
def topPoint : Q := (k / (3 * ratio))
def pad : Q := (b + (2 * xi))
def offset : Q := (b + xi)
def stepSize : Q := (t / m)
def trim : Q := (1 - (1 / (2 * m)))
theorem fieldGuards :
    ((((15 * (1 - h)) - (33 * x)) / 32) : Q) > (0 : Q) ∧
    (((15 - (33 * x)) / 32) : Q) > (0 : Q) ∧
    (((2 * h) - (3 * x)) : Q) > (0 : Q) ∧
    (((15 / 4) - ((1 + (2 * h)) / (k ^ 3))) : Q) > (0 : Q) ∧
    (((1 / 2) - h) : Q) > (0 : Q) ∧
    ((((15 * ((1 + (2 * h)) + ((width * b) * (k ^ 2)))) - 33) / (32 * (k ^ 3))) : Q) > (0 : Q) ∧
    ((((2 * h) / (k ^ 3)) + ((width * b) / k)) : Q) > (0 : Q) ∧
    (((((2 * width) - 1) * b) - (rho * (1 + (slope * x)))) : Q) > (0 : Q) ∧
    (((((36 * k) / 25) - nearPoint) - xi) : Q) > (0 : Q) ∧
    (((((25 * k) / 12) - nearJoint) - xi) : Q) > (0 : Q) ∧
    (((shrink * (width + ((1 + (2 * h)) / ((k * k) * b)))) - slope) : Q) > (0 : Q) ∧
    ((b - (rho / v)) : Q) > (0 : Q) ∧
    ((((((2 * width) - 1) * b) - nearJoint) - (2 * xi)) : Q) > (0 : Q) ∧
    (nearJoint : Q) > ((max farJoint (topPoint + rho)) : Q) ∧
    (nearPoint : Q) > ((max farPoint topPoint) : Q) ∧
    (width : Q) > (1 : Q) ∧
    ((2 * b) : Q) > ((k / 3) : Q) ∧
    (shrink : Q) > (0 : Q) ∧
    (slope : Q) > (shrink : Q) ∧
    ((2 * slope) : Q) > (1 : Q) ∧
    (h : Q) > ((slope * x) : Q) := by decide +kernel

theorem oldMean :
    ((((((2 * width) - 1) * b) - nearJoint) - (2 * xi)) : Q) = (xi : Q) := by decide +kernel

theorem gridGuards :
    (((2 * scalar) * trials) : Q) > (1 : Q) ∧
    ((max h x) : Q) < ((trim * z) : Q) ∧
    ((trim * z) : Q) < (z : Q) ∧
    (z : Q) < ((min (2 * h) 1) : Q) ∧
    (h : Q) > (x : Q) ∧
    (((1 + h) - z) : Q) ≥ ((1 - h) : Q) ∧
    ((((2 * m) - 1) - (m / 2)) : Q) > (0 : Q) := by decide +kernel

def nearRaw : Q := (pad + nearJoint)
theorem nearRawPrice :
    (nearRaw : Q) < (cap : Q) ∧
    ((cap - nearRaw) : Q) = ((5010361361007255212317389421588373511 / 869888945108178895155354570588160000000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((26620240009750537163494466488196110048191626702641513117 / 216785776271232768550064489496576000000000000000000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((4409562044971435586932614115747648919711 / 21687330472538467705777098171628906250000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((1271636851426834723103969628993147112442055463399 / 219898499040589643953103563047887231715901440000000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((110380216397 / 100000000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((13058580897 / 50000000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((13058580897 / 50000000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((71945739179 / 340000000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((194643271 / 100000000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((110380216397 / 100000000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((13058580897 / 50000000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((1103802163969 / 1000000000000) : Q) := by decide +kernel

def farHi : Q := (9593040341657 / 40000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((365515500025193 / 4000000000000000) : Q) := by decide +kernel

def topHi : Q := (5299456154517 / 12500000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((160300078826170399036289 / 30936250171875000000000000000000) : Q) := by decide +kernel

def s : Q := 17179869183
def mass : Q := ((3 * price) * stepSize)
def lastMass : Q := (((2 / 3) - (((stepSize ^ 2) * mass) * (squares s))) / (t ^ 2))
theorem massGuards :
    (1 : Q) ≤ (s : Q) ∧
    (s : Q) < (m : Q) ∧
    (mass : Q) > (0 : Q) ∧
    (lastMass : Q) > (0 : Q) ∧
    (((3 * ((((stepSize ^ 2) * mass) * (squares s)) + ((t ^ 2) * lastMass))) / 2) : Q) = (1 : Q) := by decide +kernel

def privateScreens : Q := ((offset + (lastMass / 3)) + ((price * (s + 1)) * stepSize))
theorem privateScreensPrice :
    (privateScreens : Q) < (cap : Q) ∧
    ((cap - privateScreens) : Q) = ((103823477823015428153423467384554366507255297881166527 / 18085828719299593509733640246400357425479680000000000000000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((2623056186629180598449520681183826252532262713658971303 / 452145717982489837743341006160008935636992000000000000000000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def splitBatch : Q := 0
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((194643271 / 100000000) : Q) := by decide +kernel

def ka : Q := (4 / ((3 * b) * j))
def ra : Q := (1 / ((3 * ka) * b))
theorem bankGuards :
    (b : Q) > (ra : Q) ∧
    (((15 * (ka ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def boxWidth1 : Q := ((3 * (((j - ra) * baseCeiling) - ra)) / ka)
def parent1 : Q := (10000000173403749 / 10000000000000000)
theorem idealStep1 :
    (baseCeiling : Q) < (parent1 : Q) ∧
    (parent1 : Q) = ((min v ((down (grid * (min (boxWidth1 - xi) ((2 * boxWidth1) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint1 : Q := ((((ka * boxWidth1) / 3) + ra) / baseCeiling)
def boxRaw1 : Q := ((pad + boxPoint1) + ra)
theorem boxRaw1Price :
    (boxRaw1 : Q) = (cap : Q) ∧
    ((cap - boxRaw1) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards1 :
    (parent1 : Q) < (boxWidth1 : Q) ∧
    ((boxPoint1 + ra) : Q) = (j : Q) ∧
    (boxWidth1 : Q) < ((2 * baseCeiling) : Q) ∧
    (((8 * b) * baseCeiling) : Q) > ((2 * boxPoint1) : Q) ∧
    ((boxPoint1 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth1 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth1) - parent1) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth2 : Q := ((3 * (((j - ra) * parent1) - ra)) / ka)
def parent2 : Q := (312500024194819 / 312500000000000)
theorem idealStep2 :
    (parent1 : Q) < (parent2 : Q) ∧
    (parent2 : Q) = ((min v ((down (grid * (min (boxWidth2 - xi) ((2 * boxWidth2) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint2 : Q := ((((ka * boxWidth2) / 3) + ra) / parent1)
def boxRaw2 : Q := ((pad + boxPoint2) + ra)
theorem boxRaw2Price :
    (boxRaw2 : Q) = (cap : Q) ∧
    ((cap - boxRaw2) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards2 :
    (parent2 : Q) < (boxWidth2 : Q) ∧
    ((boxPoint2 + ra) : Q) = (j : Q) ∧
    (boxWidth2 : Q) < ((2 * parent1) : Q) ∧
    (((8 * b) * parent1) : Q) > ((2 * boxPoint2) : Q) ∧
    ((boxPoint2 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth2 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth2) - parent2) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth3 : Q := ((3 * (((j - ra) * parent2) - ra)) / ka)
def parent3 : Q := (5000001428032431 / 5000000000000000)
theorem idealStep3 :
    (parent2 : Q) < (parent3 : Q) ∧
    (parent3 : Q) = ((min v ((down (grid * (min (boxWidth3 - xi) ((2 * boxWidth3) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint3 : Q := ((((ka * boxWidth3) / 3) + ra) / parent2)
def boxRaw3 : Q := ((pad + boxPoint3) + ra)
theorem boxRaw3Price :
    (boxRaw3 : Q) = (cap : Q) ∧
    ((cap - boxRaw3) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards3 :
    (parent3 : Q) < (boxWidth3 : Q) ∧
    ((boxPoint3 + ra) : Q) = (j : Q) ∧
    (boxWidth3 : Q) < ((2 * parent2) : Q) ∧
    (((8 * b) * parent2) : Q) > ((2 * boxPoint3) : Q) ∧
    ((boxPoint3 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth3 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth3) - parent3) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth4 : Q := ((3 * (((j - ra) * parent3) - ra)) / ka)
def parent4 : Q := (5000005034722811 / 5000000000000000)
theorem idealStep4 :
    (parent3 : Q) < (parent4 : Q) ∧
    (parent4 : Q) = ((min v ((down (grid * (min (boxWidth4 - xi) ((2 * boxWidth4) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint4 : Q := ((((ka * boxWidth4) / 3) + ra) / parent3)
def boxRaw4 : Q := ((pad + boxPoint4) + ra)
theorem boxRaw4Price :
    (boxRaw4 : Q) = (cap : Q) ∧
    ((cap - boxRaw4) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards4 :
    (parent4 : Q) < (boxWidth4 : Q) ∧
    ((boxPoint4 + ra) : Q) = (j : Q) ∧
    (boxWidth4 : Q) < ((2 * parent3) : Q) ∧
    (((8 * b) * parent3) : Q) > ((2 * boxPoint4) : Q) ∧
    ((boxPoint4 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth4 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth4) - parent4) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth5 : Q := ((3 * (((j - ra) * parent4) - ra)) / ka)
def parent5 : Q := (625002191452941 / 625000000000000)
theorem idealStep5 :
    (parent4 : Q) < (parent5 : Q) ∧
    (parent5 : Q) = ((min v ((down (grid * (min (boxWidth5 - xi) ((2 * boxWidth5) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint5 : Q := ((((ka * boxWidth5) / 3) + ra) / parent4)
def boxRaw5 : Q := ((pad + boxPoint5) + ra)
theorem boxRaw5Price :
    (boxRaw5 : Q) = (cap : Q) ∧
    ((cap - boxRaw5) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards5 :
    (parent5 : Q) < (boxWidth5 : Q) ∧
    ((boxPoint5 + ra) : Q) = (j : Q) ∧
    (boxWidth5 : Q) < ((2 * parent4) : Q) ∧
    (((8 * b) * parent4) : Q) > ((2 * boxPoint5) : Q) ∧
    ((boxPoint5 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth5 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth5) - parent5) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth6 : Q := ((3 * (((j - ra) * parent5) - ra)) / ka)
def parent6 : Q := (10000121664818621 / 10000000000000000)
theorem idealStep6 :
    (parent5 : Q) < (parent6 : Q) ∧
    (parent6 : Q) = ((min v ((down (grid * (min (boxWidth6 - xi) ((2 * boxWidth6) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint6 : Q := ((((ka * boxWidth6) / 3) + ra) / parent5)
def boxRaw6 : Q := ((pad + boxPoint6) + ra)
theorem boxRaw6Price :
    (boxRaw6 : Q) = (cap : Q) ∧
    ((cap - boxRaw6) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards6 :
    (parent6 : Q) < (boxWidth6 : Q) ∧
    ((boxPoint6 + ra) : Q) = (j : Q) ∧
    (boxWidth6 : Q) < ((2 * parent5) : Q) ∧
    (((8 * b) * parent5) : Q) > ((2 * boxPoint6) : Q) ∧
    ((boxPoint6 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth6 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth6) - parent6) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth7 : Q := ((3 * (((j - ra) * parent6) - ra)) / ka)
def parent7 : Q := (10000421732506099 / 10000000000000000)
theorem idealStep7 :
    (parent6 : Q) < (parent7 : Q) ∧
    (parent7 : Q) = ((min v ((down (grid * (min (boxWidth7 - xi) ((2 * boxWidth7) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint7 : Q := ((((ka * boxWidth7) / 3) + ra) / parent6)
def boxRaw7 : Q := ((pad + boxPoint7) + ra)
theorem boxRaw7Price :
    (boxRaw7 : Q) = (cap : Q) ∧
    ((cap - boxRaw7) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards7 :
    (parent7 : Q) < (boxWidth7 : Q) ∧
    ((boxPoint7 + ra) : Q) = (j : Q) ∧
    (boxWidth7 : Q) < ((2 * parent6) : Q) ∧
    (((8 * b) * parent6) : Q) > ((2 * boxPoint7) : Q) ∧
    ((boxPoint7 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth7 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth7) - parent7) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth8 : Q := ((3 * (((j - ra) * parent7) - ra)) / ka)
def parent8 : Q := (5000730721813643 / 5000000000000000)
theorem idealStep8 :
    (parent7 : Q) < (parent8 : Q) ∧
    (parent8 : Q) = ((min v ((down (grid * (min (boxWidth8 - xi) ((2 * boxWidth8) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint8 : Q := ((((ka * boxWidth8) / 3) + ra) / parent7)
def boxRaw8 : Q := ((pad + boxPoint8) + ra)
theorem boxRaw8Price :
    (boxRaw8 : Q) = (cap : Q) ∧
    ((cap - boxRaw8) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards8 :
    (parent8 : Q) < (boxWidth8 : Q) ∧
    ((boxPoint8 + ra) : Q) = (j : Q) ∧
    (boxWidth8 : Q) < ((2 * parent7) : Q) ∧
    (((8 * b) * parent7) : Q) > ((2 * boxPoint8) : Q) ∧
    ((boxPoint8 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth8 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth8) - parent8) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth9 : Q := ((3 * (((j - ra) * parent8) - ra)) / ka)
def parent9 : Q := (10005063961527847 / 10000000000000000)
theorem idealStep9 :
    (parent8 : Q) < (parent9 : Q) ∧
    (parent9 : Q) = ((min v ((down (grid * (min (boxWidth9 - xi) ((2 * boxWidth9) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint9 : Q := ((((ka * boxWidth9) / 3) + ra) / parent8)
def boxRaw9 : Q := ((pad + boxPoint9) + ra)
theorem boxRaw9Price :
    (boxRaw9 : Q) = (cap : Q) ∧
    ((cap - boxRaw9) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards9 :
    (parent9 : Q) < (boxWidth9 : Q) ∧
    ((boxPoint9 + ra) : Q) = (j : Q) ∧
    (boxWidth9 : Q) < ((2 * parent8) : Q) ∧
    (((8 * b) * parent8) : Q) > ((2 * boxPoint9) : Q) ∧
    ((boxPoint9 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth9 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth9) - parent9) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth10 : Q := ((3 * (((j - ra) * parent9) - ra)) / ka)
def parent10 : Q := (2003509280985819 / 2000000000000000)
theorem idealStep10 :
    (parent9 : Q) < (parent10 : Q) ∧
    (parent10 : Q) = ((min v ((down (grid * (min (boxWidth10 - xi) ((2 * boxWidth10) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint10 : Q := ((((ka * boxWidth10) / 3) + ra) / parent9)
def boxRaw10 : Q := ((pad + boxPoint10) + ra)
theorem boxRaw10Price :
    (boxRaw10 : Q) = (cap : Q) ∧
    ((cap - boxRaw10) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards10 :
    (parent10 : Q) < (boxWidth10 : Q) ∧
    ((boxPoint10 + ra) : Q) = (j : Q) ∧
    (boxWidth10 : Q) < ((2 * parent9) : Q) ∧
    (((8 * b) * parent9) : Q) > ((2 * boxPoint10) : Q) ∧
    ((boxPoint10 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth10 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth10) - parent10) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth11 : Q := ((3 * (((j - ra) * parent10) - ra)) / ka)
def parent11 : Q := (2012159419448203 / 2000000000000000)
theorem idealStep11 :
    (parent10 : Q) < (parent11 : Q) ∧
    (parent11 : Q) = ((min v ((down (grid * (min (boxWidth11 - xi) ((2 * boxWidth11) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint11 : Q := ((((ka * boxWidth11) / 3) + ra) / parent10)
def boxRaw11 : Q := ((pad + boxPoint11) + ra)
theorem boxRaw11Price :
    (boxRaw11 : Q) = (cap : Q) ∧
    ((cap - boxRaw11) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards11 :
    (parent11 : Q) < (boxWidth11 : Q) ∧
    ((boxPoint11 + ra) : Q) = (j : Q) ∧
    (boxWidth11 : Q) < ((2 * parent10) : Q) ∧
    (((8 * b) * parent10) : Q) > ((2 * boxPoint11) : Q) ∧
    ((boxPoint11 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth11 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth11) - parent11) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth12 : Q := ((3 * (((j - ra) * parent11) - ra)) / ka)
def parent12 : Q := (10210657371013487 / 10000000000000000)
theorem idealStep12 :
    (parent11 : Q) < (parent12 : Q) ∧
    (parent12 : Q) = ((min v ((down (grid * (min (boxWidth12 - xi) ((2 * boxWidth12) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint12 : Q := ((((ka * boxWidth12) / 3) + ra) / parent11)
def boxRaw12 : Q := ((pad + boxPoint12) + ra)
theorem boxRaw12Price :
    (boxRaw12 : Q) = (cap : Q) ∧
    ((cap - boxRaw12) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards12 :
    (parent12 : Q) < (boxWidth12 : Q) ∧
    ((boxPoint12 + ra) : Q) = (j : Q) ∧
    (boxWidth12 : Q) < ((2 * parent11) : Q) ∧
    (((8 * b) * parent11) : Q) > ((2 * boxPoint12) : Q) ∧
    ((boxPoint12 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth12 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth12) - parent12) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth13 : Q := ((3 * (((j - ra) * parent12) - ra)) / ka)
def parent13 : Q := (10729911525217411 / 10000000000000000)
theorem idealStep13 :
    (parent12 : Q) < (parent13 : Q) ∧
    (parent13 : Q) = ((min v ((down (grid * (min (boxWidth13 - xi) ((2 * boxWidth13) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint13 : Q := ((((ka * boxWidth13) / 3) + ra) / parent12)
def boxRaw13 : Q := ((pad + boxPoint13) + ra)
theorem boxRaw13Price :
    (boxRaw13 : Q) = (cap : Q) ∧
    ((cap - boxRaw13) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards13 :
    (parent13 : Q) < (boxWidth13 : Q) ∧
    ((boxPoint13 + ra) : Q) = (j : Q) ∧
    (boxWidth13 : Q) < ((2 * parent12) : Q) ∧
    (((8 * b) * parent12) : Q) > ((2 * boxPoint13) : Q) ∧
    ((boxPoint13 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth13 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth13) - parent13) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth14 : Q := ((3 * (((j - ra) * parent13) - ra)) / ka)
def parent14 : Q := (12529086649289287 / 10000000000000000)
theorem idealStep14 :
    (parent13 : Q) < (parent14 : Q) ∧
    (parent14 : Q) = ((min v ((down (grid * (min (boxWidth14 - xi) ((2 * boxWidth14) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint14 : Q := ((((ka * boxWidth14) / 3) + ra) / parent13)
def boxRaw14 : Q := ((pad + boxPoint14) + ra)
theorem boxRaw14Price :
    (boxRaw14 : Q) = (cap : Q) ∧
    ((cap - boxRaw14) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards14 :
    (parent14 : Q) < (boxWidth14 : Q) ∧
    ((boxPoint14 + ra) : Q) = (j : Q) ∧
    (boxWidth14 : Q) < ((2 * parent13) : Q) ∧
    (((8 * b) * parent13) : Q) > ((2 * boxPoint14) : Q) ∧
    ((boxPoint14 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth14 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth14) - parent14) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth15 : Q := ((3 * (((j - ra) * parent14) - ra)) / ka)
def parent15 : Q := (15931283822393347 / 10000000000000000)
theorem idealStep15 :
    (parent14 : Q) < (parent15 : Q) ∧
    (parent15 : Q) = ((min v ((down (grid * (min (boxWidth15 - xi) ((2 * boxWidth15) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint15 : Q := ((((ka * boxWidth15) / 3) + ra) / parent14)
def boxRaw15 : Q := ((pad + boxPoint15) + ra)
theorem boxRaw15Price :
    (boxRaw15 : Q) = (cap : Q) ∧
    ((cap - boxRaw15) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards15 :
    (parent15 : Q) < (boxWidth15 : Q) ∧
    ((boxPoint15 + ra) : Q) = (j : Q) ∧
    (boxWidth15 : Q) < ((2 * parent14) : Q) ∧
    (((8 * b) * parent14) : Q) > ((2 * boxPoint15) : Q) ∧
    ((boxPoint15 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth15 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth15) - parent15) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth16 : Q := ((3 * (((j - ra) * parent15) - ra)) / ka)
def parent16 : Q := (2182545767875941 / 1000000000000000)
theorem idealStep16 :
    (parent15 : Q) < (parent16 : Q) ∧
    (parent16 : Q) = ((min v ((down (grid * (min (boxWidth16 - xi) ((2 * boxWidth16) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint16 : Q := ((((ka * boxWidth16) / 3) + ra) / parent15)
def boxRaw16 : Q := ((pad + boxPoint16) + ra)
theorem boxRaw16Price :
    (boxRaw16 : Q) = (cap : Q) ∧
    ((cap - boxRaw16) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards16 :
    (parent16 : Q) < (boxWidth16 : Q) ∧
    ((boxPoint16 + ra) : Q) = (j : Q) ∧
    (boxWidth16 : Q) < ((2 * parent15) : Q) ∧
    (((8 * b) * parent15) : Q) > ((2 * boxPoint16) : Q) ∧
    ((boxPoint16 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth16 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth16) - parent16) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth17 : Q := ((3 * (((j - ra) * parent16) - ra)) / ka)
def parent17 : Q := (6407376781516889 / 2000000000000000)
theorem idealStep17 :
    (parent16 : Q) < (parent17 : Q) ∧
    (parent17 : Q) = ((min v ((down (grid * (min (boxWidth17 - xi) ((2 * boxWidth17) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint17 : Q := ((((ka * boxWidth17) / 3) + ra) / parent16)
def boxRaw17 : Q := ((pad + boxPoint17) + ra)
theorem boxRaw17Price :
    (boxRaw17 : Q) = (cap : Q) ∧
    ((cap - boxRaw17) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards17 :
    (parent17 : Q) < (boxWidth17 : Q) ∧
    ((boxPoint17 + ra) : Q) = (j : Q) ∧
    (boxWidth17 : Q) < ((2 * parent16) : Q) ∧
    (((8 * b) * parent16) : Q) > ((2 * boxPoint17) : Q) ∧
    ((boxPoint17 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth17 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth17) - parent17) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth18 : Q := ((3 * (((j - ra) * parent17) - ra)) / ka)
def parent18 : Q := (49727781422274227 / 10000000000000000)
theorem idealStep18 :
    (parent17 : Q) < (parent18 : Q) ∧
    (parent18 : Q) = ((min v ((down (grid * (min (boxWidth18 - xi) ((2 * boxWidth18) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint18 : Q := ((((ka * boxWidth18) / 3) + ra) / parent17)
def boxRaw18 : Q := ((pad + boxPoint18) + ra)
theorem boxRaw18Price :
    (boxRaw18 : Q) = (cap : Q) ∧
    ((cap - boxRaw18) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards18 :
    (parent18 : Q) < (boxWidth18 : Q) ∧
    ((boxPoint18 + ra) : Q) = (j : Q) ∧
    (boxWidth18 : Q) < ((2 * parent17) : Q) ∧
    (((8 * b) * parent17) : Q) > ((2 * boxPoint18) : Q) ∧
    ((boxPoint18 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth18 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth18) - parent18) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth19 : Q := ((3 * (((j - ra) * parent18) - ra)) / ka)
def parent19 : Q := (40188285553838159 / 5000000000000000)
theorem idealStep19 :
    (parent18 : Q) < (parent19 : Q) ∧
    (parent19 : Q) = ((min v ((down (grid * (min (boxWidth19 - xi) ((2 * boxWidth19) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint19 : Q := ((((ka * boxWidth19) / 3) + ra) / parent18)
def boxRaw19 : Q := ((pad + boxPoint19) + ra)
theorem boxRaw19Price :
    (boxRaw19 : Q) = (cap : Q) ∧
    ((cap - boxRaw19) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards19 :
    (parent19 : Q) < (boxWidth19 : Q) ∧
    ((boxPoint19 + ra) : Q) = (j : Q) ∧
    (boxWidth19 : Q) < ((2 * parent18) : Q) ∧
    (((8 * b) * parent18) : Q) > ((2 * boxPoint19) : Q) ∧
    ((boxPoint19 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth19 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth19) - parent19) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth20 : Q := ((3 * (((j - ra) * parent19) - ra)) / ka)
def parent20 : Q := (133474403391200319 / 10000000000000000)
theorem idealStep20 :
    (parent19 : Q) < (parent20 : Q) ∧
    (parent20 : Q) = ((min v ((down (grid * (min (boxWidth20 - xi) ((2 * boxWidth20) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint20 : Q := ((((ka * boxWidth20) / 3) + ra) / parent19)
def boxRaw20 : Q := ((pad + boxPoint20) + ra)
theorem boxRaw20Price :
    (boxRaw20 : Q) = (cap : Q) ∧
    ((cap - boxRaw20) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards20 :
    (parent20 : Q) < (boxWidth20 : Q) ∧
    ((boxPoint20 + ra) : Q) = (j : Q) ∧
    (boxWidth20 : Q) < ((2 * parent19) : Q) ∧
    (((8 * b) * parent19) : Q) > ((2 * boxPoint20) : Q) ∧
    ((boxPoint20 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth20 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth20) - parent20) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth21 : Q := ((3 * (((j - ra) * parent20) - ra)) / ka)
def parent21 : Q := (28183040758139503 / 1250000000000000)
theorem idealStep21 :
    (parent20 : Q) < (parent21 : Q) ∧
    (parent21 : Q) = ((min v ((down (grid * (min (boxWidth21 - xi) ((2 * boxWidth21) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint21 : Q := ((((ka * boxWidth21) / 3) + ra) / parent20)
def boxRaw21 : Q := ((pad + boxPoint21) + ra)
theorem boxRaw21Price :
    (boxRaw21 : Q) = (cap : Q) ∧
    ((cap - boxRaw21) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards21 :
    (parent21 : Q) < (boxWidth21 : Q) ∧
    ((boxPoint21 + ra) : Q) = (j : Q) ∧
    (boxWidth21 : Q) < ((2 * parent20) : Q) ∧
    (((8 * b) * parent20) : Q) > ((2 * boxPoint21) : Q) ∧
    ((boxPoint21 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth21 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth21) - parent21) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth22 : Q := ((3 * (((j - ra) * parent21) - ra)) / ka)
def parent22 : Q := (96208319464751497 / 2500000000000000)
theorem idealStep22 :
    (parent21 : Q) < (parent22 : Q) ∧
    (parent22 : Q) = ((min v ((down (grid * (min (boxWidth22 - xi) ((2 * boxWidth22) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint22 : Q := ((((ka * boxWidth22) / 3) + ra) / parent21)
def boxRaw22 : Q := ((pad + boxPoint22) + ra)
theorem boxRaw22Price :
    (boxRaw22 : Q) = (cap : Q) ∧
    ((cap - boxRaw22) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards22 :
    (parent22 : Q) < (boxWidth22 : Q) ∧
    ((boxPoint22 + ra) : Q) = (j : Q) ∧
    (boxWidth22 : Q) < ((2 * parent21) : Q) ∧
    (((8 * b) * parent21) : Q) > ((2 * boxPoint22) : Q) ∧
    ((boxPoint22 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth22 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth22) - parent22) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth23 : Q := ((3 * (((j - ra) * parent22) - ra)) / ka)
def parent23 : Q := (660933768625970289 / 10000000000000000)
theorem idealStep23 :
    (parent22 : Q) < (parent23 : Q) ∧
    (parent23 : Q) = ((min v ((down (grid * (min (boxWidth23 - xi) ((2 * boxWidth23) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint23 : Q := ((((ka * boxWidth23) / 3) + ra) / parent22)
def boxRaw23 : Q := ((pad + boxPoint23) + ra)
theorem boxRaw23Price :
    (boxRaw23 : Q) = (cap : Q) ∧
    ((cap - boxRaw23) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards23 :
    (parent23 : Q) < (boxWidth23 : Q) ∧
    ((boxPoint23 + ra) : Q) = (j : Q) ∧
    (boxWidth23 : Q) < ((2 * parent22) : Q) ∧
    (((8 * b) * parent22) : Q) > ((2 * boxPoint23) : Q) ∧
    ((boxPoint23 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth23 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth23) - parent23) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth24 : Q := ((3 * (((j - ra) * parent23) - ra)) / ka)
def parent24 : Q := (1139267096063223177 / 10000000000000000)
theorem idealStep24 :
    (parent23 : Q) < (parent24 : Q) ∧
    (parent24 : Q) = ((min v ((down (grid * (min (boxWidth24 - xi) ((2 * boxWidth24) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint24 : Q := ((((ka * boxWidth24) / 3) + ra) / parent23)
def boxRaw24 : Q := ((pad + boxPoint24) + ra)
theorem boxRaw24Price :
    (boxRaw24 : Q) = (cap : Q) ∧
    ((cap - boxRaw24) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards24 :
    (parent24 : Q) < (boxWidth24 : Q) ∧
    ((boxPoint24 + ra) : Q) = (j : Q) ∧
    (boxWidth24 : Q) < ((2 * parent23) : Q) ∧
    (((8 * b) * parent23) : Q) > ((2 * boxPoint24) : Q) ∧
    ((boxPoint24 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth24 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth24) - parent24) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth25 : Q := ((3 * (((j - ra) * parent24) - ra)) / ka)
def parent25 : Q := (1967960922363986371 / 10000000000000000)
theorem idealStep25 :
    (parent24 : Q) < (parent25 : Q) ∧
    (parent25 : Q) = ((min v ((down (grid * (min (boxWidth25 - xi) ((2 * boxWidth25) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint25 : Q := ((((ka * boxWidth25) / 3) + ra) / parent24)
def boxRaw25 : Q := ((pad + boxPoint25) + ra)
theorem boxRaw25Price :
    (boxRaw25 : Q) = (cap : Q) ∧
    ((cap - boxRaw25) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards25 :
    (parent25 : Q) < (boxWidth25 : Q) ∧
    ((boxPoint25 + ra) : Q) = (j : Q) ∧
    (boxWidth25 : Q) < ((2 * parent24) : Q) ∧
    (((8 * b) * parent24) : Q) > ((2 * boxPoint25) : Q) ∧
    ((boxPoint25 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth25 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth25) - parent25) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth26 : Q := ((3 * (((j - ra) * parent25) - ra)) / ka)
def parent26 : Q := (850910160667938721 / 2500000000000000)
theorem idealStep26 :
    (parent25 : Q) < (parent26 : Q) ∧
    (parent26 : Q) = ((min v ((down (grid * (min (boxWidth26 - xi) ((2 * boxWidth26) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint26 : Q := ((((ka * boxWidth26) / 3) + ra) / parent25)
def boxRaw26 : Q := ((pad + boxPoint26) + ra)
theorem boxRaw26Price :
    (boxRaw26 : Q) = (cap : Q) ∧
    ((cap - boxRaw26) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards26 :
    (parent26 : Q) < (boxWidth26 : Q) ∧
    ((boxPoint26 + ra) : Q) = (j : Q) ∧
    (boxWidth26 : Q) < ((2 * parent25) : Q) ∧
    (((8 * b) * parent25) : Q) > ((2 * boxPoint26) : Q) ∧
    ((boxPoint26 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth26 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth26) - parent26) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth27 : Q := ((3 * (((j - ra) * parent26) - ra)) / ka)
def parent27 : Q := (2945449870565146367 / 5000000000000000)
theorem idealStep27 :
    (parent26 : Q) < (parent27 : Q) ∧
    (parent27 : Q) = ((min v ((down (grid * (min (boxWidth27 - xi) ((2 * boxWidth27) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint27 : Q := ((((ka * boxWidth27) / 3) + ra) / parent26)
def boxRaw27 : Q := ((pad + boxPoint27) + ra)
theorem boxRaw27Price :
    (boxRaw27 : Q) = (cap : Q) ∧
    ((cap - boxRaw27) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards27 :
    (parent27 : Q) < (boxWidth27 : Q) ∧
    ((boxPoint27 + ra) : Q) = (j : Q) ∧
    (boxWidth27 : Q) < ((2 * parent26) : Q) ∧
    (((8 * b) * parent26) : Q) > ((2 * boxPoint27) : Q) ∧
    ((boxPoint27 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth27 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth27) - parent27) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth28 : Q := ((3 * (((j - ra) * parent27) - ra)) / ka)
def parent28 : Q := (10199979081986747503 / 10000000000000000)
theorem idealStep28 :
    (parent27 : Q) < (parent28 : Q) ∧
    (parent28 : Q) = ((min v ((down (grid * (min (boxWidth28 - xi) ((2 * boxWidth28) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint28 : Q := ((((ka * boxWidth28) / 3) + ra) / parent27)
def boxRaw28 : Q := ((pad + boxPoint28) + ra)
theorem boxRaw28Price :
    (boxRaw28 : Q) = (cap : Q) ∧
    ((cap - boxRaw28) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards28 :
    (parent28 : Q) < (boxWidth28 : Q) ∧
    ((boxPoint28 + ra) : Q) = (j : Q) ∧
    (boxWidth28 : Q) < ((2 * parent27) : Q) ∧
    (((8 * b) * parent27) : Q) > ((2 * boxPoint28) : Q) ∧
    ((boxPoint28 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth28 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth28) - parent28) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth29 : Q := ((3 * (((j - ra) * parent28) - ra)) / ka)
def parent29 : Q := (17665290909493336713 / 10000000000000000)
theorem idealStep29 :
    (parent28 : Q) < (parent29 : Q) ∧
    (parent29 : Q) = ((min v ((down (grid * (min (boxWidth29 - xi) ((2 * boxWidth29) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint29 : Q := ((((ka * boxWidth29) / 3) + ra) / parent28)
def boxRaw29 : Q := ((pad + boxPoint29) + ra)
theorem boxRaw29Price :
    (boxRaw29 : Q) = (cap : Q) ∧
    ((cap - boxRaw29) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards29 :
    (parent29 : Q) < (boxWidth29 : Q) ∧
    ((boxPoint29 + ra) : Q) = (j : Q) ∧
    (boxWidth29 : Q) < ((2 * parent28) : Q) ∧
    (((8 * b) * parent28) : Q) > ((2 * boxPoint29) : Q) ∧
    ((boxPoint29 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth29 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth29) - parent29) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth30 : Q := ((3 * (((j - ra) * parent29) - ra)) / ka)
def parent30 : Q := (30598652371070168961 / 10000000000000000)
theorem idealStep30 :
    (parent29 : Q) < (parent30 : Q) ∧
    (parent30 : Q) = ((min v ((down (grid * (min (boxWidth30 - xi) ((2 * boxWidth30) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint30 : Q := ((((ka * boxWidth30) / 3) + ra) / parent29)
def boxRaw30 : Q := ((pad + boxPoint30) + ra)
theorem boxRaw30Price :
    (boxRaw30 : Q) = (cap : Q) ∧
    ((cap - boxRaw30) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards30 :
    (parent30 : Q) < (boxWidth30 : Q) ∧
    ((boxPoint30 + ra) : Q) = (j : Q) ∧
    (boxWidth30 : Q) < ((2 * parent29) : Q) ∧
    (((8 * b) * parent29) : Q) > ((2 * boxPoint30) : Q) ∧
    ((boxPoint30 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth30 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth30) - parent30) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth31 : Q := ((3 * (((j - ra) * parent30) - ra)) / ka)
def parent31 : Q := (53005196472747638111 / 10000000000000000)
theorem idealStep31 :
    (parent30 : Q) < (parent31 : Q) ∧
    (parent31 : Q) = ((min v ((down (grid * (min (boxWidth31 - xi) ((2 * boxWidth31) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint31 : Q := ((((ka * boxWidth31) / 3) + ra) / parent30)
def boxRaw31 : Q := ((pad + boxPoint31) + ra)
theorem boxRaw31Price :
    (boxRaw31 : Q) = (cap : Q) ∧
    ((cap - boxRaw31) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards31 :
    (parent31 : Q) < (boxWidth31 : Q) ∧
    ((boxPoint31 + ra) : Q) = (j : Q) ∧
    (boxWidth31 : Q) < ((2 * parent30) : Q) ∧
    (((8 * b) * parent30) : Q) > ((2 * boxPoint31) : Q) ∧
    ((boxPoint31 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth31 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth31) - parent31) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth32 : Q := ((3 * (((j - ra) * parent31) - ra)) / ka)
def parent32 : Q := (18364731975248906731 / 2000000000000000)
theorem idealStep32 :
    (parent31 : Q) < (parent32 : Q) ∧
    (parent32 : Q) = ((min v ((down (grid * (min (boxWidth32 - xi) ((2 * boxWidth32) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint32 : Q := ((((ka * boxWidth32) / 3) + ra) / parent31)
def boxRaw32 : Q := ((pad + boxPoint32) + ra)
theorem boxRaw32Price :
    (boxRaw32 : Q) = (cap : Q) ∧
    ((cap - boxRaw32) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards32 :
    (parent32 : Q) < (boxWidth32 : Q) ∧
    ((boxPoint32 + ra) : Q) = (j : Q) ∧
    (boxWidth32 : Q) < ((2 * parent31) : Q) ∧
    (((8 * b) * parent31) : Q) > ((2 * boxPoint32) : Q) ∧
    ((boxPoint32 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth32 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth32) - parent32) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth33 : Q := ((3 * (((j - ra) * parent32) - ra)) / ka)
def parent33 : Q := (79537566557090997301 / 5000000000000000)
theorem idealStep33 :
    (parent32 : Q) < (parent33 : Q) ∧
    (parent33 : Q) = ((min v ((down (grid * (min (boxWidth33 - xi) ((2 * boxWidth33) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint33 : Q := ((((ka * boxWidth33) / 3) + ra) / parent32)
def boxRaw33 : Q := ((pad + boxPoint33) + ra)
theorem boxRaw33Price :
    (boxRaw33 : Q) = (cap : Q) ∧
    ((cap - boxRaw33) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards33 :
    (parent33 : Q) < (boxWidth33 : Q) ∧
    ((boxPoint33 + ra) : Q) = (j : Q) ∧
    (boxWidth33 : Q) < ((2 * parent32) : Q) ∧
    (((8 * b) * parent32) : Q) > ((2 * boxPoint33) : Q) ∧
    ((boxPoint33 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth33 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth33) - parent33) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth34 : Q := ((3 * (((j - ra) * parent33) - ra)) / ka)
def parent34 : Q := (55117137299713903983 / 2000000000000000)
theorem idealStep34 :
    (parent33 : Q) < (parent34 : Q) ∧
    (parent34 : Q) = ((min v ((down (grid * (min (boxWidth34 - xi) ((2 * boxWidth34) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint34 : Q := ((((ka * boxWidth34) / 3) + ra) / parent33)
def boxRaw34 : Q := ((pad + boxPoint34) + ra)
theorem boxRaw34Price :
    (boxRaw34 : Q) = (cap : Q) ∧
    ((cap - boxRaw34) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards34 :
    (parent34 : Q) < (boxWidth34 : Q) ∧
    ((boxPoint34 + ra) : Q) = (j : Q) ∧
    (boxWidth34 : Q) < ((2 * parent33) : Q) ∧
    (((8 * b) * parent33) : Q) > ((2 * boxPoint34) : Q) ∧
    ((boxPoint34 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth34 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth34) - parent34) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth35 : Q := ((3 * (((j - ra) * parent34) - ra)) / ka)
def parent35 : Q := (19097426970352637157 / 400000000000000)
theorem idealStep35 :
    (parent34 : Q) < (parent35 : Q) ∧
    (parent35 : Q) = ((min v ((down (grid * (min (boxWidth35 - xi) ((2 * boxWidth35) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint35 : Q := ((((ka * boxWidth35) / 3) + ra) / parent34)
def boxRaw35 : Q := ((pad + boxPoint35) + ra)
theorem boxRaw35Price :
    (boxRaw35 : Q) = (cap : Q) ∧
    ((cap - boxRaw35) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards35 :
    (parent35 : Q) < (boxWidth35 : Q) ∧
    ((boxPoint35 + ra) : Q) = (j : Q) ∧
    (boxWidth35 : Q) < ((2 * parent34) : Q) ∧
    (((8 * b) * parent34) : Q) > ((2 * boxPoint35) : Q) ∧
    ((boxPoint35 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth35 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth35) - parent35) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth36 : Q := ((3 * (((j - ra) * parent35) - ra)) / ka)
def parent36 : Q := (827132902323576492067 / 10000000000000000)
theorem idealStep36 :
    (parent35 : Q) < (parent36 : Q) ∧
    (parent36 : Q) = ((min v ((down (grid * (min (boxWidth36 - xi) ((2 * boxWidth36) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint36 : Q := ((((ka * boxWidth36) / 3) + ra) / parent35)
def boxRaw36 : Q := ((pad + boxPoint36) + ra)
theorem boxRaw36Price :
    (boxRaw36 : Q) = (cap : Q) ∧
    ((cap - boxRaw36) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards36 :
    (parent36 : Q) < (boxWidth36 : Q) ∧
    ((boxPoint36 + ra) : Q) = (j : Q) ∧
    (boxWidth36 : Q) < ((2 * parent35) : Q) ∧
    (((8 * b) * parent35) : Q) > ((2 * boxPoint36) : Q) ∧
    ((boxPoint36 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth36 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth36) - parent36) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth37 : Q := ((3 * (((j - ra) * parent36) - ra)) / ka)
def parent37 : Q := (1432969705551073894549 / 10000000000000000)
theorem idealStep37 :
    (parent36 : Q) < (parent37 : Q) ∧
    (parent37 : Q) = ((min v ((down (grid * (min (boxWidth37 - xi) ((2 * boxWidth37) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint37 : Q := ((((ka * boxWidth37) / 3) + ra) / parent36)
def boxRaw37 : Q := ((pad + boxPoint37) + ra)
theorem boxRaw37Price :
    (boxRaw37 : Q) = (cap : Q) ∧
    ((cap - boxRaw37) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards37 :
    (parent37 : Q) < (boxWidth37 : Q) ∧
    ((boxPoint37 + ra) : Q) = (j : Q) ∧
    (boxWidth37 : Q) < ((2 * parent36) : Q) ∧
    (((8 * b) * parent36) : Q) > ((2 * boxPoint37) : Q) ∧
    ((boxPoint37 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth37 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth37) - parent37) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth38 : Q := ((3 * (((j - ra) * parent37) - ra)) / ka)
def parent38 : Q := (496511665752253666771 / 2000000000000000)
theorem idealStep38 :
    (parent37 : Q) < (parent38 : Q) ∧
    (parent38 : Q) = ((min v ((down (grid * (min (boxWidth38 - xi) ((2 * boxWidth38) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint38 : Q := ((((ka * boxWidth38) / 3) + ra) / parent37)
def boxRaw38 : Q := ((pad + boxPoint38) + ra)
theorem boxRaw38Price :
    (boxRaw38 : Q) = (cap : Q) ∧
    ((cap - boxRaw38) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards38 :
    (parent38 : Q) < (boxWidth38 : Q) ∧
    ((boxPoint38 + ra) : Q) = (j : Q) ∧
    (boxWidth38 : Q) < ((2 * parent37) : Q) ∧
    (((8 * b) * parent37) : Q) > ((2 * boxPoint38) : Q) ∧
    ((boxPoint38 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth38 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth38) - parent38) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth39 : Q := ((3 * (((j - ra) * parent38) - ra)) / ka)
def parent39 : Q := (537616208237424153921 / 1250000000000000)
theorem idealStep39 :
    (parent38 : Q) < (parent39 : Q) ∧
    (parent39 : Q) = ((min v ((down (grid * (min (boxWidth39 - xi) ((2 * boxWidth39) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint39 : Q := ((((ka * boxWidth39) / 3) + ra) / parent38)
def boxRaw39 : Q := ((pad + boxPoint39) + ra)
theorem boxRaw39Price :
    (boxRaw39 : Q) = (cap : Q) ∧
    ((cap - boxRaw39) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards39 :
    (parent39 : Q) < (boxWidth39 : Q) ∧
    ((boxPoint39 + ra) : Q) = (j : Q) ∧
    (boxWidth39 : Q) < ((2 * parent38) : Q) ∧
    (((8 * b) * parent38) : Q) > ((2 * boxPoint39) : Q) ∧
    ((boxPoint39 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth39 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth39) - parent39) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth40 : Q := ((3 * (((j - ra) * parent39) - ra)) / ka)
def parent40 : Q := (1862796764688854647111 / 2500000000000000)
theorem idealStep40 :
    (parent39 : Q) < (parent40 : Q) ∧
    (parent40 : Q) = ((min v ((down (grid * (min (boxWidth40 - xi) ((2 * boxWidth40) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint40 : Q := ((((ka * boxWidth40) / 3) + ra) / parent39)
def boxRaw40 : Q := ((pad + boxPoint40) + ra)
theorem boxRaw40Price :
    (boxRaw40 : Q) = (cap : Q) ∧
    ((cap - boxRaw40) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards40 :
    (parent40 : Q) < (boxWidth40 : Q) ∧
    ((boxPoint40 + ra) : Q) = (j : Q) ∧
    (boxWidth40 : Q) < ((2 * parent39) : Q) ∧
    (((8 * b) * parent39) : Q) > ((2 * boxPoint40) : Q) ∧
    ((boxPoint40 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth40 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth40) - parent40) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth41 : Q := ((3 * (((j - ra) * parent40) - ra)) / ka)
def parent41 : Q := (12908885075962009710147 / 10000000000000000)
theorem idealStep41 :
    (parent40 : Q) < (parent41 : Q) ∧
    (parent41 : Q) = ((min v ((down (grid * (min (boxWidth41 - xi) ((2 * boxWidth41) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint41 : Q := ((((ka * boxWidth41) / 3) + ra) / parent40)
def boxRaw41 : Q := ((pad + boxPoint41) + ra)
theorem boxRaw41Price :
    (boxRaw41 : Q) = (cap : Q) ∧
    ((cap - boxRaw41) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards41 :
    (parent41 : Q) < (boxWidth41 : Q) ∧
    ((boxPoint41 + ra) : Q) = (j : Q) ∧
    (boxWidth41 : Q) < ((2 * parent40) : Q) ∧
    (((8 * b) * parent40) : Q) > ((2 * boxPoint41) : Q) ∧
    ((boxPoint41 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth41 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth41) - parent41) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth42 : Q := ((3 * (((j - ra) * parent41) - ra)) / ka)
def parent42 : Q := (447282678874860813353 / 200000000000000)
theorem idealStep42 :
    (parent41 : Q) < (parent42 : Q) ∧
    (parent42 : Q) = ((min v ((down (grid * (min (boxWidth42 - xi) ((2 * boxWidth42) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint42 : Q := ((((ka * boxWidth42) / 3) + ra) / parent41)
def boxRaw42 : Q := ((pad + boxPoint42) + ra)
theorem boxRaw42Price :
    (boxRaw42 : Q) = (cap : Q) ∧
    ((cap - boxRaw42) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards42 :
    (parent42 : Q) < (boxWidth42 : Q) ∧
    ((boxPoint42 + ra) : Q) = (j : Q) ∧
    (boxWidth42 : Q) < ((2 * parent41) : Q) ∧
    (((8 * b) * parent41) : Q) > ((2 * boxPoint42) : Q) ∧
    ((boxPoint42 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth42 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth42) - parent42) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth43 : Q := ((3 * (((j - ra) * parent42) - ra)) / ka)
def parent43 : Q := (9686245921188493284521 / 2500000000000000)
theorem idealStep43 :
    (parent42 : Q) < (parent43 : Q) ∧
    (parent43 : Q) = ((min v ((down (grid * (min (boxWidth43 - xi) ((2 * boxWidth43) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint43 : Q := ((((ka * boxWidth43) / 3) + ra) / parent42)
def boxRaw43 : Q := ((pad + boxPoint43) + ra)
theorem boxRaw43Price :
    (boxRaw43 : Q) = (cap : Q) ∧
    ((cap - boxRaw43) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards43 :
    (parent43 : Q) < (boxWidth43 : Q) ∧
    ((boxPoint43 + ra) : Q) = (j : Q) ∧
    (boxWidth43 : Q) < ((2 * parent42) : Q) ∧
    (((8 * b) * parent42) : Q) > ((2 * boxPoint43) : Q) ∧
    ((boxPoint43 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth43 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth43) - parent43) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth44 : Q := ((3 * (((j - ra) * parent43) - ra)) / ka)
def parent44 : Q := (33562083358678897615021 / 5000000000000000)
theorem idealStep44 :
    (parent43 : Q) < (parent44 : Q) ∧
    (parent44 : Q) = ((min v ((down (grid * (min (boxWidth44 - xi) ((2 * boxWidth44) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint44 : Q := ((((ka * boxWidth44) / 3) + ra) / parent43)
def boxRaw44 : Q := ((pad + boxPoint44) + ra)
theorem boxRaw44Price :
    (boxRaw44 : Q) = (cap : Q) ∧
    ((cap - boxRaw44) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards44 :
    (parent44 : Q) < (boxWidth44 : Q) ∧
    ((boxPoint44 + ra) : Q) = (j : Q) ∧
    (boxWidth44 : Q) < ((2 * parent43) : Q) ∧
    (((8 * b) * parent43) : Q) > ((2 * boxPoint44) : Q) ∧
    ((boxPoint44 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth44 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth44) - parent44) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth45 : Q := ((3 * (((j - ra) * parent44) - ra)) / ka)
def parent45 : Q := (116289994029825734215687 / 10000000000000000)
theorem idealStep45 :
    (parent44 : Q) < (parent45 : Q) ∧
    (parent45 : Q) = ((min v ((down (grid * (min (boxWidth45 - xi) ((2 * boxWidth45) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint45 : Q := ((((ka * boxWidth45) / 3) + ra) / parent44)
def boxRaw45 : Q := ((pad + boxPoint45) + ra)
theorem boxRaw45Price :
    (boxRaw45 : Q) = (cap : Q) ∧
    ((cap - boxRaw45) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards45 :
    (parent45 : Q) < (boxWidth45 : Q) ∧
    ((boxPoint45 + ra) : Q) = (j : Q) ∧
    (boxWidth45 : Q) < ((2 * parent44) : Q) ∧
    (((8 * b) * parent44) : Q) > ((2 * boxPoint45) : Q) ∧
    ((boxPoint45 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth45 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth45) - parent45) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth46 : Q := ((3 * (((j - ra) * parent45) - ra)) / ka)
def parent46 : Q := (100733935754662598390691 / 5000000000000000)
theorem idealStep46 :
    (parent45 : Q) < (parent46 : Q) ∧
    (parent46 : Q) = ((min v ((down (grid * (min (boxWidth46 - xi) ((2 * boxWidth46) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint46 : Q := ((((ka * boxWidth46) / 3) + ra) / parent45)
def boxRaw46 : Q := ((pad + boxPoint46) + ra)
theorem boxRaw46Price :
    (boxRaw46 : Q) = (cap : Q) ∧
    ((cap - boxRaw46) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards46 :
    (parent46 : Q) < (boxWidth46 : Q) ∧
    ((boxPoint46 + ra) : Q) = (j : Q) ∧
    (boxWidth46 : Q) < ((2 * parent45) : Q) ∧
    (((8 * b) * parent45) : Q) > ((2 * boxPoint46) : Q) ∧
    ((boxPoint46 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth46 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth46) - parent46) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth47 : Q := ((3 * (((j - ra) * parent46) - ra)) / ka)
def parent47 : Q := (349035220794481250907881 / 10000000000000000)
theorem idealStep47 :
    (parent46 : Q) < (parent47 : Q) ∧
    (parent47 : Q) = ((min v ((down (grid * (min (boxWidth47 - xi) ((2 * boxWidth47) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint47 : Q := ((((ka * boxWidth47) / 3) + ra) / parent46)
def boxRaw47 : Q := ((pad + boxPoint47) + ra)
theorem boxRaw47Price :
    (boxRaw47 : Q) = (cap : Q) ∧
    ((cap - boxRaw47) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards47 :
    (parent47 : Q) < (boxWidth47 : Q) ∧
    ((boxPoint47 + ra) : Q) = (j : Q) ∧
    (boxWidth47 : Q) < ((2 * parent46) : Q) ∧
    (((8 * b) * parent46) : Q) > ((2 * boxPoint47) : Q) ∧
    ((boxPoint47 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth47 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth47) - parent47) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth48 : Q := ((3 * (((j - ra) * parent47) - ra)) / ka)
def parent48 : Q := (604689895686894544860841 / 10000000000000000)
theorem idealStep48 :
    (parent47 : Q) < (parent48 : Q) ∧
    (parent48 : Q) = ((min v ((down (grid * (min (boxWidth48 - xi) ((2 * boxWidth48) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint48 : Q := ((((ka * boxWidth48) / 3) + ra) / parent47)
def boxRaw48 : Q := ((pad + boxPoint48) + ra)
theorem boxRaw48Price :
    (boxRaw48 : Q) = (cap : Q) ∧
    ((cap - boxRaw48) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards48 :
    (parent48 : Q) < (boxWidth48 : Q) ∧
    ((boxPoint48 + ra) : Q) = (j : Q) ∧
    (boxWidth48 : Q) < ((2 * parent47) : Q) ∧
    (((8 * b) * parent47) : Q) > ((2 * boxPoint48) : Q) ∧
    ((boxPoint48 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth48 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth48) - parent48) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth49 : Q := ((3 * (((j - ra) * parent48) - ra)) / ka)
def parent49 : Q := (209520328974193514282217 / 2000000000000000)
theorem idealStep49 :
    (parent48 : Q) < (parent49 : Q) ∧
    (parent49 : Q) = ((min v ((down (grid * (min (boxWidth49 - xi) ((2 * boxWidth49) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint49 : Q := ((((ka * boxWidth49) / 3) + ra) / parent48)
def boxRaw49 : Q := ((pad + boxPoint49) + ra)
theorem boxRaw49Price :
    (boxRaw49 : Q) = (cap : Q) ∧
    ((cap - boxRaw49) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards49 :
    (parent49 : Q) < (boxWidth49 : Q) ∧
    ((boxPoint49 + ra) : Q) = (j : Q) ∧
    (boxWidth49 : Q) < ((2 * parent48) : Q) ∧
    (((8 * b) * parent48) : Q) > ((2 * boxPoint49) : Q) ∧
    ((boxPoint49 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth49 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth49) - parent49) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth50 : Q := ((3 * (((j - ra) * parent49) - ra)) / ka)
def parent50 : Q := (907464484458971978429127 / 5000000000000000)
theorem idealStep50 :
    (parent49 : Q) < (parent50 : Q) ∧
    (parent50 : Q) = ((min v ((down (grid * (min (boxWidth50 - xi) ((2 * boxWidth50) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint50 : Q := ((((ka * boxWidth50) / 3) + ra) / parent49)
def boxRaw50 : Q := ((pad + boxPoint50) + ra)
theorem boxRaw50Price :
    (boxRaw50 : Q) = (cap : Q) ∧
    ((cap - boxRaw50) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards50 :
    (parent50 : Q) < (boxWidth50 : Q) ∧
    ((boxPoint50 + ra) : Q) = (j : Q) ∧
    (boxWidth50 : Q) < ((2 * parent49) : Q) ∧
    (((8 * b) * parent49) : Q) > ((2 * boxPoint50) : Q) ∧
    ((boxPoint50 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth50 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth50) - parent50) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth51 : Q := ((3 * (((j - ra) * parent50) - ra)) / ka)
def parent51 : Q := (628858723690622406705301 / 2000000000000000)
theorem idealStep51 :
    (parent50 : Q) < (parent51 : Q) ∧
    (parent51 : Q) = ((min v ((down (grid * (min (boxWidth51 - xi) ((2 * boxWidth51) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint51 : Q := ((((ka * boxWidth51) / 3) + ra) / parent50)
def boxRaw51 : Q := ((pad + boxPoint51) + ra)
theorem boxRaw51Price :
    (boxRaw51 : Q) = (cap : Q) ∧
    ((cap - boxRaw51) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards51 :
    (parent51 : Q) < (boxWidth51 : Q) ∧
    ((boxPoint51 + ra) : Q) = (j : Q) ∧
    (boxWidth51 : Q) < ((2 * parent50) : Q) ∧
    (((8 * b) * parent50) : Q) > ((2 * boxPoint51) : Q) ∧
    ((boxPoint51 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth51 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth51) - parent51) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth52 : Q := ((3 * (((j - ra) * parent51) - ra)) / ka)
def parent52 : Q := (2723683002485829441214359 / 5000000000000000)
theorem idealStep52 :
    (parent51 : Q) < (parent52 : Q) ∧
    (parent52 : Q) = ((min v ((down (grid * (min (boxWidth52 - xi) ((2 * boxWidth52) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint52 : Q := ((((ka * boxWidth52) / 3) + ra) / parent51)
def boxRaw52 : Q := ((pad + boxPoint52) + ra)
theorem boxRaw52Price :
    (boxRaw52 : Q) = (cap : Q) ∧
    ((cap - boxRaw52) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards52 :
    (parent52 : Q) < (boxWidth52 : Q) ∧
    ((boxPoint52 + ra) : Q) = (j : Q) ∧
    (boxWidth52 : Q) < ((2 * parent51) : Q) ∧
    (((8 * b) * parent51) : Q) > ((2 * boxPoint52) : Q) ∧
    ((boxPoint52 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth52 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth52) - parent52) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth53 : Q := ((3 * (((j - ra) * parent52) - ra)) / ka)
def parent53 : Q := (4718674526970441826570903 / 5000000000000000)
theorem idealStep53 :
    (parent52 : Q) < (parent53 : Q) ∧
    (parent53 : Q) = ((min v ((down (grid * (min (boxWidth53 - xi) ((2 * boxWidth53) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint53 : Q := ((((ka * boxWidth53) / 3) + ra) / parent52)
def boxRaw53 : Q := ((pad + boxPoint53) + ra)
theorem boxRaw53Price :
    (boxRaw53 : Q) = (cap : Q) ∧
    ((cap - boxRaw53) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards53 :
    (parent53 : Q) < (boxWidth53 : Q) ∧
    ((boxPoint53 + ra) : Q) = (j : Q) ∧
    (boxWidth53 : Q) < ((2 * parent52) : Q) ∧
    (((8 * b) * parent52) : Q) > ((2 * boxPoint53) : Q) ∧
    ((boxPoint53 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth53 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth53) - parent53) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth54 : Q := ((3 * (((j - ra) * parent53) - ra)) / ka)
def parent54 : Q := (8174919503084123828713041 / 5000000000000000)
theorem idealStep54 :
    (parent53 : Q) < (parent54 : Q) ∧
    (parent54 : Q) = ((min v ((down (grid * (min (boxWidth54 - xi) ((2 * boxWidth54) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint54 : Q := ((((ka * boxWidth54) / 3) + ra) / parent53)
def boxRaw54 : Q := ((pad + boxPoint54) + ra)
theorem boxRaw54Price :
    (boxRaw54 : Q) = (cap : Q) ∧
    ((cap - boxRaw54) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards54 :
    (parent54 : Q) < (boxWidth54 : Q) ∧
    ((boxPoint54 + ra) : Q) = (j : Q) ∧
    (boxWidth54 : Q) < ((2 * parent53) : Q) ∧
    (((8 * b) * parent53) : Q) > ((2 * boxPoint54) : Q) ∧
    ((boxPoint54 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth54 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth54) - parent54) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth55 : Q := ((3 * (((j - ra) * parent54) - ra)) / ka)
def parent55 : Q := (28325458138682717023742091 / 10000000000000000)
theorem idealStep55 :
    (parent54 : Q) < (parent55 : Q) ∧
    (parent55 : Q) = ((min v ((down (grid * (min (boxWidth55 - xi) ((2 * boxWidth55) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint55 : Q := ((((ka * boxWidth55) / 3) + ra) / parent54)
def boxRaw55 : Q := ((pad + boxPoint55) + ra)
theorem boxRaw55Price :
    (boxRaw55 : Q) = (cap : Q) ∧
    ((cap - boxRaw55) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards55 :
    (parent55 : Q) < (boxWidth55 : Q) ∧
    ((boxPoint55 + ra) : Q) = (j : Q) ∧
    (boxWidth55 : Q) < ((2 * parent54) : Q) ∧
    (((8 * b) * parent54) : Q) > ((2 * boxPoint55) : Q) ∧
    ((boxPoint55 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth55 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth55) - parent55) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth56 : Q := ((3 * (((j - ra) * parent55) - ra)) / ka)
def parent56 : Q := (61340938780248213254581 / 12500000000000)
theorem idealStep56 :
    (parent55 : Q) < (parent56 : Q) ∧
    (parent56 : Q) = ((min v ((down (grid * (min (boxWidth56 - xi) ((2 * boxWidth56) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint56 : Q := ((((ka * boxWidth56) / 3) + ra) / parent55)
def boxRaw56 : Q := ((pad + boxPoint56) + ra)
theorem boxRaw56Price :
    (boxRaw56 : Q) = (cap : Q) ∧
    ((cap - boxRaw56) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards56 :
    (parent56 : Q) < (boxWidth56 : Q) ∧
    ((boxPoint56 + ra) : Q) = (j : Q) ∧
    (boxWidth56 : Q) < ((2 * parent55) : Q) ∧
    (((8 * b) * parent55) : Q) > ((2 * boxPoint56) : Q) ∧
    ((boxPoint56 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth56 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth56) - parent56) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth57 : Q := ((3 * (((j - ra) * parent56) - ra)) / ka)
def parent57 : Q := (10627078304490513586212507 / 1250000000000000)
theorem idealStep57 :
    (parent56 : Q) < (parent57 : Q) ∧
    (parent57 : Q) = ((min v ((down (grid * (min (boxWidth57 - xi) ((2 * boxWidth57) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint57 : Q := ((((ka * boxWidth57) / 3) + ra) / parent56)
def boxRaw57 : Q := ((pad + boxPoint57) + ra)
theorem boxRaw57Price :
    (boxRaw57 : Q) = (cap : Q) ∧
    ((cap - boxRaw57) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards57 :
    (parent57 : Q) < (boxWidth57 : Q) ∧
    ((boxPoint57 + ra) : Q) = (j : Q) ∧
    (boxWidth57 : Q) < ((2 * parent56) : Q) ∧
    (((8 * b) * parent56) : Q) > ((2 * boxPoint57) : Q) ∧
    ((boxPoint57 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth57 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth57) - parent57) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth58 : Q := ((3 * (((j - ra) * parent57) - ra)) / ka)
def parent58 : Q := (147287988138037797012541819 / 10000000000000000)
theorem idealStep58 :
    (parent57 : Q) < (parent58 : Q) ∧
    (parent58 : Q) = ((min v ((down (grid * (min (boxWidth58 - xi) ((2 * boxWidth58) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint58 : Q := ((((ka * boxWidth58) / 3) + ra) / parent57)
def boxRaw58 : Q := ((pad + boxPoint58) + ra)
theorem boxRaw58Price :
    (boxRaw58 : Q) = (cap : Q) ∧
    ((cap - boxRaw58) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards58 :
    (parent58 : Q) < (boxWidth58 : Q) ∧
    ((boxPoint58 + ra) : Q) = (j : Q) ∧
    (boxWidth58 : Q) < ((2 * parent57) : Q) ∧
    (((8 * b) * parent57) : Q) > ((2 * boxPoint58) : Q) ∧
    ((boxPoint58 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth58 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth58) - parent58) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth59 : Q := ((3 * (((j - ra) * parent58) - ra)) / ka)
def parent59 : Q := 17179869184
theorem idealStep59 :
    (parent58 : Q) < (parent59 : Q) ∧
    (parent59 : Q) = ((min v ((down (grid * (min (boxWidth59 - xi) ((2 * boxWidth59) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint59 : Q := ((((ka * boxWidth59) / 3) + ra) / parent58)
def boxRaw59 : Q := ((pad + boxPoint59) + ra)
theorem boxRaw59Price :
    (boxRaw59 : Q) = (cap : Q) ∧
    ((cap - boxRaw59) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards59 :
    (parent59 : Q) < (boxWidth59 : Q) ∧
    ((boxPoint59 + ra) : Q) = (j : Q) ∧
    (boxWidth59 : Q) < ((2 * parent58) : Q) ∧
    (((8 * b) * parent58) : Q) > ((2 * boxPoint59) : Q) ∧
    ((boxPoint59 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth59 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth59) - parent59) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth60 : Q := ((3 * (((j - ra) * parent59) - ra)) / ka)
def parent60 : Q := v
theorem entryCeiling :
    (parent59 : Q) = (v : Q) := by decide +kernel

def boxPoint60 : Q := ((((ka * boxWidth60) / 3) + ra) / parent59)
def boxRaw60 : Q := ((pad + boxPoint60) + ra)
theorem boxRaw60Price :
    (boxRaw60 : Q) = (cap : Q) ∧
    ((cap - boxRaw60) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards60 :
    (parent60 : Q) < (boxWidth60 : Q) ∧
    ((boxPoint60 + ra) : Q) = (j : Q) ∧
    (boxWidth60 : Q) < ((2 * parent59) : Q) ∧
    (((8 * b) * parent59) : Q) > ((2 * boxPoint60) : Q) ∧
    ((boxPoint60 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth60 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth60) - (parent60 + parent59)) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

theorem ceilingGrowth :
    (((3 * (j - ra)) / ka) : Q) > (1 : Q) ∧
    ((((boxWidth1 - xi) - 1) * grid) : Q) > (1 : Q) ∧
    (((((2 * boxWidth1) - ((j + (3 * xi)) / b)) - 1) * grid) : Q) > (1 : Q) := by decide +kernel

def charges : List Q := [
  nearRaw,
  farRaw,
  topRaw,
  nearTest,
  trialDivision,
  assembly,
  dependence,
  products,
  shortProbes,
  retainedSigns,
  expandedSigns,
  admissions,
  farTest,
  topTest,
  privateScreens,
  shapeDraws,
  splitBatch,
  boxRaw1,
  boxRaw2,
  boxRaw3,
  boxRaw4,
  boxRaw5,
  boxRaw6,
  boxRaw7,
  boxRaw8,
  boxRaw9,
  boxRaw10,
  boxRaw11,
  boxRaw12,
  boxRaw13,
  boxRaw14,
  boxRaw15,
  boxRaw16,
  boxRaw17,
  boxRaw18,
  boxRaw19,
  boxRaw20,
  boxRaw21,
  boxRaw22,
  boxRaw23,
  boxRaw24,
  boxRaw25,
  boxRaw26,
  boxRaw27,
  boxRaw28,
  boxRaw29,
  boxRaw30,
  boxRaw31,
  boxRaw32,
  boxRaw33,
  boxRaw34,
  boxRaw35,
  boxRaw36,
  boxRaw37,
  boxRaw38,
  boxRaw39,
  boxRaw40,
  boxRaw41,
  boxRaw42,
  boxRaw43,
  boxRaw44,
  boxRaw45,
  boxRaw46,
  boxRaw47,
  boxRaw48,
  boxRaw49,
  boxRaw50,
  boxRaw51,
  boxRaw52,
  boxRaw53,
  boxRaw54,
  boxRaw55,
  boxRaw56,
  boxRaw57,
  boxRaw58,
  boxRaw59,
  boxRaw60]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 60 ∧
    (charges.filter (fun p => decide (p < cap))).max? = some topTest := by decide +kernel

#print axioms fieldGuards
#print axioms oldMean
#print axioms gridGuards
#print axioms nearRawPrice
#print axioms farRawPrice
#print axioms topRawPrice
#print axioms nearTestPrice
#print axioms trialDivisionPrice
#print axioms assemblyPrice
#print axioms dependencePrice
#print axioms productsPrice
#print axioms shortProbesPrice
#print axioms retainedSignsPrice
#print axioms expandedSignsPrice
#print axioms admissionsPrice
#print axioms farBracket
#print axioms farTestPrice
#print axioms topBracket
#print axioms topTestPrice
#print axioms massGuards
#print axioms privateScreensPrice
#print axioms shapeDrawsPrice
#print axioms allOccupiedBands
#print axioms lastBand
#print axioms splitBatchPrice
#print axioms bankGuards
#print axioms idealStep1
#print axioms boxRaw1Price
#print axioms boxGuards1
#print axioms idealStep2
#print axioms boxRaw2Price
#print axioms boxGuards2
#print axioms idealStep3
#print axioms boxRaw3Price
#print axioms boxGuards3
#print axioms idealStep4
#print axioms boxRaw4Price
#print axioms boxGuards4
#print axioms idealStep5
#print axioms boxRaw5Price
#print axioms boxGuards5
#print axioms idealStep6
#print axioms boxRaw6Price
#print axioms boxGuards6
#print axioms idealStep7
#print axioms boxRaw7Price
#print axioms boxGuards7
#print axioms idealStep8
#print axioms boxRaw8Price
#print axioms boxGuards8
#print axioms idealStep9
#print axioms boxRaw9Price
#print axioms boxGuards9
#print axioms idealStep10
#print axioms boxRaw10Price
#print axioms boxGuards10
#print axioms idealStep11
#print axioms boxRaw11Price
#print axioms boxGuards11
#print axioms idealStep12
#print axioms boxRaw12Price
#print axioms boxGuards12
#print axioms idealStep13
#print axioms boxRaw13Price
#print axioms boxGuards13
#print axioms idealStep14
#print axioms boxRaw14Price
#print axioms boxGuards14
#print axioms idealStep15
#print axioms boxRaw15Price
#print axioms boxGuards15
#print axioms idealStep16
#print axioms boxRaw16Price
#print axioms boxGuards16
#print axioms idealStep17
#print axioms boxRaw17Price
#print axioms boxGuards17
#print axioms idealStep18
#print axioms boxRaw18Price
#print axioms boxGuards18
#print axioms idealStep19
#print axioms boxRaw19Price
#print axioms boxGuards19
#print axioms idealStep20
#print axioms boxRaw20Price
#print axioms boxGuards20
#print axioms idealStep21
#print axioms boxRaw21Price
#print axioms boxGuards21
#print axioms idealStep22
#print axioms boxRaw22Price
#print axioms boxGuards22
#print axioms idealStep23
#print axioms boxRaw23Price
#print axioms boxGuards23
#print axioms idealStep24
#print axioms boxRaw24Price
#print axioms boxGuards24
#print axioms idealStep25
#print axioms boxRaw25Price
#print axioms boxGuards25
#print axioms idealStep26
#print axioms boxRaw26Price
#print axioms boxGuards26
#print axioms idealStep27
#print axioms boxRaw27Price
#print axioms boxGuards27
#print axioms idealStep28
#print axioms boxRaw28Price
#print axioms boxGuards28
#print axioms idealStep29
#print axioms boxRaw29Price
#print axioms boxGuards29
#print axioms idealStep30
#print axioms boxRaw30Price
#print axioms boxGuards30
#print axioms idealStep31
#print axioms boxRaw31Price
#print axioms boxGuards31
#print axioms idealStep32
#print axioms boxRaw32Price
#print axioms boxGuards32
#print axioms idealStep33
#print axioms boxRaw33Price
#print axioms boxGuards33
#print axioms idealStep34
#print axioms boxRaw34Price
#print axioms boxGuards34
#print axioms idealStep35
#print axioms boxRaw35Price
#print axioms boxGuards35
#print axioms idealStep36
#print axioms boxRaw36Price
#print axioms boxGuards36
#print axioms idealStep37
#print axioms boxRaw37Price
#print axioms boxGuards37
#print axioms idealStep38
#print axioms boxRaw38Price
#print axioms boxGuards38
#print axioms idealStep39
#print axioms boxRaw39Price
#print axioms boxGuards39
#print axioms idealStep40
#print axioms boxRaw40Price
#print axioms boxGuards40
#print axioms idealStep41
#print axioms boxRaw41Price
#print axioms boxGuards41
#print axioms idealStep42
#print axioms boxRaw42Price
#print axioms boxGuards42
#print axioms idealStep43
#print axioms boxRaw43Price
#print axioms boxGuards43
#print axioms idealStep44
#print axioms boxRaw44Price
#print axioms boxGuards44
#print axioms idealStep45
#print axioms boxRaw45Price
#print axioms boxGuards45
#print axioms idealStep46
#print axioms boxRaw46Price
#print axioms boxGuards46
#print axioms idealStep47
#print axioms boxRaw47Price
#print axioms boxGuards47
#print axioms idealStep48
#print axioms boxRaw48Price
#print axioms boxGuards48
#print axioms idealStep49
#print axioms boxRaw49Price
#print axioms boxGuards49
#print axioms idealStep50
#print axioms boxRaw50Price
#print axioms boxGuards50
#print axioms idealStep51
#print axioms boxRaw51Price
#print axioms boxGuards51
#print axioms idealStep52
#print axioms boxRaw52Price
#print axioms boxGuards52
#print axioms idealStep53
#print axioms boxRaw53Price
#print axioms boxGuards53
#print axioms idealStep54
#print axioms boxRaw54Price
#print axioms boxGuards54
#print axioms idealStep55
#print axioms boxRaw55Price
#print axioms boxGuards55
#print axioms idealStep56
#print axioms boxRaw56Price
#print axioms boxGuards56
#print axioms idealStep57
#print axioms boxRaw57Price
#print axioms boxGuards57
#print axioms idealStep58
#print axioms boxRaw58Price
#print axioms boxGuards58
#print axioms idealStep59
#print axioms boxRaw59Price
#print axioms boxGuards59
#print axioms entryCeiling
#print axioms boxRaw60Price
#print axioms boxGuards60
#print axioms ceilingGrowth
#print axioms roundMaximum
end Round19Original
