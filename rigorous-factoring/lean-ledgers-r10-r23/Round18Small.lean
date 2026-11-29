import Ledger

open Ledger
namespace Round18Small
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (3893 / 2000)
def b : Q := (337 / 400)
def k : Q := (122 / 125)
def t : Q := (737 / 1000)
def xi : Q := (1 / 100000000)
def scalar : Q := (70710679 / 100000000)
def trials : Q := (70710679 / 100000000)
def m : Q := 262144
def grid : Q := 100000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def v : Q := 1024
def ratio : Q := (16 / 25)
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
    ((cap - nearRaw) : Q) = ((24714184994661 / 407665049600000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((161053806628267723 / 1263022080000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((586767888329 / 3083550000000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((188146041029602271 / 412149365145600000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((138 / 125) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((523 / 2000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((523 / 2000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((3603 / 17000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((3893 / 2000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((138 / 125) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((523 / 2000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((110399999 / 100000000) : Q) := by decide +kernel

def farHi : Q := (117920004498291 / 500000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((5573078095843509 / 50000000000000000) : Q) := by decide +kernel

def topHi : Q := (416910174091449 / 1000000000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((909992523956299348387 / 150000000000000000000000) : Q) := by decide +kernel

def s : Q := 262143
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
    ((cap - privateScreens) : Q) = ((1399335317443119392437 / 53749856821271592960000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((1008151796886602537107429 / 33593660513294745600000000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def splitBatch : Q := 0
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((3893 / 2000) : Q) := by decide +kernel

def ka : Q := (4 / ((3 * b) * j))
def ra : Q := (1 / ((3 * ka) * b))
theorem bankGuards :
    (b : Q) > (ra : Q) ∧
    (((15 * (ka ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def boxWidth1 : Q := ((3 * (((j - ra) * baseCeiling) - ra)) / ka)
def parent1 : Q := (50001611 / 50000000)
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
def parent2 : Q := (100014389 / 100000000)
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
def parent3 : Q := (100053089 / 100000000)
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
def parent4 : Q := (100187209 / 100000000)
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
def parent5 : Q := (100652019 / 100000000)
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
def parent6 : Q := (102262877 / 100000000)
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
def parent7 : Q := (10784551 / 10000000)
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
def parent8 : Q := (63596417 / 50000000)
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
def parent9 : Q := (10165063 / 6250000)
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
def parent10 : Q := (112033041 / 50000000)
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
def parent11 : Q := (8262607 / 2500000)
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
def parent12 : Q := (257470913 / 50000000)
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
def parent13 : Q := (166907539 / 20000000)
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
def parent14 : Q := (138833773 / 10000000)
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
def parent15 : Q := (1173984953 / 50000000)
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
def parent16 : Q := (4010833493 / 100000000)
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
def parent17 : Q := (172306649 / 2500000)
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
def parent18 : Q := (1188525103 / 10000000)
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
def parent19 : Q := (20537162951 / 100000000)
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
def parent20 : Q := (7105862541 / 20000000)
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
def parent21 : Q := (61507912151 / 100000000)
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
def parent22 : Q := 1024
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
def parent23 : Q := v
theorem entryCeiling :
    (parent22 : Q) = (v : Q) := by decide +kernel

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
    ((((((2 * boxWidth23) - (parent23 + parent22)) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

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
  boxRaw23]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 23 ∧
    (charges.filter (fun p => decide (p < cap))).max? = some privateScreens := by decide +kernel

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
#print axioms entryCeiling
#print axioms boxRaw23Price
#print axioms boxGuards23
#print axioms ceilingGrowth
#print axioms roundMaximum
end Round18Small
