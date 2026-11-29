import Ledger

open Ledger
namespace Round11
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (40878769 / 19065000)
def b : Q := (41 / 50)
def k : Q := (31 / 25)
def t : Q := (16 / 25)
def xi : Q := (1 / 10000)
def scalar : Q := (7071 / 10000)
def trials : Q := (442 / 625)
def m : Q := 128
def grid : Q := 1
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def v : Q := (8 / 5)
def ratio : Q := (13 / 20)
def shrink : Q := (29 / 100)
def slope : Q := (51 / 100)
def price : Q := (scalar + trials)
def z : Q := (((3 * k) * (t ^ 2)) / 2)
def h : Q := (z * ((1 / 2) + (1 / (100 * m))))
def x : Q := (ratio * h)
def rho : Q := (1 / ((3 * k) * b))
def width : Q := (131 / 100)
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
    (nearRaw : Q) = (cap : Q) ∧
    ((cap - nearRaw) : Q) = (0 : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((20996071163 / 92147500000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((11160941 / 30980625) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((3125 / 15252) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((25245469 / 19065000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((9612169 / 19065000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((9612169 / 19065000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((147773573 / 324105000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((40878769 / 19065000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((25245469 / 19065000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((9612169 / 19065000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((403897 / 305040) : Q) := by decide +kernel

def farHi : Q := (9824819591219 / 50000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((111751609736417104037 / 552885000000000000000) : Q) := by decide +kernel

def topHi : Q := (364884639303987 / 1000000000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((85271086164720073138771 / 495690000000000000000000) : Q) := by decide +kernel

def s : Q := 127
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
    ((cap - privateScreens) : Q) = ((1022491413979 / 5856768000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((1063907548891 / 5856768000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def sweep : Q := (v * b)
theorem sweepPrice :
    (sweep : Q) < (cap : Q) ∧
    ((cap - sweep) : Q) = ((15865489 / 19065000) : Q) := by decide +kernel

def auxWidth : Q := (161 / 100)
def auxPoint : Q := (((k * auxWidth) / 3) + rho)
def auxJoint : Q := (auxPoint + rho)
def auxRaw : Q := (pad + auxJoint)
theorem auxRawPrice :
    (auxRaw : Q) < (cap : Q) ∧
    ((cap - auxRaw) : Q) = ((9089 / 3177500) : Q) := by decide +kernel

theorem auxiliaryGuards :
    ((((((2 * auxWidth) - v) * b) - auxJoint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * auxWidth) - v) * b) - rho) : Q) > (0 : Q) ∧
    ((auxWidth - v) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((auxWidth * b) * (k ^ 2)))) - 33) / (32 * (k ^ 3))) : Q) > (0 : Q) ∧
    (((auxWidth * b) / k) : Q) > (0 : Q) ∧
    (((((36 * k) / 25) - auxPoint) - xi) : Q) > (0 : Q) ∧
    (((((25 * k) / 12) - auxJoint) - xi) : Q) > (0 : Q) ∧
    ((((15 * ((1 + h) - z)) - (33 * x)) / 32) : Q) > (0 : Q) := by decide +kernel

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
  sweep,
  auxRaw]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 1 ∧
    (charges.filter (fun p => decide (p < cap))).max? = some auxRaw := by decide +kernel

#print axioms fieldGuards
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
#print axioms sweepPrice
#print axioms auxRawPrice
#print axioms auxiliaryGuards
#print axioms roundMaximum
end Round11
