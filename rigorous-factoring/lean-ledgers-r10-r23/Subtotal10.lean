import Ledger

open Ledger
namespace Subtotal10
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def k : Q := (31 / 25)
def b : Q := (41 / 50)
def xi : Q := (1 / 10000)
def t : Q := (16 / 25)
def price : Q := (14143 / 10000)
def ratio : Q := (13 / 20)
def shrink : Q := (29 / 100)
def slope : Q := (51 / 100)
def m : Q := 128
def cap : Q := (56275187 / 28520000)
def rho : Q := (1 / ((3 * k) * b))
def width : Q := (((b + (2 * rho)) + (3 * xi)) / ((2 * b) - (k / 3)))
def a : Q := (((k * width) / 3) + rho)
def h : Q := ((((((1 / 2) + (1 / (100 * m))) * 3) * k) * (t ^ 2)) / 2)
def x : Q := (ratio * h)
def pad : Q := (b + (2 * xi))
def offset : Q := (b + xi)
def privatePart : Q := ((2 / (9 * (t ^ 2))) + ((price * t) * (((2 / 3) + (1 / (2 * m))) - (1 / (6 * (m ^ 2))))))
def farRoot : Q := (9824819591219 / 50000000000000)
theorem farRootBracket :
    (0 : Q) ≤ ((farRoot - (1 / (10 ^ 15))) : Q) ∧
    (((farRoot - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farRoot ^ 2) : Q) := by decide +kernel

def topRoot : Q := (364884639303987 / 1000000000000000)
theorem topRootBracket :
    (0 : Q) ≤ ((topRoot - (1 / (10 ^ 15))) : Q) ∧
    (((topRoot - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topRoot ^ 2) : Q) := by decide +kernel

def nearRaw : Q := ((pad + a) + rho)
theorem nearRawPrice :
    (nearRaw : Q) = (cap : Q) ∧
    ((cap - nearRaw) : Q) = (0 : Q) := by decide +kernel

def farRaw : Q := ((pad + ((k * slope) / (3 * shrink))) + (rho * (1 + (slope * x))))
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((723017901119 / 12716355000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + (k / (3 * ratio))) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((2876971239 / 15201160000) : Q) := by decide +kernel

def nearTest : Q := (pad + a)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((1250 / 3813) : Q) := by decide +kernel

def farTest : Q := ((pad + ((k * slope) / (3 * shrink))) + ((201 / 100) * farRoot))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((3218269142785312137 / 103385000000000000000) : Q) := by decide +kernel

def topTest : Q := ((pad + (k / (3 * ratio))) + (price * topRoot))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((286271293623455663213 / 278070000000000000000000) : Q) := by decide +kernel

def trial : Q := b
theorem trialPrice :
    (trial : Q) < (cap : Q) ∧
    ((cap - trial) : Q) = ((32888787 / 28520000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((9502387 / 28520000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((9502387 / 28520000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((138154179 / 484840000) : Q) := by decide +kernel

def screens : Q := (offset + privatePart)
theorem screensPrice :
    (screens : Q) < (cap : Q) ∧
    ((cap - screens) : Q) = ((11786232037 / 3285504000000) : Q) := by decide +kernel

def draws : Q := (screens - ((price * t) / m))
theorem drawsPrice :
    (draws : Q) < (cap : Q) ∧
    ((cap - draws) : Q) = ((35019673573 / 3285504000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((6577187 / 5704000) : Q) := by decide +kernel

def probes : Q := 0
theorem probesPrice :
    (probes : Q) < (cap : Q) ∧
    ((cap - probes) : Q) = ((56275187 / 28520000) : Q) := by decide +kernel

def retained : Q := b
theorem retainedPrice :
    (retained : Q) < (cap : Q) ∧
    ((cap - retained) : Q) = ((32888787 / 28520000) : Q) := by decide +kernel

def expanded : Q := (2 * b)
theorem expandedPrice :
    (expanded : Q) < (cap : Q) ∧
    ((cap - expanded) : Q) = ((9502387 / 28520000) : Q) := by decide +kernel

#print axioms farRootBracket
#print axioms topRootBracket
#print axioms nearRawPrice
#print axioms farRawPrice
#print axioms topRawPrice
#print axioms nearTestPrice
#print axioms farTestPrice
#print axioms topTestPrice
#print axioms trialPrice
#print axioms assemblyPrice
#print axioms dependencePrice
#print axioms productsPrice
#print axioms screensPrice
#print axioms drawsPrice
#print axioms admissionsPrice
#print axioms probesPrice
#print axioms retainedPrice
#print axioms expandedPrice
end Subtotal10
