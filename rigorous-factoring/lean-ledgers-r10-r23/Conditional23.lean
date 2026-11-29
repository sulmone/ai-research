import Ledger

open Ledger
namespace Conditional23
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def b : Q := (84432 / 100000)
def old : Q := (194571 / 100000)
def cap : Q := (95527 / 50000)
def registry : Q := (92797 / 100000)
def defect : Q := (80 / 100)
def scan : Q := (382107 / 200000)
def fields : Q := (10030 / 100000)
def k : Q := (101386 / 100000)
def t : Q := (73804 / 100000)
def m : Q := (2 ^ 18)
def w : Q := (955265 / 1000000)
def h : Q := ((((((1 / 2) + (1 / (100 * m))) * 3) * k) * (t ^ 2)) / 2)
def ap : Q := (((((1 / 2) - (1 / 200)) * ((1 + (2 * h)) + ((k ^ 2) * (23 / 100)))) - 1) - (1 / 200))
def supply : Q := (max (46 / 100) (((2 * w) - (1 / ((3 * k) * registry))) - ((((1 + (2 * h)) / k) + (k * w)) / (3 * b))))
theorem poolGuards :
    (ap : Q) > ((17 / 1000) : Q) ∧
    ((2 - (k / (3 * b))) : Q) > (0 : Q) ∧
    (supply : Q) = ((10019380030060444178014093 / 21691405399854940160000000) : Q) ∧
    ((46 / 100) : Q) < (supply : Q) ∧
    (supply : Q) < ((462 / 1000) : Q) ∧
    (((47 / 100) - supply) : Q) > ((8 / 1000) : Q) ∧
    ((b * (2 ^ 20)) : Q) > ((2 * w) : Q) ∧
    (3 : Q) > ((2 * w) : Q) ∧
    ((47 / 100) : Q) < (defect : Q) ∧
    (defect : Q) < ((81 / 100) : Q) ∧
    ((8 * ((5 / 8) ^ 8)) : Q) < ((1 / 4) : Q) ∧
    ((2 * defect) : Q) = ((160 / 100) : Q) := by decide +kernel

def privateRows : Q := (defect + (max b (old - b)))
theorem privateRowsPrice :
    (privateRows : Q) < (cap : Q) ∧
    ((cap - privateRows) : Q) = ((183 / 20000) : Q) := by decide +kernel

def setup : Q := fields
theorem setupPrice :
    (setup : Q) < (cap : Q) ∧
    ((cap - setup) : Q) = ((5657 / 3125) : Q) := by decide +kernel

def scanCost : Q := scan
theorem scanCostPrice :
    (scanCost : Q) < (cap : Q) ∧
    ((cap - scanCost) : Q) = ((1 / 200000) : Q) := by decide +kernel

def solve : Q := (2 * registry)
theorem solvePrice :
    (solve : Q) < (cap : Q) ∧
    ((cap - solve) : Q) = ((273 / 5000) : Q) := by decide +kernel

def products : Q := ((35 * registry) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((23 / 1700000) : Q) := by decide +kernel

theorem conditionalGap :
    (scan : Q) = ((max privateRows (max scanCost (max setup (max solve products)))) : Q) ∧
    ((cap - scan) : Q) = ((1 / 200000) : Q) := by decide +kernel

#print axioms poolGuards
#print axioms privateRowsPrice
#print axioms setupPrice
#print axioms scanCostPrice
#print axioms solvePrice
#print axioms productsPrice
#print axioms conditionalGap
end Conditional23
