import Ledger

open Ledger
namespace Conditional22
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def b : Q := (84432 / 100000)
def old : Q := (194571 / 100000)
def cap : Q := (95527 / 50000)
def registry : Q := (92797 / 100000)
def defect : Q := (80 / 100)
def scan : Q := (382107 / 200000)
def fields : Q := (10030 / 100000)
def kd : Q := (14135 / 10000)
def width : Q := (955265 / 1000000)
def alg : Q := (82767 / 100000)
def rLoss : Q := (1 / ((3 * kd) * registry))
def aLoss : Q := (((1 / kd) + (kd * width)) / (3 * alg))
theorem modelGuards :
    (registry : Q) ≥ ((alg + fields) : Q) ∧
    ((((((2 * width) - rLoss) - aLoss) + fields) - registry) : Q) = ((21110390371003 / 2171285632827300000) : Q) ∧
    ((((((2 * width) - rLoss) - aLoss) + fields) - registry) : Q) > (0 : Q) ∧
    (aLoss : Q) < (((36 * kd) / 25) : Q) ∧
    (((rLoss + aLoss) - fields) : Q) < (((25 * kd) / 12) : Q) ∧
    ((width * (kd ^ 2)) : Q) > ((6 / 5) : Q) ∧
    ((1 / (kd ^ 3)) : Q) < ((15 / 4) : Q) ∧
    ((max defect (max b (alg + fields))) : Q) ≤ (registry : Q) := by decide +kernel

def model0 : Q := (2 * width)
theorem model0Price :
    (model0 : Q) < (cap : Q) ∧
    ((cap - model0) : Q) = ((1 / 100000) : Q) := by decide +kernel

def model1 : Q := (((2 * width) - rLoss) + fields)
theorem model1Price :
    (model1 : Q) < (cap : Q) ∧
    ((cap - model1) : Q) = ((12107063100647 / 78701135700000) : Q) := by decide +kernel

def model2 : Q := (2 * registry)
theorem model2Price :
    (model2 : Q) < (cap : Q) ∧
    ((cap - model2) : Q) = ((273 / 5000) : Q) := by decide +kernel

def model3 : Q := ((35 * registry) / 17)
theorem model3Price :
    (model3 : Q) < (cap : Q) ∧
    ((cap - model3) : Q) = ((23 / 1700000) : Q) := by decide +kernel

theorem modelPeak :
    ((max model0 (max model1 (max model2 model3))) : Q) = ((191053 / 100000) : Q) ∧
    (model1 : Q) < (model0 : Q) ∧
    (model0 : Q) < (scan : Q) ∧
    (scan : Q) < (cap : Q) ∧
    (cap : Q) < ((1923 / 1000) : Q) := by decide +kernel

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

def resample : Q := scan
theorem resamplePrice :
    (resample : Q) < (cap : Q) ∧
    ((cap - resample) : Q) = ((1 / 200000) : Q) := by decide +kernel

theorem conditionalGap :
    (scan : Q) = ((max privateRows (max scanCost (max setup (max solve products)))) : Q) ∧
    ((cap - scan) : Q) = ((1 / 200000) : Q) := by decide +kernel

#print axioms modelGuards
#print axioms model0Price
#print axioms model1Price
#print axioms model2Price
#print axioms model3Price
#print axioms modelPeak
#print axioms privateRowsPrice
#print axioms setupPrice
#print axioms scanCostPrice
#print axioms solvePrice
#print axioms productsPrice
#print axioms resamplePrice
#print axioms conditionalGap
end Conditional22
