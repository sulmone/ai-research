import Ledger

open Ledger
namespace Conditional20
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def b : Q := (842642213371009990601261 / 1000000000000000000000000)
def old : Q := (1946427657089793 / 1000000000000000)
def cap : Q := (1937642213371009990601261 / 1000000000000000000000000)
def inflation : Q := (5 / 1000)
def target : Q := (max b (old - b))
theorem targetPrice :
    (target : Q) < (cap : Q) ∧
    ((cap - target) : Q) = ((416928384826113490601261 / 500000000000000000000000) : Q) := by decide +kernel

def sampling : Q := ((b + inflation) + (109 / 100))
theorem samplingPrice :
    (sampling : Q) = (cap : Q) ∧
    ((cap - sampling) : Q) = (0 : Q) := by decide +kernel

def solve : Q := ((2 * b) + inflation)
theorem solvePrice :
    (solve : Q) < (cap : Q) ∧
    ((cap - solve) : Q) = ((247357786628990009398739 / 1000000000000000000000000) : Q) := by decide +kernel

def products : Q := ((35 * (b + inflation)) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((1636220079660910084588651 / 8500000000000000000000000) : Q) := by decide +kernel

#print axioms targetPrice
#print axioms samplingPrice
#print axioms solvePrice
#print axioms productsPrice
end Conditional20
