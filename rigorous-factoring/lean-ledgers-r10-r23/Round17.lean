import Ledger

open Ledger
namespace Round17
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (244424211909527 / 125000000000000)
def b : Q := (411947226001114322477251 / 500000000000000000000000)
def k : Q := (218912547522566031977059 / 200000000000000000000000)
def t : Q := (661516828066160552720621 / 1000000000000000000000000)
def xi : Q := (1 / 100000000000000000000000)
def scalar : Q := (707106781186547524401 / 1000000000000000000000)
def trials : Q := (707106781186547524401 / 1000000000000000000000)
def m : Q := 36893488147419103232
def grid : Q := 1000000000000000000000000000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def degree1 : Q := ((2 * (1 + (1 / baseCeiling))) / ((3 * b) * j))
def tierWidth1 : Q := ((3 * j) / (2 * degree1))
def ceiling1 : Q := (1000000000000000224393003558989 / 1000000000000000000000000000000)
theorem tierStep1 :
    (ceiling1 : Q) = (((down (grid * ((2 * tierWidth1) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (baseCeiling : Q) < (ceiling1 : Q) ∧
    (tierWidth1 : Q) > (1 : Q) ∧
    ((2 * tierWidth1) : Q) > (ceiling1 : Q) := by decide +kernel

def unitLoss1 : Q := (1 / ((3 * degree1) * b))
def point1 : Q := (((degree1 * tierWidth1) / 3) + unitLoss1)
def tierRaw1 : Q := (((b + (2 * xi)) + point1) + (unitLoss1 / baseCeiling))
theorem tierRaw1Price :
    (tierRaw1 : Q) = (cap : Q) ∧
    ((cap - tierRaw1) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards1 :
    ((((((2 * tierWidth1) - ceiling1) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth1) - ceiling1) * b) - (unitLoss1 / baseCeiling)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth1 * b) * (degree1 ^ 2)))) - 33) / (32 * (degree1 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth1 * b) / degree1) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree1 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree1) / 25) - point1) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree1) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth1) - ceiling1) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree2 : Q := ((2 * (1 + (1 / ceiling1))) / ((3 * b) * j))
def tierWidth2 : Q := ((3 * j) / (2 * degree2))
def ceiling2 : Q := (1000000000000000490675088210139 / 1000000000000000000000000000000)
theorem tierStep2 :
    (ceiling2 : Q) = (((down (grid * ((2 * tierWidth2) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling1 : Q) < (ceiling2 : Q) ∧
    (tierWidth2 : Q) > (1 : Q) ∧
    ((2 * tierWidth2) : Q) > (ceiling2 : Q) := by decide +kernel

def unitLoss2 : Q := (1 / ((3 * degree2) * b))
def point2 : Q := (((degree2 * tierWidth2) / 3) + unitLoss2)
def tierRaw2 : Q := (((b + (2 * xi)) + point2) + (unitLoss2 / ceiling1))
theorem tierRaw2Price :
    (tierRaw2 : Q) = (cap : Q) ∧
    ((cap - tierRaw2) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards2 :
    ((((((2 * tierWidth2) - ceiling2) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth2) - ceiling2) * b) - (unitLoss2 / ceiling1)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth2 * b) * (degree2 ^ 2)))) - 33) / (32 * (degree2 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth2 * b) / degree2) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree2 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree2) / 25) - point2) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree2) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth2) - ceiling2) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree3 : Q := ((2 * (1 + (1 / ceiling2))) / ((3 * b) * j))
def tierWidth3 : Q := ((3 * j) / (2 * degree3))
def ceiling3 : Q := (1000000000000000806665994707017 / 1000000000000000000000000000000)
theorem tierStep3 :
    (ceiling3 : Q) = (((down (grid * ((2 * tierWidth3) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling2 : Q) < (ceiling3 : Q) ∧
    (tierWidth3 : Q) > (1 : Q) ∧
    ((2 * tierWidth3) : Q) > (ceiling3 : Q) := by decide +kernel

def unitLoss3 : Q := (1 / ((3 * degree3) * b))
def point3 : Q := (((degree3 * tierWidth3) / 3) + unitLoss3)
def tierRaw3 : Q := (((b + (2 * xi)) + point3) + (unitLoss3 / ceiling2))
theorem tierRaw3Price :
    (tierRaw3 : Q) = (cap : Q) ∧
    ((cap - tierRaw3) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards3 :
    ((((((2 * tierWidth3) - ceiling3) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth3) - ceiling3) * b) - (unitLoss3 / ceiling2)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth3 * b) * (degree3 ^ 2)))) - 33) / (32 * (degree3 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth3 * b) / degree3) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree3 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree3) / 25) - point3) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree3) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth3) - ceiling3) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree4 : Q := ((2 * (1 + (1 / ceiling3))) / ((3 * b) * j))
def tierWidth4 : Q := ((3 * j) / (2 * degree4))
def ceiling4 : Q := (500000000000000590822615965159 / 500000000000000000000000000000)
theorem tierStep4 :
    (ceiling4 : Q) = (((down (grid * ((2 * tierWidth4) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling3 : Q) < (ceiling4 : Q) ∧
    (tierWidth4 : Q) > (1 : Q) ∧
    ((2 * tierWidth4) : Q) > (ceiling4 : Q) := by decide +kernel

def unitLoss4 : Q := (1 / ((3 * degree4) * b))
def point4 : Q := (((degree4 * tierWidth4) / 3) + unitLoss4)
def tierRaw4 : Q := (((b + (2 * xi)) + point4) + (unitLoss4 / ceiling3))
theorem tierRaw4Price :
    (tierRaw4 : Q) = (cap : Q) ∧
    ((cap - tierRaw4) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards4 :
    ((((((2 * tierWidth4) - ceiling4) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth4) - ceiling4) * b) - (unitLoss4 / ceiling3)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth4 * b) * (degree4 ^ 2)))) - 33) / (32 * (degree4 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth4 * b) / degree4) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree4 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree4) / 25) - point4) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree4) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth4) - ceiling4) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree5 : Q := ((2 * (1 + (1 / ceiling4))) / ((3 * b) * j))
def tierWidth5 : Q := ((3 * j) / (2 * degree5))
def ceiling5 : Q := (1000000000000001626624582467287 / 1000000000000000000000000000000)
theorem tierStep5 :
    (ceiling5 : Q) = (((down (grid * ((2 * tierWidth5) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling4 : Q) < (ceiling5 : Q) ∧
    (tierWidth5 : Q) > (1 : Q) ∧
    ((2 * tierWidth5) : Q) > (ceiling5 : Q) := by decide +kernel

def unitLoss5 : Q := (1 / ((3 * degree5) * b))
def point5 : Q := (((degree5 * tierWidth5) / 3) + unitLoss5)
def tierRaw5 : Q := (((b + (2 * xi)) + point5) + (unitLoss5 / ceiling4))
theorem tierRaw5Price :
    (tierRaw5 : Q) = (cap : Q) ∧
    ((cap - tierRaw5) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards5 :
    ((((((2 * tierWidth5) - ceiling5) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth5) - ceiling5) * b) - (unitLoss5 / ceiling4)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth5 * b) * (degree5 ^ 2)))) - 33) / (32 * (degree5 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth5 * b) / degree5) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree5 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree5) / 25) - point5) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree5) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth5) - ceiling5) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree6 : Q := ((2 * (1 + (1 / ceiling5))) / ((3 * b) * j))
def tierWidth6 : Q := ((3 * j) / (2 * degree6))
def ceiling6 : Q := (500000000000001077335739399107 / 500000000000000000000000000000)
theorem tierStep6 :
    (ceiling6 : Q) = (((down (grid * ((2 * tierWidth6) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling5 : Q) < (ceiling6 : Q) ∧
    (tierWidth6 : Q) > (1 : Q) ∧
    ((2 * tierWidth6) : Q) > (ceiling6 : Q) := by decide +kernel

def unitLoss6 : Q := (1 / ((3 * degree6) * b))
def point6 : Q := (((degree6 * tierWidth6) / 3) + unitLoss6)
def tierRaw6 : Q := (((b + (2 * xi)) + point6) + (unitLoss6 / ceiling5))
theorem tierRaw6Price :
    (tierRaw6 : Q) = (cap : Q) ∧
    ((cap - tierRaw6) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards6 :
    ((((((2 * tierWidth6) - ceiling6) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth6) - ceiling6) * b) - (unitLoss6 / ceiling5)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth6 * b) * (degree6 ^ 2)))) - 33) / (32 * (degree6 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth6 * b) / degree6) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree6 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree6) / 25) - point6) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree6) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth6) - ceiling6) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree7 : Q := ((2 * (1 + (1 / ceiling6))) / ((3 * b) * j))
def tierWidth7 : Q := ((3 * j) / (2 * degree7))
def ceiling7 : Q := (1000000000000002781292746477823 / 1000000000000000000000000000000)
theorem tierStep7 :
    (ceiling7 : Q) = (((down (grid * ((2 * tierWidth7) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling6 : Q) < (ceiling7 : Q) ∧
    (tierWidth7 : Q) > (1 : Q) ∧
    ((2 * tierWidth7) : Q) > (ceiling7 : Q) := by decide +kernel

def unitLoss7 : Q := (1 / ((3 * degree7) * b))
def point7 : Q := (((degree7 * tierWidth7) / 3) + unitLoss7)
def tierRaw7 : Q := (((b + (2 * xi)) + point7) + (unitLoss7 / ceiling6))
theorem tierRaw7Price :
    (tierRaw7 : Q) = (cap : Q) ∧
    ((cap - tierRaw7) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards7 :
    ((((((2 * tierWidth7) - ceiling7) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth7) - ceiling7) * b) - (unitLoss7 / ceiling6)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth7 * b) * (degree7 ^ 2)))) - 33) / (32 * (degree7 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth7 * b) / degree7) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree7 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree7) / 25) - point7) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree7) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth7) - ceiling7) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree8 : Q := ((2 * (1 + (1 / ceiling7))) / ((3 * b) * j))
def tierWidth8 : Q := ((3 * j) / (2 * degree8))
def ceiling8 : Q := (125000000000000440611247932431 / 125000000000000000000000000000)
theorem tierStep8 :
    (ceiling8 : Q) = (((down (grid * ((2 * tierWidth8) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling7 : Q) < (ceiling8 : Q) ∧
    (tierWidth8 : Q) > (1 : Q) ∧
    ((2 * tierWidth8) : Q) > (ceiling8 : Q) := by decide +kernel

def unitLoss8 : Q := (1 / ((3 * degree8) * b))
def point8 : Q := (((degree8 * tierWidth8) / 3) + unitLoss8)
def tierRaw8 : Q := (((b + (2 * xi)) + point8) + (unitLoss8 / ceiling7))
theorem tierRaw8Price :
    (tierRaw8 : Q) = (cap : Q) ∧
    ((cap - tierRaw8) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards8 :
    ((((((2 * tierWidth8) - ceiling8) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth8) - ceiling8) * b) - (unitLoss8 / ceiling7)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth8 * b) * (degree8 ^ 2)))) - 33) / (32 * (degree8 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth8 * b) / degree8) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree8 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree8) / 25) - point8) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree8) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth8) - ceiling8) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree9 : Q := ((2 * (1 + (1 / ceiling8))) / ((3 * b) * j))
def tierWidth9 : Q := ((3 * j) / (2 * degree9))
def ceiling9 : Q := (1000000000000004407299948404051 / 1000000000000000000000000000000)
theorem tierStep9 :
    (ceiling9 : Q) = (((down (grid * ((2 * tierWidth9) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling8 : Q) < (ceiling9 : Q) ∧
    (tierWidth9 : Q) > (1 : Q) ∧
    ((2 * tierWidth9) : Q) > (ceiling9 : Q) := by decide +kernel

def unitLoss9 : Q := (1 / ((3 * degree9) * b))
def point9 : Q := (((degree9 * tierWidth9) / 3) + unitLoss9)
def tierRaw9 : Q := (((b + (2 * xi)) + point9) + (unitLoss9 / ceiling8))
theorem tierRaw9Price :
    (tierRaw9 : Q) = (cap : Q) ∧
    ((cap - tierRaw9) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards9 :
    ((((((2 * tierWidth9) - ceiling9) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth9) - ceiling9) * b) - (unitLoss9 / ceiling8)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth9 * b) * (degree9 ^ 2)))) - 33) / (32 * (degree9 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth9 * b) / degree9) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree9 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree9) / 25) - point9) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree9) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth9) - ceiling9) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree10 : Q := ((2 * (1 + (1 / ceiling9))) / ((3 * b) * j))
def tierWidth10 : Q := ((3 * j) / (2 * degree10))
def ceiling10 : Q := (500000000000002727217913611123 / 500000000000000000000000000000)
theorem tierStep10 :
    (ceiling10 : Q) = (((down (grid * ((2 * tierWidth10) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling9 : Q) < (ceiling10 : Q) ∧
    (tierWidth10 : Q) > (1 : Q) ∧
    ((2 * tierWidth10) : Q) > (ceiling10 : Q) := by decide +kernel

def unitLoss10 : Q := (1 / ((3 * degree10) * b))
def point10 : Q := (((degree10 * tierWidth10) / 3) + unitLoss10)
def tierRaw10 : Q := (((b + (2 * xi)) + point10) + (unitLoss10 / ceiling9))
theorem tierRaw10Price :
    (tierRaw10 : Q) = (cap : Q) ∧
    ((cap - tierRaw10) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards10 :
    ((((((2 * tierWidth10) - ceiling10) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth10) - ceiling10) * b) - (unitLoss10 / ceiling9)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth10 * b) * (degree10 ^ 2)))) - 33) / (32 * (degree10 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth10 * b) / degree10) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree10 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree10) / 25) - point10) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree10) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth10) - ceiling10) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree11 : Q := ((2 * (1 + (1 / ceiling10))) / ((3 * b) * j))
def tierWidth11 : Q := ((3 * j) / (2 * degree11))
def ceiling11 : Q := (500000000000003348524104762981 / 500000000000000000000000000000)
theorem tierStep11 :
    (ceiling11 : Q) = (((down (grid * ((2 * tierWidth11) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling10 : Q) < (ceiling11 : Q) ∧
    (tierWidth11 : Q) > (1 : Q) ∧
    ((2 * tierWidth11) : Q) > (ceiling11 : Q) := by decide +kernel

def unitLoss11 : Q := (1 / ((3 * degree11) * b))
def point11 : Q := (((degree11 * tierWidth11) / 3) + unitLoss11)
def tierRaw11 : Q := (((b + (2 * xi)) + point11) + (unitLoss11 / ceiling10))
theorem tierRaw11Price :
    (tierRaw11 : Q) = (cap : Q) ∧
    ((cap - tierRaw11) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards11 :
    ((((((2 * tierWidth11) - ceiling11) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth11) - ceiling11) * b) - (unitLoss11 / ceiling10)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth11 * b) * (degree11 ^ 2)))) - 33) / (32 * (degree11 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth11 * b) / degree11) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree11 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree11) / 25) - point11) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree11) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth11) - ceiling11) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree12 : Q := ((2 * (1 + (1 / ceiling11))) / ((3 * b) * j))
def tierWidth12 : Q := ((3 * j) / (2 * degree12))
def ceiling12 : Q := (250000000000002042907030528257 / 250000000000000000000000000000)
theorem tierStep12 :
    (ceiling12 : Q) = (((down (grid * ((2 * tierWidth12) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling11 : Q) < (ceiling12 : Q) ∧
    (tierWidth12 : Q) > (1 : Q) ∧
    ((2 * tierWidth12) : Q) > (ceiling12 : Q) := by decide +kernel

def unitLoss12 : Q := (1 / ((3 * degree12) * b))
def point12 : Q := (((degree12 * tierWidth12) / 3) + unitLoss12)
def tierRaw12 : Q := (((b + (2 * xi)) + point12) + (unitLoss12 / ceiling11))
theorem tierRaw12Price :
    (tierRaw12 : Q) = (cap : Q) ∧
    ((cap - tierRaw12) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards12 :
    ((((((2 * tierWidth12) - ceiling12) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth12) - ceiling12) * b) - (unitLoss12 / ceiling11)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth12 * b) * (degree12 ^ 2)))) - 33) / (32 * (degree12 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth12 * b) / degree12) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree12 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree12) / 25) - point12) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree12) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth12) - ceiling12) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree13 : Q := ((2 * (1 + (1 / ceiling12))) / ((3 * b) * j))
def tierWidth13 : Q := ((3 * j) / (2 * degree13))
def ceiling13 : Q := (1000000000000009921478638308689 / 1000000000000000000000000000000)
theorem tierStep13 :
    (ceiling13 : Q) = (((down (grid * ((2 * tierWidth13) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling12 : Q) < (ceiling13 : Q) ∧
    (tierWidth13 : Q) > (1 : Q) ∧
    ((2 * tierWidth13) : Q) > (ceiling13 : Q) := by decide +kernel

def unitLoss13 : Q := (1 / ((3 * degree13) * b))
def point13 : Q := (((degree13 * tierWidth13) / 3) + unitLoss13)
def tierRaw13 : Q := (((b + (2 * xi)) + point13) + (unitLoss13 / ceiling12))
theorem tierRaw13Price :
    (tierRaw13 : Q) = (cap : Q) ∧
    ((cap - tierRaw13) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards13 :
    ((((((2 * tierWidth13) - ceiling13) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth13) - ceiling13) * b) - (unitLoss13 / ceiling12)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth13 * b) * (degree13 ^ 2)))) - 33) / (32 * (degree13 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth13 * b) / degree13) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree13 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree13) / 25) - point13) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree13) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth13) - ceiling13) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree14 : Q := ((2 * (1 + (1 / ceiling13))) / ((3 * b) * j))
def tierWidth14 : Q := ((3 * j) / (2 * degree14))
def ceiling14 : Q := (1000000000000011997986532450657 / 1000000000000000000000000000000)
theorem tierStep14 :
    (ceiling14 : Q) = (((down (grid * ((2 * tierWidth14) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling13 : Q) < (ceiling14 : Q) ∧
    (tierWidth14 : Q) > (1 : Q) ∧
    ((2 * tierWidth14) : Q) > (ceiling14 : Q) := by decide +kernel

def unitLoss14 : Q := (1 / ((3 * degree14) * b))
def point14 : Q := (((degree14 * tierWidth14) / 3) + unitLoss14)
def tierRaw14 : Q := (((b + (2 * xi)) + point14) + (unitLoss14 / ceiling13))
theorem tierRaw14Price :
    (tierRaw14 : Q) = (cap : Q) ∧
    ((cap - tierRaw14) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards14 :
    ((((((2 * tierWidth14) - ceiling14) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth14) - ceiling14) * b) - (unitLoss14 / ceiling13)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth14 * b) * (degree14 ^ 2)))) - 33) / (32 * (degree14 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth14 * b) / degree14) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree14 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree14) / 25) - point14) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree14) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth14) - ceiling14) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree15 : Q := ((2 * (1 + (1 / ceiling14))) / ((3 * b) * j))
def tierWidth15 : Q := ((3 * j) / (2 * degree15))
def ceiling15 : Q := (125000000000001807766415425739 / 125000000000000000000000000000)
theorem tierStep15 :
    (ceiling15 : Q) = (((down (grid * ((2 * tierWidth15) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling14 : Q) < (ceiling15 : Q) ∧
    (tierWidth15 : Q) > (1 : Q) ∧
    ((2 * tierWidth15) : Q) > (ceiling15 : Q) := by decide +kernel

def unitLoss15 : Q := (1 / ((3 * degree15) * b))
def point15 : Q := (((degree15 * tierWidth15) / 3) + unitLoss15)
def tierRaw15 : Q := (((b + (2 * xi)) + point15) + (unitLoss15 / ceiling14))
theorem tierRaw15Price :
    (tierRaw15 : Q) = (cap : Q) ∧
    ((cap - tierRaw15) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards15 :
    ((((((2 * tierWidth15) - ceiling15) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth15) - ceiling15) * b) - (unitLoss15 / ceiling14)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth15 * b) * (degree15 ^ 2)))) - 33) / (32 * (degree15 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth15 * b) / degree15) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree15 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree15) / 25) - point15) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree15) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth15) - ceiling15) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree16 : Q := ((2 * (1 + (1 / ceiling15))) / ((3 * b) * j))
def tierWidth16 : Q := ((3 * j) / (2 * degree16))
def ceiling16 : Q := (500000000000008693138011131927 / 500000000000000000000000000000)
theorem tierStep16 :
    (ceiling16 : Q) = (((down (grid * ((2 * tierWidth16) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling15 : Q) < (ceiling16 : Q) ∧
    (tierWidth16 : Q) > (1 : Q) ∧
    ((2 * tierWidth16) : Q) > (ceiling16 : Q) := by decide +kernel

def unitLoss16 : Q := (1 / ((3 * degree16) * b))
def point16 : Q := (((degree16 * tierWidth16) / 3) + unitLoss16)
def tierRaw16 : Q := (((b + (2 * xi)) + point16) + (unitLoss16 / ceiling15))
theorem tierRaw16Price :
    (tierRaw16 : Q) = (cap : Q) ∧
    ((cap - tierRaw16) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards16 :
    ((((((2 * tierWidth16) - ceiling16) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth16) - ceiling16) * b) - (unitLoss16 / ceiling15)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth16 * b) * (degree16 ^ 2)))) - 33) / (32 * (degree16 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth16 * b) / degree16) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree16 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree16) / 25) - point16) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree16) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth16) - ceiling16) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree17 : Q := ((2 * (1 + (1 / ceiling16))) / ((3 * b) * j))
def tierWidth17 : Q := ((3 * j) / (2 * degree17))
def ceiling17 : Q := (500000000000010428146085991081 / 500000000000000000000000000000)
theorem tierStep17 :
    (ceiling17 : Q) = (((down (grid * ((2 * tierWidth17) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling16 : Q) < (ceiling17 : Q) ∧
    (tierWidth17 : Q) > (1 : Q) ∧
    ((2 * tierWidth17) : Q) > (ceiling17 : Q) := by decide +kernel

def unitLoss17 : Q := (1 / ((3 * degree17) * b))
def point17 : Q := (((degree17 * tierWidth17) / 3) + unitLoss17)
def tierRaw17 : Q := (((b + (2 * xi)) + point17) + (unitLoss17 / ceiling16))
theorem tierRaw17Price :
    (tierRaw17 : Q) = (cap : Q) ∧
    ((cap - tierRaw17) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards17 :
    ((((((2 * tierWidth17) - ceiling17) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth17) - ceiling17) * b) - (unitLoss17 / ceiling16)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth17 * b) * (degree17 ^ 2)))) - 33) / (32 * (degree17 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth17 * b) / degree17) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree17 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree17) / 25) - point17) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree17) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth17) - ceiling17) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree18 : Q := ((2 * (1 + (1 / ceiling17))) / ((3 * b) * j))
def tierWidth18 : Q := ((3 * j) / (2 * degree18))
def ceiling18 : Q := (125000000000003121760197963259 / 125000000000000000000000000000)
theorem tierStep18 :
    (ceiling18 : Q) = (((down (grid * ((2 * tierWidth18) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling17 : Q) < (ceiling18 : Q) ∧
    (tierWidth18 : Q) > (1 : Q) ∧
    ((2 * tierWidth18) : Q) > (ceiling18 : Q) := by decide +kernel

def unitLoss18 : Q := (1 / ((3 * degree18) * b))
def point18 : Q := (((degree18 * tierWidth18) / 3) + unitLoss18)
def tierRaw18 : Q := (((b + (2 * xi)) + point18) + (unitLoss18 / ceiling17))
theorem tierRaw18Price :
    (tierRaw18 : Q) = (cap : Q) ∧
    ((cap - tierRaw18) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards18 :
    ((((((2 * tierWidth18) - ceiling18) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth18) - ceiling18) * b) - (unitLoss18 / ceiling17)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth18 * b) * (degree18 ^ 2)))) - 33) / (32 * (degree18 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth18 * b) / degree18) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree18 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree18) / 25) - point18) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree18) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth18) - ceiling18) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree19 : Q := ((2 * (1 + (1 / ceiling18))) / ((3 * b) * j))
def tierWidth19 : Q := ((3 * j) / (2 * degree19))
def ceiling19 : Q := (1000000000000029860568824026831 / 1000000000000000000000000000000)
theorem tierStep19 :
    (ceiling19 : Q) = (((down (grid * ((2 * tierWidth19) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling18 : Q) < (ceiling19 : Q) ∧
    (tierWidth19 : Q) > (1 : Q) ∧
    ((2 * tierWidth19) : Q) > (ceiling19 : Q) := by decide +kernel

def unitLoss19 : Q := (1 / ((3 * degree19) * b))
def point19 : Q := (((degree19 * tierWidth19) / 3) + unitLoss19)
def tierRaw19 : Q := (((b + (2 * xi)) + point19) + (unitLoss19 / ceiling18))
theorem tierRaw19Price :
    (tierRaw19 : Q) = (cap : Q) ∧
    ((cap - tierRaw19) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards19 :
    ((((((2 * tierWidth19) - ceiling19) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth19) - ceiling19) * b) - (unitLoss19 / ceiling18)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth19 * b) * (degree19 ^ 2)))) - 33) / (32 * (degree19 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth19 * b) / degree19) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree19 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree19) / 25) - point19) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree19) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth19) - ceiling19) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree20 : Q := ((2 * (1 + (1 / ceiling19))) / ((3 * b) * j))
def tierWidth20 : Q := ((3 * j) / (2 * degree20))
def ceiling20 : Q := (1000000000000035659252331695833 / 1000000000000000000000000000000)
theorem tierStep20 :
    (ceiling20 : Q) = (((down (grid * ((2 * tierWidth20) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling19 : Q) < (ceiling20 : Q) ∧
    (tierWidth20 : Q) > (1 : Q) ∧
    ((2 * tierWidth20) : Q) > (ceiling20 : Q) := by decide +kernel

def unitLoss20 : Q := (1 / ((3 * degree20) * b))
def point20 : Q := (((degree20 * tierWidth20) / 3) + unitLoss20)
def tierRaw20 : Q := (((b + (2 * xi)) + point20) + (unitLoss20 / ceiling19))
theorem tierRaw20Price :
    (tierRaw20 : Q) = (cap : Q) ∧
    ((cap - tierRaw20) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards20 :
    ((((((2 * tierWidth20) - ceiling20) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth20) - ceiling20) * b) - (unitLoss20 / ceiling19)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth20 * b) * (degree20 ^ 2)))) - 33) / (32 * (degree20 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth20 * b) / degree20) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree20 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree20) / 25) - point20) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree20) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth20) - ceiling20) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree21 : Q := ((2 * (1 + (1 / ceiling20))) / ((3 * b) * j))
def tierWidth21 : Q := ((3 * j) / (2 * degree21))
def ceiling21 : Q := (250000000000010635104611808883 / 250000000000000000000000000000)
theorem tierStep21 :
    (ceiling21 : Q) = (((down (grid * ((2 * tierWidth21) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling20 : Q) < (ceiling21 : Q) ∧
    (tierWidth21 : Q) > (1 : Q) ∧
    ((2 * tierWidth21) : Q) > (ceiling21 : Q) := by decide +kernel

def unitLoss21 : Q := (1 / ((3 * degree21) * b))
def point21 : Q := (((degree21 * tierWidth21) / 3) + unitLoss21)
def tierRaw21 : Q := (((b + (2 * xi)) + point21) + (unitLoss21 / ceiling20))
theorem tierRaw21Price :
    (tierRaw21 : Q) = (cap : Q) ∧
    ((cap - tierRaw21) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards21 :
    ((((((2 * tierWidth21) - ceiling21) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth21) - ceiling21) * b) - (unitLoss21 / ceiling20)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth21 * b) * (degree21 ^ 2)))) - 33) / (32 * (degree21 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth21 * b) / degree21) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree21 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree21) / 25) - point21) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree21) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth21) - ceiling21) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree22 : Q := ((2 * (1 + (1 / ceiling21))) / ((3 * b) * j))
def tierWidth22 : Q := ((3 * j) / (2 * degree22))
def ceiling22 : Q := (200000000000010141228421247987 / 200000000000000000000000000000)
theorem tierStep22 :
    (ceiling22 : Q) = (((down (grid * ((2 * tierWidth22) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling21 : Q) < (ceiling22 : Q) ∧
    (tierWidth22 : Q) > (1 : Q) ∧
    ((2 * tierWidth22) : Q) > (ceiling22 : Q) := by decide +kernel

def unitLoss22 : Q := (1 / ((3 * degree22) * b))
def point22 : Q := (((degree22 * tierWidth22) / 3) + unitLoss22)
def tierRaw22 : Q := (((b + (2 * xi)) + point22) + (unitLoss22 / ceiling21))
theorem tierRaw22Price :
    (tierRaw22 : Q) = (cap : Q) ∧
    ((cap - tierRaw22) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards22 :
    ((((((2 * tierWidth22) - ceiling22) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth22) - ceiling22) * b) - (unitLoss22 / ceiling21)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth22 * b) * (degree22 ^ 2)))) - 33) / (32 * (degree22 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth22 * b) / degree22) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree22 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree22) / 25) - point22) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree22) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth22) - ceiling22) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree23 : Q := ((2 * (1 + (1 / ceiling22))) / ((3 * b) * j))
def tierWidth23 : Q := ((3 * j) / (2 * degree23))
def ceiling23 : Q := (1000000000000060396221048621931 / 1000000000000000000000000000000)
theorem tierStep23 :
    (ceiling23 : Q) = (((down (grid * ((2 * tierWidth23) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling22 : Q) < (ceiling23 : Q) ∧
    (tierWidth23 : Q) > (1 : Q) ∧
    ((2 * tierWidth23) : Q) > (ceiling23 : Q) := by decide +kernel

def unitLoss23 : Q := (1 / ((3 * degree23) * b))
def point23 : Q := (((degree23 * tierWidth23) / 3) + unitLoss23)
def tierRaw23 : Q := (((b + (2 * xi)) + point23) + (unitLoss23 / ceiling22))
theorem tierRaw23Price :
    (tierRaw23 : Q) = (cap : Q) ∧
    ((cap - tierRaw23) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards23 :
    ((((((2 * tierWidth23) - ceiling23) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth23) - ceiling23) * b) - (unitLoss23 / ceiling22)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth23 * b) * (degree23 ^ 2)))) - 33) / (32 * (degree23 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth23 * b) / degree23) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree23 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree23) / 25) - point23) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree23) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth23) - ceiling23) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree24 : Q := ((2 * (1 + (1 / ceiling23))) / ((3 * b) * j))
def tierWidth24 : Q := ((3 * j) / (2 * degree24))
def ceiling24 : Q := (25000000000001797380445251207 / 25000000000000000000000000000)
theorem tierStep24 :
    (ceiling24 : Q) = (((down (grid * ((2 * tierWidth24) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling23 : Q) < (ceiling24 : Q) ∧
    (tierWidth24 : Q) > (1 : Q) ∧
    ((2 * tierWidth24) : Q) > (ceiling24 : Q) := by decide +kernel

def unitLoss24 : Q := (1 / ((3 * degree24) * b))
def point24 : Q := (((degree24 * tierWidth24) / 3) + unitLoss24)
def tierRaw24 : Q := (((b + (2 * xi)) + point24) + (unitLoss24 / ceiling23))
theorem tierRaw24Price :
    (tierRaw24 : Q) = (cap : Q) ∧
    ((cap - tierRaw24) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards24 :
    ((((((2 * tierWidth24) - ceiling24) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth24) - ceiling24) * b) - (unitLoss24 / ceiling23)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth24 * b) * (degree24 ^ 2)))) - 33) / (32 * (degree24 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth24 * b) / degree24) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree24 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree24) / 25) - point24) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree24) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth24) - ceiling24) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree25 : Q := ((2 * (1 + (1 / ceiling24))) / ((3 * b) * j))
def tierWidth25 : Q := ((3 * j) / (2 * degree25))
def ceiling25 : Q := (500000000000042770408146677609 / 500000000000000000000000000000)
theorem tierStep25 :
    (ceiling25 : Q) = (((down (grid * ((2 * tierWidth25) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling24 : Q) < (ceiling25 : Q) ∧
    (tierWidth25 : Q) > (1 : Q) ∧
    ((2 * tierWidth25) : Q) > (ceiling25 : Q) := by decide +kernel

def unitLoss25 : Q := (1 / ((3 * degree25) * b))
def point25 : Q := (((degree25 * tierWidth25) / 3) + unitLoss25)
def tierRaw25 : Q := (((b + (2 * xi)) + point25) + (unitLoss25 / ceiling24))
theorem tierRaw25Price :
    (tierRaw25 : Q) = (cap : Q) ∧
    ((cap - tierRaw25) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards25 :
    ((((((2 * tierWidth25) - ceiling25) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth25) - ceiling25) * b) - (unitLoss25 / ceiling24)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth25 * b) * (degree25 ^ 2)))) - 33) / (32 * (degree25 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth25 * b) / degree25) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree25 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree25) / 25) - point25) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree25) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth25) - ceiling25) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree26 : Q := ((2 * (1 + (1 / ceiling25))) / ((3 * b) * j))
def tierWidth26 : Q := ((3 * j) / (2 * degree26))
def ceiling26 : Q := (1000000000000101733738322192237 / 1000000000000000000000000000000)
theorem tierStep26 :
    (ceiling26 : Q) = (((down (grid * ((2 * tierWidth26) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling25 : Q) < (ceiling26 : Q) ∧
    (tierWidth26 : Q) > (1 : Q) ∧
    ((2 * tierWidth26) : Q) > (ceiling26 : Q) := by decide +kernel

def unitLoss26 : Q := (1 / ((3 * degree26) * b))
def point26 : Q := (((degree26 * tierWidth26) / 3) + unitLoss26)
def tierRaw26 : Q := (((b + (2 * xi)) + point26) + (unitLoss26 / ceiling25))
theorem tierRaw26Price :
    (tierRaw26 : Q) = (cap : Q) ∧
    ((cap - tierRaw26) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards26 :
    ((((((2 * tierWidth26) - ceiling26) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth26) - ceiling26) * b) - (unitLoss26 / ceiling25)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth26 * b) * (degree26 ^ 2)))) - 33) / (32 * (degree26 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth26 * b) / degree26) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree26 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree26) / 25) - point26) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree26) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth26) - ceiling26) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree27 : Q := ((2 * (1 + (1 / ceiling26))) / ((3 * b) * j))
def tierWidth27 : Q := ((3 * j) / (2 * degree27))
def ceiling27 : Q := (100000000000012094951139017173 / 100000000000000000000000000000)
theorem tierStep27 :
    (ceiling27 : Q) = (((down (grid * ((2 * tierWidth27) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling26 : Q) < (ceiling27 : Q) ∧
    (tierWidth27 : Q) > (1 : Q) ∧
    ((2 * tierWidth27) : Q) > (ceiling27 : Q) := by decide +kernel

def unitLoss27 : Q := (1 / ((3 * degree27) * b))
def point27 : Q := (((degree27 * tierWidth27) / 3) + unitLoss27)
def tierRaw27 : Q := (((b + (2 * xi)) + point27) + (unitLoss27 / ceiling26))
theorem tierRaw27Price :
    (tierRaw27 : Q) = (cap : Q) ∧
    ((cap - tierRaw27) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards27 :
    ((((((2 * tierWidth27) - ceiling27) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth27) - ceiling27) * b) - (unitLoss27 / ceiling26)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth27 * b) * (degree27 ^ 2)))) - 33) / (32 * (degree27 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth27 * b) / degree27) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree27 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree27) / 25) - point27) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree27) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth27) - ceiling27) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree28 : Q := ((2 * (1 + (1 / ceiling27))) / ((3 * b) * j))
def tierWidth28 : Q := ((3 * j) / (2 * degree28))
def ceiling28 : Q := (25000000000003593810829542799 / 25000000000000000000000000000)
theorem tierStep28 :
    (ceiling28 : Q) = (((down (grid * ((2 * tierWidth28) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling27 : Q) < (ceiling28 : Q) ∧
    (tierWidth28 : Q) > (1 : Q) ∧
    ((2 * tierWidth28) : Q) > (ceiling28 : Q) := by decide +kernel

def unitLoss28 : Q := (1 / ((3 * degree28) * b))
def point28 : Q := (((degree28 * tierWidth28) / 3) + unitLoss28)
def tierRaw28 : Q := (((b + (2 * xi)) + point28) + (unitLoss28 / ceiling27))
theorem tierRaw28Price :
    (tierRaw28 : Q) = (cap : Q) ∧
    ((cap - tierRaw28) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards28 :
    ((((((2 * tierWidth28) - ceiling28) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth28) - ceiling28) * b) - (unitLoss28 / ceiling27)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth28 * b) * (degree28 ^ 2)))) - 33) / (32 * (degree28 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth28 * b) / degree28) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree28 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree28) / 25) - point28) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree28) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth28) - ceiling28) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree29 : Q := ((2 * (1 + (1 / ceiling28))) / ((3 * b) * j))
def tierWidth29 : Q := ((3 * j) / (2 * degree29))
def ceiling29 : Q := (31250000000005337879467249751 / 31250000000000000000000000000)
theorem tierStep29 :
    (ceiling29 : Q) = (((down (grid * ((2 * tierWidth29) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling28 : Q) < (ceiling29 : Q) ∧
    (tierWidth29 : Q) > (1 : Q) ∧
    ((2 * tierWidth29) : Q) > (ceiling29 : Q) := by decide +kernel

def unitLoss29 : Q := (1 / ((3 * degree29) * b))
def point29 : Q := (((degree29 * tierWidth29) / 3) + unitLoss29)
def tierRaw29 : Q := (((b + (2 * xi)) + point29) + (unitLoss29 / ceiling28))
theorem tierRaw29Price :
    (tierRaw29 : Q) = (cap : Q) ∧
    ((cap - tierRaw29) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards29 :
    ((((((2 * tierWidth29) - ceiling29) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth29) - ceiling29) * b) - (unitLoss29 / ceiling28)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth29 * b) * (degree29 ^ 2)))) - 33) / (32 * (degree29 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth29 * b) / degree29) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree29 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree29) / 25) - point29) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree29) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth29) - ceiling29) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree30 : Q := ((2 * (1 + (1 / ceiling29))) / ((3 * b) * j))
def tierWidth30 : Q := ((3 * j) / (2 * degree30))
def ceiling30 : Q := (1000000000000202923286407451561 / 1000000000000000000000000000000)
theorem tierStep30 :
    (ceiling30 : Q) = (((down (grid * ((2 * tierWidth30) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling29 : Q) < (ceiling30 : Q) ∧
    (tierWidth30 : Q) > (1 : Q) ∧
    ((2 * tierWidth30) : Q) > (ceiling30 : Q) := by decide +kernel

def unitLoss30 : Q := (1 / ((3 * degree30) * b))
def point30 : Q := (((degree30 * tierWidth30) / 3) + unitLoss30)
def tierRaw30 : Q := (((b + (2 * xi)) + point30) + (unitLoss30 / ceiling29))
theorem tierRaw30Price :
    (tierRaw30 : Q) = (cap : Q) ∧
    ((cap - tierRaw30) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards30 :
    ((((((2 * tierWidth30) - ceiling30) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth30) - ceiling30) * b) - (unitLoss30 / ceiling29)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth30 * b) * (degree30 ^ 2)))) - 33) / (32 * (degree30 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth30 * b) / degree30) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree30 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree30) / 25) - point30) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree30) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth30) - ceiling30) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree31 : Q := ((2 * (1 + (1 / ceiling30))) / ((3 * b) * j))
def tierWidth31 : Q := ((3 * j) / (2 * degree31))
def ceiling31 : Q := (250000000000060257212893294677 / 250000000000000000000000000000)
theorem tierStep31 :
    (ceiling31 : Q) = (((down (grid * ((2 * tierWidth31) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling30 : Q) < (ceiling31 : Q) ∧
    (tierWidth31 : Q) > (1 : Q) ∧
    ((2 * tierWidth31) : Q) > (ceiling31 : Q) := by decide +kernel

def unitLoss31 : Q := (1 / ((3 * degree31) * b))
def point31 : Q := (((degree31 * tierWidth31) / 3) + unitLoss31)
def tierRaw31 : Q := (((b + (2 * xi)) + point31) + (unitLoss31 / ceiling30))
theorem tierRaw31Price :
    (tierRaw31 : Q) = (cap : Q) ∧
    ((cap - tierRaw31) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards31 :
    ((((((2 * tierWidth31) - ceiling31) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth31) - ceiling31) * b) - (unitLoss31 / ceiling30)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth31 * b) * (degree31 ^ 2)))) - 33) / (32 * (degree31 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth31 * b) / degree31) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree31 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree31) / 25) - point31) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree31) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth31) - ceiling31) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree32 : Q := ((2 * (1 + (1 / ceiling31))) / ((3 * b) * j))
def tierWidth32 : Q := ((3 * j) / (2 * degree32))
def ceiling32 : Q := (500000000000143123930468562189 / 500000000000000000000000000000)
theorem tierStep32 :
    (ceiling32 : Q) = (((down (grid * ((2 * tierWidth32) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling31 : Q) < (ceiling32 : Q) ∧
    (tierWidth32 : Q) > (1 : Q) ∧
    ((2 * tierWidth32) : Q) > (ceiling32 : Q) := by decide +kernel

def unitLoss32 : Q := (1 / ((3 * degree32) * b))
def point32 : Q := (((degree32 * tierWidth32) / 3) + unitLoss32)
def tierRaw32 : Q := (((b + (2 * xi)) + point32) + (unitLoss32 / ceiling31))
theorem tierRaw32Price :
    (tierRaw32 : Q) = (cap : Q) ∧
    ((cap - tierRaw32) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards32 :
    ((((((2 * tierWidth32) - ceiling32) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth32) - ceiling32) * b) - (unitLoss32 / ceiling31)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth32 * b) * (degree32 ^ 2)))) - 33) / (32 * (degree32 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth32 * b) / degree32) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree32 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree32) / 25) - point32) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree32) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth32) - ceiling32) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree33 : Q := ((2 * (1 + (1 / ceiling32))) / ((3 * b) * j))
def tierWidth33 : Q := ((3 * j) / (2 * degree33))
def ceiling33 : Q := (1000000000000339908233089158881 / 1000000000000000000000000000000)
theorem tierStep33 :
    (ceiling33 : Q) = (((down (grid * ((2 * tierWidth33) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling32 : Q) < (ceiling33 : Q) ∧
    (tierWidth33 : Q) > (1 : Q) ∧
    ((2 * tierWidth33) : Q) > (ceiling33 : Q) := by decide +kernel

def unitLoss33 : Q := (1 / ((3 * degree33) * b))
def point33 : Q := (((degree33 * tierWidth33) / 3) + unitLoss33)
def tierRaw33 : Q := (((b + (2 * xi)) + point33) + (unitLoss33 / ceiling32))
theorem tierRaw33Price :
    (tierRaw33 : Q) = (cap : Q) ∧
    ((cap - tierRaw33) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards33 :
    ((((((2 * tierWidth33) - ceiling33) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth33) - ceiling33) * b) - (unitLoss33 / ceiling32)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth33 * b) * (degree33 ^ 2)))) - 33) / (32 * (degree33 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth33 * b) / degree33) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree33 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree33) / 25) - point33) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree33) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth33) - ceiling33) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree34 : Q := ((2 * (1 + (1 / ceiling33))) / ((3 * b) * j))
def tierWidth34 : Q := ((3 * j) / (2 * degree34))
def ceiling34 : Q := (1000000000000403585778882334723 / 1000000000000000000000000000000)
theorem tierStep34 :
    (ceiling34 : Q) = (((down (grid * ((2 * tierWidth34) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling33 : Q) < (ceiling34 : Q) ∧
    (tierWidth34 : Q) > (1 : Q) ∧
    ((2 * tierWidth34) : Q) > (ceiling34 : Q) := by decide +kernel

def unitLoss34 : Q := (1 / ((3 * degree34) * b))
def point34 : Q := (((degree34 * tierWidth34) / 3) + unitLoss34)
def tierRaw34 : Q := (((b + (2 * xi)) + point34) + (unitLoss34 / ceiling33))
theorem tierRaw34Price :
    (tierRaw34 : Q) = (cap : Q) ∧
    ((cap - tierRaw34) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards34 :
    ((((((2 * tierWidth34) - ceiling34) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth34) - ceiling34) * b) - (unitLoss34 / ceiling33)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth34 * b) * (degree34 ^ 2)))) - 33) / (32 * (degree34 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth34 * b) / degree34) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree34 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree34) / 25) - point34) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree34) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth34) - ceiling34) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree35 : Q := ((2 * (1 + (1 / ceiling34))) / ((3 * b) * j))
def tierWidth35 : Q := ((3 * j) / (2 * degree35))
def ceiling35 : Q := (200000000000095830095458485277 / 200000000000000000000000000000)
theorem tierStep35 :
    (ceiling35 : Q) = (((down (grid * ((2 * tierWidth35) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling34 : Q) < (ceiling35 : Q) ∧
    (tierWidth35 : Q) > (1 : Q) ∧
    ((2 * tierWidth35) : Q) > (ceiling35 : Q) := by decide +kernel

def unitLoss35 : Q := (1 / ((3 * degree35) * b))
def point35 : Q := (((degree35 * tierWidth35) / 3) + unitLoss35)
def tierRaw35 : Q := (((b + (2 * xi)) + point35) + (unitLoss35 / ceiling34))
theorem tierRaw35Price :
    (tierRaw35 : Q) = (cap : Q) ∧
    ((cap - tierRaw35) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards35 :
    ((((((2 * tierWidth35) - ceiling35) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth35) - ceiling35) * b) - (unitLoss35 / ceiling34)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth35 * b) * (degree35 ^ 2)))) - 33) / (32 * (degree35 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth35 * b) / degree35) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree35 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree35) / 25) - point35) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree35) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth35) - ceiling35) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree36 : Q := ((2 * (1 + (1 / ceiling35))) / ((3 * b) * j))
def tierWidth36 : Q := ((3 * j) / (2 * degree36))
def ceiling36 : Q := (1000000000000568821389930200191 / 1000000000000000000000000000000)
theorem tierStep36 :
    (ceiling36 : Q) = (((down (grid * ((2 * tierWidth36) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling35 : Q) < (ceiling36 : Q) ∧
    (tierWidth36 : Q) > (1 : Q) ∧
    ((2 * tierWidth36) : Q) > (ceiling36 : Q) := by decide +kernel

def unitLoss36 : Q := (1 / ((3 * degree36) * b))
def point36 : Q := (((degree36 * tierWidth36) / 3) + unitLoss36)
def tierRaw36 : Q := (((b + (2 * xi)) + point36) + (unitLoss36 / ceiling35))
theorem tierRaw36Price :
    (tierRaw36 : Q) = (cap : Q) ∧
    ((cap - tierRaw36) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards36 :
    ((((((2 * tierWidth36) - ceiling36) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth36) - ceiling36) * b) - (unitLoss36 / ceiling35)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth36 * b) * (degree36 ^ 2)))) - 33) / (32 * (degree36 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth36 * b) / degree36) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree36 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree36) / 25) - point36) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree36) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth36) - ceiling36) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree37 : Q := ((2 * (1 + (1 / ceiling36))) / ((3 * b) * j))
def tierWidth37 : Q := ((3 * j) / (2 * degree37))
def ceiling37 : Q := (500000000000337615913423410911 / 500000000000000000000000000000)
theorem tierStep37 :
    (ceiling37 : Q) = (((down (grid * ((2 * tierWidth37) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling36 : Q) < (ceiling37 : Q) ∧
    (tierWidth37 : Q) > (1 : Q) ∧
    ((2 * tierWidth37) : Q) > (ceiling37 : Q) := by decide +kernel

def unitLoss37 : Q := (1 / ((3 * degree37) * b))
def point37 : Q := (((degree37 * tierWidth37) / 3) + unitLoss37)
def tierRaw37 : Q := (((b + (2 * xi)) + point37) + (unitLoss37 / ceiling36))
theorem tierRaw37Price :
    (tierRaw37 : Q) = (cap : Q) ∧
    ((cap - tierRaw37) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards37 :
    ((((((2 * tierWidth37) - ceiling37) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth37) - ceiling37) * b) - (unitLoss37 / ceiling36)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth37 * b) * (degree37 ^ 2)))) - 33) / (32 * (degree37 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth37 * b) / degree37) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree37 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree37) / 25) - point37) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree37) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth37) - ceiling37) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree38 : Q := ((2 * (1 + (1 / ceiling37))) / ((3 * b) * j))
def tierWidth38 : Q := ((3 * j) / (2 * degree38))
def ceiling38 : Q := (200000000000160301335463234737 / 200000000000000000000000000000)
theorem tierStep38 :
    (ceiling38 : Q) = (((down (grid * ((2 * tierWidth38) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling37 : Q) < (ceiling38 : Q) ∧
    (tierWidth38 : Q) > (1 : Q) ∧
    ((2 * tierWidth38) : Q) > (ceiling38 : Q) := by decide +kernel

def unitLoss38 : Q := (1 / ((3 * degree38) * b))
def point38 : Q := (((degree38 * tierWidth38) / 3) + unitLoss38)
def tierRaw38 : Q := (((b + (2 * xi)) + point38) + (unitLoss38 / ceiling37))
theorem tierRaw38Price :
    (tierRaw38 : Q) = (cap : Q) ∧
    ((cap - tierRaw38) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards38 :
    ((((((2 * tierWidth38) - ceiling38) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth38) - ceiling38) * b) - (unitLoss38 / ceiling37)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth38 * b) * (degree38 ^ 2)))) - 33) / (32 * (degree38 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth38 * b) / degree38) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree38 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree38) / 25) - point38) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree38) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth38) - ceiling38) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree39 : Q := ((2 * (1 + (1 / ceiling38))) / ((3 * b) * j))
def tierWidth39 : Q := ((3 * j) / (2 * degree39))
def ceiling39 : Q := (500000000000475677088259591427 / 500000000000000000000000000000)
theorem tierStep39 :
    (ceiling39 : Q) = (((down (grid * ((2 * tierWidth39) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling38 : Q) < (ceiling39 : Q) ∧
    (tierWidth39 : Q) > (1 : Q) ∧
    ((2 * tierWidth39) : Q) > (ceiling39 : Q) := by decide +kernel

def unitLoss39 : Q := (1 / ((3 * degree39) * b))
def point39 : Q := (((degree39 * tierWidth39) / 3) + unitLoss39)
def tierRaw39 : Q := (((b + (2 * xi)) + point39) + (unitLoss39 / ceiling38))
theorem tierRaw39Price :
    (tierRaw39 : Q) = (cap : Q) ∧
    ((cap - tierRaw39) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards39 :
    ((((((2 * tierWidth39) - ceiling39) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth39) - ceiling39) * b) - (unitLoss39 / ceiling38)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth39 * b) * (degree39 ^ 2)))) - 33) / (32 * (degree39 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth39 * b) / degree39) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree39 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree39) / 25) - point39) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree39) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth39) - ceiling39) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree40 : Q := ((2 * (1 + (1 / ceiling39))) / ((3 * b) * j))
def tierWidth40 : Q := ((3 * j) / (2 * degree40))
def ceiling40 : Q := (250000000000282293700746359287 / 250000000000000000000000000000)
theorem tierStep40 :
    (ceiling40 : Q) = (((down (grid * ((2 * tierWidth40) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling39 : Q) < (ceiling40 : Q) ∧
    (tierWidth40 : Q) > (1 : Q) ∧
    ((2 * tierWidth40) : Q) > (ceiling40 : Q) := by decide +kernel

def unitLoss40 : Q := (1 / ((3 * degree40) * b))
def point40 : Q := (((degree40 * tierWidth40) / 3) + unitLoss40)
def tierRaw40 : Q := (((b + (2 * xi)) + point40) + (unitLoss40 / ceiling39))
theorem tierRaw40Price :
    (tierRaw40 : Q) = (cap : Q) ∧
    ((cap - tierRaw40) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards40 :
    ((((((2 * tierWidth40) - ceiling40) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth40) - ceiling40) * b) - (unitLoss40 / ceiling39)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth40 * b) * (degree40 ^ 2)))) - 33) / (32 * (degree40 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth40 * b) / degree40) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree40 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree40) / 25) - point40) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree40) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth40) - ceiling40) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree41 : Q := ((2 * (1 + (1 / ceiling40))) / ((3 * b) * j))
def tierWidth41 : Q := ((3 * j) / (2 * degree41))
def ceiling41 : Q := (250000000000335047626178921619 / 250000000000000000000000000000)
theorem tierStep41 :
    (ceiling41 : Q) = (((down (grid * ((2 * tierWidth41) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling40 : Q) < (ceiling41 : Q) ∧
    (tierWidth41 : Q) > (1 : Q) ∧
    ((2 * tierWidth41) : Q) > (ceiling41 : Q) := by decide +kernel

def unitLoss41 : Q := (1 / ((3 * degree41) * b))
def point41 : Q := (((degree41 * tierWidth41) / 3) + unitLoss41)
def tierRaw41 : Q := (((b + (2 * xi)) + point41) + (unitLoss41 / ceiling40))
theorem tierRaw41Price :
    (tierRaw41 : Q) = (cap : Q) ∧
    ((cap - tierRaw41) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards41 :
    ((((((2 * tierWidth41) - ceiling41) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth41) - ceiling41) * b) - (unitLoss41 / ceiling40)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth41 * b) * (degree41 ^ 2)))) - 33) / (32 * (degree41 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth41 * b) / degree41) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree41 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree41) / 25) - point41) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree41) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth41) - ceiling41) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree42 : Q := ((2 * (1 + (1 / ceiling41))) / ((3 * b) * j))
def tierWidth42 : Q := ((3 * j) / (2 * degree42))
def ceiling42 : Q := (500000000000795299024444292027 / 500000000000000000000000000000)
theorem tierStep42 :
    (ceiling42 : Q) = (((down (grid * ((2 * tierWidth42) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling41 : Q) < (ceiling42 : Q) ∧
    (tierWidth42 : Q) > (1 : Q) ∧
    ((2 * tierWidth42) : Q) > (ceiling42 : Q) := by decide +kernel

def unitLoss42 : Q := (1 / ((3 * degree42) * b))
def point42 : Q := (((degree42 * tierWidth42) / 3) + unitLoss42)
def tierRaw42 : Q := (((b + (2 * xi)) + point42) + (unitLoss42 / ceiling41))
theorem tierRaw42Price :
    (tierRaw42 : Q) = (cap : Q) ∧
    ((cap - tierRaw42) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards42 :
    ((((((2 * tierWidth42) - ceiling42) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth42) - ceiling42) * b) - (unitLoss42 / ceiling41)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth42 * b) * (degree42 ^ 2)))) - 33) / (32 * (degree42 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth42 * b) / degree42) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree42 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree42) / 25) - point42) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree42) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth42) - ceiling42) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree43 : Q := ((2 * (1 + (1 / ceiling42))) / ((3 * b) * j))
def tierWidth43 : Q := ((3 * j) / (2 * degree43))
def ceiling43 : Q := (1000000000001887750998477351591 / 1000000000000000000000000000000)
theorem tierStep43 :
    (ceiling43 : Q) = (((down (grid * ((2 * tierWidth43) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling42 : Q) < (ceiling43 : Q) ∧
    (tierWidth43 : Q) > (1 : Q) ∧
    ((2 * tierWidth43) : Q) > (ceiling43 : Q) := by decide +kernel

def unitLoss43 : Q := (1 / ((3 * degree43) * b))
def point43 : Q := (((degree43 * tierWidth43) / 3) + unitLoss43)
def tierRaw43 : Q := (((b + (2 * xi)) + point43) + (unitLoss43 / ceiling42))
theorem tierRaw43Price :
    (tierRaw43 : Q) = (cap : Q) ∧
    ((cap - tierRaw43) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards43 :
    ((((((2 * tierWidth43) - ceiling43) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth43) - ceiling43) * b) - (unitLoss43 / ceiling42)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth43 * b) * (degree43 ^ 2)))) - 33) / (32 * (degree43 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth43 * b) / degree43) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree43 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree43) / 25) - point43) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree43) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth43) - ceiling43) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree44 : Q := ((2 * (1 + (1 / ceiling43))) / ((3 * b) * j))
def tierWidth44 : Q := ((3 * j) / (2 * degree44))
def ceiling44 : Q := (200000000000448075131954150589 / 200000000000000000000000000000)
theorem tierStep44 :
    (ceiling44 : Q) = (((down (grid * ((2 * tierWidth44) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling43 : Q) < (ceiling44 : Q) ∧
    (tierWidth44 : Q) > (1 : Q) ∧
    ((2 * tierWidth44) : Q) > (ceiling44 : Q) := by decide +kernel

def unitLoss44 : Q := (1 / ((3 * degree44) * b))
def point44 : Q := (((degree44 * tierWidth44) / 3) + unitLoss44)
def tierRaw44 : Q := (((b + (2 * xi)) + point44) + (unitLoss44 / ceiling43))
theorem tierRaw44Price :
    (tierRaw44 : Q) = (cap : Q) ∧
    ((cap - tierRaw44) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards44 :
    ((((((2 * tierWidth44) - ceiling44) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth44) - ceiling44) * b) - (unitLoss44 / ceiling43)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth44 * b) * (degree44 ^ 2)))) - 33) / (32 * (degree44 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth44 * b) / degree44) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree44 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree44) / 25) - point44) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree44) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth44) - ceiling44) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree45 : Q := ((2 * (1 + (1 / ceiling44))) / ((3 * b) * j))
def tierWidth45 : Q := ((3 * j) / (2 * degree45))
def ceiling45 : Q := (200000000000531765468479045627 / 200000000000000000000000000000)
theorem tierStep45 :
    (ceiling45 : Q) = (((down (grid * ((2 * tierWidth45) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling44 : Q) < (ceiling45 : Q) ∧
    (tierWidth45 : Q) > (1 : Q) ∧
    ((2 * tierWidth45) : Q) > (ceiling45 : Q) := by decide +kernel

def unitLoss45 : Q := (1 / ((3 * degree45) * b))
def point45 : Q := (((degree45 * tierWidth45) / 3) + unitLoss45)
def tierRaw45 : Q := (((b + (2 * xi)) + point45) + (unitLoss45 / ceiling44))
theorem tierRaw45Price :
    (tierRaw45 : Q) = (cap : Q) ∧
    ((cap - tierRaw45) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards45 :
    ((((((2 * tierWidth45) - ceiling45) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth45) - ceiling45) * b) - (unitLoss45 / ceiling44)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth45 * b) * (degree45 ^ 2)))) - 33) / (32 * (degree45 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth45 * b) / degree45) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree45 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree45) / 25) - point45) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree45) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth45) - ceiling45) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree46 : Q := ((2 * (1 + (1 / ceiling45))) / ((3 * b) * j))
def tierWidth46 : Q := ((3 * j) / (2 * degree46))
def ceiling46 : Q := (200000000000631078891453449303 / 200000000000000000000000000000)
theorem tierStep46 :
    (ceiling46 : Q) = (((down (grid * ((2 * tierWidth46) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling45 : Q) < (ceiling46 : Q) ∧
    (tierWidth46 : Q) > (1 : Q) ∧
    ((2 * tierWidth46) : Q) > (ceiling46 : Q) := by decide +kernel

def unitLoss46 : Q := (1 / ((3 * degree46) * b))
def point46 : Q := (((degree46 * tierWidth46) / 3) + unitLoss46)
def tierRaw46 : Q := (((b + (2 * xi)) + point46) + (unitLoss46 / ceiling45))
theorem tierRaw46Price :
    (tierRaw46 : Q) = (cap : Q) ∧
    ((cap - tierRaw46) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards46 :
    ((((((2 * tierWidth46) - ceiling46) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth46) - ceiling46) * b) - (unitLoss46 / ceiling45)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth46 * b) * (degree46 ^ 2)))) - 33) / (32 * (degree46 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth46 * b) / degree46) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree46 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree46) / 25) - point46) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree46) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth46) - ceiling46) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree47 : Q := ((2 * (1 + (1 / ceiling46))) / ((3 * b) * j))
def tierWidth47 : Q := ((3 * j) / (2 * degree47))
def ceiling47 : Q := (500000000001872329691365875053 / 500000000000000000000000000000)
theorem tierStep47 :
    (ceiling47 : Q) = (((down (grid * ((2 * tierWidth47) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling46 : Q) < (ceiling47 : Q) ∧
    (tierWidth47 : Q) > (1 : Q) ∧
    ((2 * tierWidth47) : Q) > (ceiling47 : Q) := by decide +kernel

def unitLoss47 : Q := (1 / ((3 * degree47) * b))
def point47 : Q := (((degree47 * tierWidth47) / 3) + unitLoss47)
def tierRaw47 : Q := (((b + (2 * xi)) + point47) + (unitLoss47 / ceiling46))
theorem tierRaw47Price :
    (tierRaw47 : Q) = (cap : Q) ∧
    ((cap - tierRaw47) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards47 :
    ((((((2 * tierWidth47) - ceiling47) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth47) - ceiling47) * b) - (unitLoss47 / ceiling46)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth47 * b) * (degree47 ^ 2)))) - 33) / (32 * (degree47 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth47 * b) / degree47) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree47 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree47) / 25) - point47) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree47) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth47) - ceiling47) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree48 : Q := ((2 * (1 + (1 / ceiling47))) / ((3 * b) * j))
def tierWidth48 : Q := ((3 * j) / (2 * degree48))
def ceiling48 : Q := (1000000000004443926696218652713 / 1000000000000000000000000000000)
theorem tierStep48 :
    (ceiling48 : Q) = (((down (grid * ((2 * tierWidth48) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling47 : Q) < (ceiling48 : Q) ∧
    (tierWidth48 : Q) > (1 : Q) ∧
    ((2 * tierWidth48) : Q) > (ceiling48 : Q) := by decide +kernel

def unitLoss48 : Q := (1 / ((3 * degree48) * b))
def point48 : Q := (((degree48 * tierWidth48) / 3) + unitLoss48)
def tierRaw48 : Q := (((b + (2 * xi)) + point48) + (unitLoss48 / ceiling47))
theorem tierRaw48Price :
    (tierRaw48 : Q) = (cap : Q) ∧
    ((cap - tierRaw48) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards48 :
    ((((((2 * tierWidth48) - ceiling48) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth48) - ceiling48) * b) - (unitLoss48 / ceiling47)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth48 * b) * (degree48 ^ 2)))) - 33) / (32 * (degree48 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth48 * b) / degree48) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree48 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree48) / 25) - point48) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree48) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth48) - ceiling48) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree49 : Q := ((2 * (1 + (1 / ceiling48))) / ((3 * b) * j))
def tierWidth49 : Q := ((3 * j) / (2 * degree49))
def ceiling49 : Q := (1000000000005273731347030726509 / 1000000000000000000000000000000)
theorem tierStep49 :
    (ceiling49 : Q) = (((down (grid * ((2 * tierWidth49) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling48 : Q) < (ceiling49 : Q) ∧
    (tierWidth49 : Q) > (1 : Q) ∧
    ((2 * tierWidth49) : Q) > (ceiling49 : Q) := by decide +kernel

def unitLoss49 : Q := (1 / ((3 * degree49) * b))
def point49 : Q := (((degree49 * tierWidth49) / 3) + unitLoss49)
def tierRaw49 : Q := (((b + (2 * xi)) + point49) + (unitLoss49 / ceiling48))
theorem tierRaw49Price :
    (tierRaw49 : Q) = (cap : Q) ∧
    ((cap - tierRaw49) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards49 :
    ((((((2 * tierWidth49) - ceiling49) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth49) - ceiling49) * b) - (unitLoss49 / ceiling48)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth49 * b) * (degree49 ^ 2)))) - 33) / (32 * (degree49 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth49 * b) / degree49) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree49 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree49) / 25) - point49) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree49) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth49) - ceiling49) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree50 : Q := ((2 * (1 + (1 / ceiling49))) / ((3 * b) * j))
def tierWidth50 : Q := ((3 * j) / (2 * degree50))
def ceiling50 : Q := (500000000003129220846728903159 / 500000000000000000000000000000)
theorem tierStep50 :
    (ceiling50 : Q) = (((down (grid * ((2 * tierWidth50) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling49 : Q) < (ceiling50 : Q) ∧
    (tierWidth50 : Q) > (1 : Q) ∧
    ((2 * tierWidth50) : Q) > (ceiling50 : Q) := by decide +kernel

def unitLoss50 : Q := (1 / ((3 * degree50) * b))
def point50 : Q := (((degree50 * tierWidth50) / 3) + unitLoss50)
def tierRaw50 : Q := (((b + (2 * xi)) + point50) + (unitLoss50 / ceiling49))
theorem tierRaw50Price :
    (tierRaw50 : Q) = (cap : Q) ∧
    ((cap - tierRaw50) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards50 :
    ((((((2 * tierWidth50) - ceiling50) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth50) - ceiling50) * b) - (unitLoss50 / ceiling49)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth50 * b) * (degree50 ^ 2)))) - 33) / (32 * (degree50 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth50 * b) / degree50) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree50 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree50) / 25) - point50) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree50) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth50) - ceiling50) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree51 : Q := ((2 * (1 + (1 / ceiling50))) / ((3 * b) * j))
def tierWidth51 : Q := ((3 * j) / (2 * degree51))
def ceiling51 : Q := (1000000000007426975113234044537 / 1000000000000000000000000000000)
theorem tierStep51 :
    (ceiling51 : Q) = (((down (grid * ((2 * tierWidth51) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling50 : Q) < (ceiling51 : Q) ∧
    (tierWidth51 : Q) > (1 : Q) ∧
    ((2 * tierWidth51) : Q) > (ceiling51 : Q) := by decide +kernel

def unitLoss51 : Q := (1 / ((3 * degree51) * b))
def point51 : Q := (((degree51 * tierWidth51) / 3) + unitLoss51)
def tierRaw51 : Q := (((b + (2 * xi)) + point51) + (unitLoss51 / ceiling50))
theorem tierRaw51Price :
    (tierRaw51 : Q) = (cap : Q) ∧
    ((cap - tierRaw51) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards51 :
    ((((((2 * tierWidth51) - ceiling51) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth51) - ceiling51) * b) - (unitLoss51 / ceiling50)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth51 * b) * (degree51 ^ 2)))) - 33) / (32 * (degree51 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth51 * b) / degree51) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree51 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree51) / 25) - point51) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree51) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth51) - ceiling51) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree52 : Q := ((2 * (1 + (1 / ceiling51))) / ((3 * b) * j))
def tierWidth52 : Q := ((3 * j) / (2 * degree52))
def ceiling52 : Q := (500000000004406823601113228067 / 500000000000000000000000000000)
theorem tierStep52 :
    (ceiling52 : Q) = (((down (grid * ((2 * tierWidth52) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling51 : Q) < (ceiling52 : Q) ∧
    (tierWidth52 : Q) > (1 : Q) ∧
    ((2 * tierWidth52) : Q) > (ceiling52 : Q) := by decide +kernel

def unitLoss52 : Q := (1 / ((3 * degree52) * b))
def point52 : Q := (((degree52 * tierWidth52) / 3) + unitLoss52)
def tierRaw52 : Q := (((b + (2 * xi)) + point52) + (unitLoss52 / ceiling51))
theorem tierRaw52Price :
    (tierRaw52 : Q) = (cap : Q) ∧
    ((cap - tierRaw52) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards52 :
    ((((((2 * tierWidth52) - ceiling52) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth52) - ceiling52) * b) - (unitLoss52 / ceiling51)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth52 * b) * (degree52 ^ 2)))) - 33) / (32 * (degree52 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth52 * b) / degree52) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree52 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree52) / 25) - point52) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree52) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth52) - ceiling52) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree53 : Q := ((2 * (1 + (1 / ceiling52))) / ((3 * b) * j))
def tierWidth53 : Q := ((3 * j) / (2 * degree53))
def ceiling53 : Q := (125000000001307397437405709977 / 125000000000000000000000000000)
theorem tierStep53 :
    (ceiling53 : Q) = (((down (grid * ((2 * tierWidth53) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling52 : Q) < (ceiling53 : Q) ∧
    (tierWidth53 : Q) > (1 : Q) ∧
    ((2 * tierWidth53) : Q) > (ceiling53 : Q) := by decide +kernel

def unitLoss53 : Q := (1 / ((3 * degree53) * b))
def point53 : Q := (((degree53 * tierWidth53) / 3) + unitLoss53)
def tierRaw53 : Q := (((b + (2 * xi)) + point53) + (unitLoss53 / ceiling52))
theorem tierRaw53Price :
    (tierRaw53 : Q) = (cap : Q) ∧
    ((cap - tierRaw53) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards53 :
    ((((((2 * tierWidth53) - ceiling53) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth53) - ceiling53) * b) - (unitLoss53 / ceiling52)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth53 * b) * (degree53 ^ 2)))) - 33) / (32 * (degree53 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth53 * b) / degree53) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree53 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree53) / 25) - point53) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree53) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth53) - ceiling53) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree54 : Q := ((2 * (1 + (1 / ceiling53))) / ((3 * b) * j))
def tierWidth54 : Q := ((3 * j) / (2 * degree54))
def ceiling54 : Q := (8000000000099295162641665061 / 8000000000000000000000000000)
theorem tierStep54 :
    (ceiling54 : Q) = (((down (grid * ((2 * tierWidth54) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling53 : Q) < (ceiling54 : Q) ∧
    (tierWidth54 : Q) > (1 : Q) ∧
    ((2 * tierWidth54) : Q) > (ceiling54 : Q) := by decide +kernel

def unitLoss54 : Q := (1 / ((3 * degree54) * b))
def point54 : Q := (((degree54 * tierWidth54) / 3) + unitLoss54)
def tierRaw54 : Q := (((b + (2 * xi)) + point54) + (unitLoss54 / ceiling53))
theorem tierRaw54Price :
    (tierRaw54 : Q) = (cap : Q) ∧
    ((cap - tierRaw54) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards54 :
    ((((((2 * tierWidth54) - ceiling54) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth54) - ceiling54) * b) - (unitLoss54 / ceiling53)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth54 * b) * (degree54 ^ 2)))) - 33) / (32 * (degree54 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth54 * b) / degree54) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree54 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree54) / 25) - point54) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree54) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth54) - ceiling54) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree55 : Q := ((2 * (1 + (1 / ceiling54))) / ((3 * b) * j))
def tierWidth55 : Q := ((3 * j) / (2 * degree55))
def ceiling55 : Q := (250000000003682284722315744731 / 250000000000000000000000000000)
theorem tierStep55 :
    (ceiling55 : Q) = (((down (grid * ((2 * tierWidth55) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling54 : Q) < (ceiling55 : Q) ∧
    (tierWidth55 : Q) > (1 : Q) ∧
    ((2 * tierWidth55) : Q) > (ceiling55 : Q) := by decide +kernel

def unitLoss55 : Q := (1 / ((3 * degree55) * b))
def point55 : Q := (((degree55 * tierWidth55) / 3) + unitLoss55)
def tierRaw55 : Q := (((b + (2 * xi)) + point55) + (unitLoss55 / ceiling54))
theorem tierRaw55Price :
    (tierRaw55 : Q) = (cap : Q) ∧
    ((cap - tierRaw55) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards55 :
    ((((((2 * tierWidth55) - ceiling55) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth55) - ceiling55) * b) - (unitLoss55 / ceiling54)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth55 * b) * (degree55 ^ 2)))) - 33) / (32 * (degree55 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth55 * b) / degree55) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree55 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree55) / 25) - point55) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree55) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth55) - ceiling55) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree56 : Q := ((2 * (1 + (1 / ceiling55))) / ((3 * b) * j))
def tierWidth56 : Q := ((3 * j) / (2 * degree56))
def ceiling56 : Q := (200000000003495791846031746523 / 200000000000000000000000000000)
theorem tierStep56 :
    (ceiling56 : Q) = (((down (grid * ((2 * tierWidth56) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling55 : Q) < (ceiling56 : Q) ∧
    (tierWidth56 : Q) > (1 : Q) ∧
    ((2 * tierWidth56) : Q) > (ceiling56 : Q) := by decide +kernel

def unitLoss56 : Q := (1 / ((3 * degree56) * b))
def point56 : Q := (((degree56 * tierWidth56) / 3) + unitLoss56)
def tierRaw56 : Q := (((b + (2 * xi)) + point56) + (unitLoss56 / ceiling55))
theorem tierRaw56Price :
    (tierRaw56 : Q) = (cap : Q) ∧
    ((cap - tierRaw56) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards56 :
    ((((((2 * tierWidth56) - ceiling56) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth56) - ceiling56) * b) - (unitLoss56 / ceiling55)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth56 * b) * (degree56 ^ 2)))) - 33) / (32 * (degree56 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth56 * b) / degree56) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree56 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree56) / 25) - point56) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree56) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth56) - ceiling56) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree57 : Q := ((2 * (1 + (1 / ceiling56))) / ((3 * b) * j))
def tierWidth57 : Q := ((3 * j) / (2 * degree57))
def ceiling57 : Q := (1000000000020742108620578900373 / 1000000000000000000000000000000)
theorem tierStep57 :
    (ceiling57 : Q) = (((down (grid * ((2 * tierWidth57) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling56 : Q) < (ceiling57 : Q) ∧
    (tierWidth57 : Q) > (1 : Q) ∧
    ((2 * tierWidth57) : Q) > (ceiling57 : Q) := by decide +kernel

def unitLoss57 : Q := (1 / ((3 * degree57) * b))
def point57 : Q := (((degree57 * tierWidth57) / 3) + unitLoss57)
def tierRaw57 : Q := (((b + (2 * xi)) + point57) + (unitLoss57 / ceiling56))
theorem tierRaw57Price :
    (tierRaw57 : Q) = (cap : Q) ∧
    ((cap - tierRaw57) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards57 :
    ((((((2 * tierWidth57) - ceiling57) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth57) - ceiling57) * b) - (unitLoss57 / ceiling56)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth57 * b) * (degree57 ^ 2)))) - 33) / (32 * (degree57 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth57 * b) / degree57) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree57 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree57) / 25) - point57) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree57) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth57) - ceiling57) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree58 : Q := ((2 * (1 + (1 / ceiling57))) / ((3 * b) * j))
def tierWidth58 : Q := ((3 * j) / (2 * degree58))
def ceiling58 : Q := (1000000000024614413943878264417 / 1000000000000000000000000000000)
theorem tierStep58 :
    (ceiling58 : Q) = (((down (grid * ((2 * tierWidth58) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling57 : Q) < (ceiling58 : Q) ∧
    (tierWidth58 : Q) > (1 : Q) ∧
    ((2 * tierWidth58) : Q) > (ceiling58 : Q) := by decide +kernel

def unitLoss58 : Q := (1 / ((3 * degree58) * b))
def point58 : Q := (((degree58 * tierWidth58) / 3) + unitLoss58)
def tierRaw58 : Q := (((b + (2 * xi)) + point58) + (unitLoss58 / ceiling57))
theorem tierRaw58Price :
    (tierRaw58 : Q) = (cap : Q) ∧
    ((cap - tierRaw58) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards58 :
    ((((((2 * tierWidth58) - ceiling58) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth58) - ceiling58) * b) - (unitLoss58 / ceiling57)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth58 * b) * (degree58 ^ 2)))) - 33) / (32 * (degree58 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth58 * b) / degree58) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree58 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree58) / 25) - point58) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree58) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth58) - ceiling58) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree59 : Q := ((2 * (1 + (1 / ceiling58))) / ((3 * b) * j))
def tierWidth59 : Q := ((3 * j) / (2 * degree59))
def ceiling59 : Q := (1000000000029209590787702858657 / 1000000000000000000000000000000)
theorem tierStep59 :
    (ceiling59 : Q) = (((down (grid * ((2 * tierWidth59) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling58 : Q) < (ceiling59 : Q) ∧
    (tierWidth59 : Q) > (1 : Q) ∧
    ((2 * tierWidth59) : Q) > (ceiling59 : Q) := by decide +kernel

def unitLoss59 : Q := (1 / ((3 * degree59) * b))
def point59 : Q := (((degree59 * tierWidth59) / 3) + unitLoss59)
def tierRaw59 : Q := (((b + (2 * xi)) + point59) + (unitLoss59 / ceiling58))
theorem tierRaw59Price :
    (tierRaw59 : Q) = (cap : Q) ∧
    ((cap - tierRaw59) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards59 :
    ((((((2 * tierWidth59) - ceiling59) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth59) - ceiling59) * b) - (unitLoss59 / ceiling58)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth59 * b) * (degree59 ^ 2)))) - 33) / (32 * (degree59 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth59 * b) / degree59) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree59 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree59) / 25) - point59) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree59) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth59) - ceiling59) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree60 : Q := ((2 * (1 + (1 / ceiling59))) / ((3 * b) * j))
def tierWidth60 : Q := ((3 * j) / (2 * degree60))
def ceiling60 : Q := (500000000017331291429543800197 / 500000000000000000000000000000)
theorem tierStep60 :
    (ceiling60 : Q) = (((down (grid * ((2 * tierWidth60) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling59 : Q) < (ceiling60 : Q) ∧
    (tierWidth60 : Q) > (1 : Q) ∧
    ((2 * tierWidth60) : Q) > (ceiling60 : Q) := by decide +kernel

def unitLoss60 : Q := (1 / ((3 * degree60) * b))
def point60 : Q := (((degree60 * tierWidth60) / 3) + unitLoss60)
def tierRaw60 : Q := (((b + (2 * xi)) + point60) + (unitLoss60 / ceiling59))
theorem tierRaw60Price :
    (tierRaw60 : Q) = (cap : Q) ∧
    ((cap - tierRaw60) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards60 :
    ((((((2 * tierWidth60) - ceiling60) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth60) - ceiling60) * b) - (unitLoss60 / ceiling59)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth60 * b) * (degree60 ^ 2)))) - 33) / (32 * (degree60 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth60 * b) / degree60) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree60 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree60) / 25) - point60) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree60) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth60) - ceiling60) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree61 : Q := ((2 * (1 + (1 / ceiling60))) / ((3 * b) * j))
def tierWidth61 : Q := ((3 * j) / (2 * degree61))
def ceiling61 : Q := (500000000020566762396281038683 / 500000000000000000000000000000)
theorem tierStep61 :
    (ceiling61 : Q) = (((down (grid * ((2 * tierWidth61) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling60 : Q) < (ceiling61 : Q) ∧
    (tierWidth61 : Q) > (1 : Q) ∧
    ((2 * tierWidth61) : Q) > (ceiling61 : Q) := by decide +kernel

def unitLoss61 : Q := (1 / ((3 * degree61) * b))
def point61 : Q := (((degree61 * tierWidth61) / 3) + unitLoss61)
def tierRaw61 : Q := (((b + (2 * xi)) + point61) + (unitLoss61 / ceiling60))
theorem tierRaw61Price :
    (tierRaw61 : Q) = (cap : Q) ∧
    ((cap - tierRaw61) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards61 :
    ((((((2 * tierWidth61) - ceiling61) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth61) - ceiling61) * b) - (unitLoss61 / ceiling60)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth61 * b) * (degree61 ^ 2)))) - 33) / (32 * (degree61 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth61 * b) / degree61) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree61 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree61) / 25) - point61) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree61) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth61) - ceiling61) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree62 : Q := ((2 * (1 + (1 / ceiling61))) / ((3 * b) * j))
def tierWidth62 : Q := ((3 * j) / (2 * degree62))
def ceiling62 : Q := (1000000000048812444724590409741 / 1000000000000000000000000000000)
theorem tierStep62 :
    (ceiling62 : Q) = (((down (grid * ((2 * tierWidth62) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling61 : Q) < (ceiling62 : Q) ∧
    (tierWidth62 : Q) > (1 : Q) ∧
    ((2 * tierWidth62) : Q) > (ceiling62 : Q) := by decide +kernel

def unitLoss62 : Q := (1 / ((3 * degree62) * b))
def point62 : Q := (((degree62 * tierWidth62) / 3) + unitLoss62)
def tierRaw62 : Q := (((b + (2 * xi)) + point62) + (unitLoss62 / ceiling61))
theorem tierRaw62Price :
    (tierRaw62 : Q) = (cap : Q) ∧
    ((cap - tierRaw62) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards62 :
    ((((((2 * tierWidth62) - ceiling62) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth62) - ceiling62) * b) - (unitLoss62 / ceiling61)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth62 * b) * (degree62 ^ 2)))) - 33) / (32 * (degree62 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth62 * b) / degree62) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree62 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree62) / 25) - point62) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree62) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth62) - ceiling62) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree63 : Q := ((2 * (1 + (1 / ceiling62))) / ((3 * b) * j))
def tierWidth63 : Q := ((3 * j) / (2 * degree63))
def ceiling63 : Q := (500000000028962422365964841083 / 500000000000000000000000000000)
theorem tierStep63 :
    (ceiling63 : Q) = (((down (grid * ((2 * tierWidth63) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling62 : Q) < (ceiling63 : Q) ∧
    (tierWidth63 : Q) > (1 : Q) ∧
    ((2 * tierWidth63) : Q) > (ceiling63 : Q) := by decide +kernel

def unitLoss63 : Q := (1 / ((3 * degree63) * b))
def point63 : Q := (((degree63 * tierWidth63) / 3) + unitLoss63)
def tierRaw63 : Q := (((b + (2 * xi)) + point63) + (unitLoss63 / ceiling62))
theorem tierRaw63Price :
    (tierRaw63 : Q) = (cap : Q) ∧
    ((cap - tierRaw63) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards63 :
    ((((((2 * tierWidth63) - ceiling63) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth63) - ceiling63) * b) - (unitLoss63 / ceiling62)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth63 * b) * (degree63 ^ 2)))) - 33) / (32 * (degree63 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth63 * b) / degree63) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree63 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree63) / 25) - point63) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree63) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth63) - ceiling63) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree64 : Q := ((2 * (1 + (1 / ceiling63))) / ((3 * b) * j))
def tierWidth64 : Q := ((3 * j) / (2 * degree64))
def ceiling64 : Q := (500000000034369161505587977083 / 500000000000000000000000000000)
theorem tierStep64 :
    (ceiling64 : Q) = (((down (grid * ((2 * tierWidth64) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling63 : Q) < (ceiling64 : Q) ∧
    (tierWidth64 : Q) > (1 : Q) ∧
    ((2 * tierWidth64) : Q) > (ceiling64 : Q) := by decide +kernel

def unitLoss64 : Q := (1 / ((3 * degree64) * b))
def point64 : Q := (((degree64 * tierWidth64) / 3) + unitLoss64)
def tierRaw64 : Q := (((b + (2 * xi)) + point64) + (unitLoss64 / ceiling63))
theorem tierRaw64Price :
    (tierRaw64 : Q) = (cap : Q) ∧
    ((cap - tierRaw64) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards64 :
    ((((((2 * tierWidth64) - ceiling64) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth64) - ceiling64) * b) - (unitLoss64 / ceiling63)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth64 * b) * (degree64 ^ 2)))) - 33) / (32 * (degree64 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth64 * b) / degree64) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree64 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree64) / 25) - point64) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree64) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth64) - ceiling64) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree65 : Q := ((2 * (1 + (1 / ceiling64))) / ((3 * b) * j))
def tierWidth65 : Q := ((3 * j) / (2 * degree65))
def ceiling65 : Q := (1000000000081570432268933250873 / 1000000000000000000000000000000)
theorem tierStep65 :
    (ceiling65 : Q) = (((down (grid * ((2 * tierWidth65) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling64 : Q) < (ceiling65 : Q) ∧
    (tierWidth65 : Q) > (1 : Q) ∧
    ((2 * tierWidth65) : Q) > (ceiling65 : Q) := by decide +kernel

def unitLoss65 : Q := (1 / ((3 * degree65) * b))
def point65 : Q := (((degree65 * tierWidth65) / 3) + unitLoss65)
def tierRaw65 : Q := (((b + (2 * xi)) + point65) + (unitLoss65 / ceiling64))
theorem tierRaw65Price :
    (tierRaw65 : Q) = (cap : Q) ∧
    ((cap - tierRaw65) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards65 :
    ((((((2 * tierWidth65) - ceiling65) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth65) - ceiling65) * b) - (unitLoss65 / ceiling64)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth65 * b) * (degree65 ^ 2)))) - 33) / (32 * (degree65 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth65 * b) / degree65) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree65 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree65) / 25) - point65) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree65) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth65) - ceiling65) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree66 : Q := ((2 * (1 + (1 / ceiling65))) / ((3 * b) * j))
def tierWidth66 : Q := ((3 * j) / (2 * degree66))
def ceiling66 : Q := (50000000004839900254753514973 / 50000000000000000000000000000)
theorem tierStep66 :
    (ceiling66 : Q) = (((down (grid * ((2 * tierWidth66) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling65 : Q) < (ceiling66 : Q) ∧
    (tierWidth66 : Q) > (1 : Q) ∧
    ((2 * tierWidth66) : Q) > (ceiling66 : Q) := by decide +kernel

def unitLoss66 : Q := (1 / ((3 * degree66) * b))
def point66 : Q := (((degree66 * tierWidth66) / 3) + unitLoss66)
def tierRaw66 : Q := (((b + (2 * xi)) + point66) + (unitLoss66 / ceiling65))
theorem tierRaw66Price :
    (tierRaw66 : Q) = (cap : Q) ∧
    ((cap - tierRaw66) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards66 :
    ((((((2 * tierWidth66) - ceiling66) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth66) - ceiling66) * b) - (unitLoss66 / ceiling65)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth66 * b) * (degree66 ^ 2)))) - 33) / (32 * (degree66 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth66 * b) / degree66) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree66 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree66) / 25) - point66) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree66) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth66) - ceiling66) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree67 : Q := ((2 * (1 + (1 / ceiling66))) / ((3 * b) * j))
def tierWidth67 : Q := ((3 * j) / (2 * degree67))
def ceiling67 : Q := (1000000000114868220171510535963 / 1000000000000000000000000000000)
theorem tierStep67 :
    (ceiling67 : Q) = (((down (grid * ((2 * tierWidth67) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling66 : Q) < (ceiling67 : Q) ∧
    (tierWidth67 : Q) > (1 : Q) ∧
    ((2 * tierWidth67) : Q) > (ceiling67 : Q) := by decide +kernel

def unitLoss67 : Q := (1 / ((3 * degree67) * b))
def point67 : Q := (((degree67 * tierWidth67) / 3) + unitLoss67)
def tierRaw67 : Q := (((b + (2 * xi)) + point67) + (unitLoss67 / ceiling66))
theorem tierRaw67Price :
    (tierRaw67 : Q) = (cap : Q) ∧
    ((cap - tierRaw67) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards67 :
    ((((((2 * tierWidth67) - ceiling67) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth67) - ceiling67) * b) - (unitLoss67 / ceiling66)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth67 * b) * (degree67 ^ 2)))) - 33) / (32 * (degree67 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth67 * b) / degree67) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree67 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree67) / 25) - point67) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree67) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth67) - ceiling67) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree68 : Q := ((2 * (1 + (1 / ceiling67))) / ((3 * b) * j))
def tierWidth68 : Q := ((3 * j) / (2 * degree68))
def ceiling68 : Q := (15625000002129870848297437027 / 15625000000000000000000000000)
theorem tierStep68 :
    (ceiling68 : Q) = (((down (grid * ((2 * tierWidth68) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling67 : Q) < (ceiling68 : Q) ∧
    (tierWidth68 : Q) > (1 : Q) ∧
    ((2 * tierWidth68) : Q) > (ceiling68 : Q) := by decide +kernel

def unitLoss68 : Q := (1 / ((3 * degree68) * b))
def point68 : Q := (((degree68 * tierWidth68) / 3) + unitLoss68)
def tierRaw68 : Q := (((b + (2 * xi)) + point68) + (unitLoss68 / ceiling67))
theorem tierRaw68Price :
    (tierRaw68 : Q) = (cap : Q) ∧
    ((cap - tierRaw68) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards68 :
    ((((((2 * tierWidth68) - ceiling68) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth68) - ceiling68) * b) - (unitLoss68 / ceiling67)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth68 * b) * (degree68 ^ 2)))) - 33) / (32 * (degree68 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth68 * b) / degree68) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree68 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree68) / 25) - point68) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree68) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth68) - ceiling68) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree69 : Q := ((2 * (1 + (1 / ceiling68))) / ((3 * b) * j))
def tierWidth69 : Q := ((3 * j) / (2 * degree69))
def ceiling69 : Q := (1000000000161758265825943720619 / 1000000000000000000000000000000)
theorem tierStep69 :
    (ceiling69 : Q) = (((down (grid * ((2 * tierWidth69) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling68 : Q) < (ceiling69 : Q) ∧
    (tierWidth69 : Q) > (1 : Q) ∧
    ((2 * tierWidth69) : Q) > (ceiling69 : Q) := by decide +kernel

def unitLoss69 : Q := (1 / ((3 * degree69) * b))
def point69 : Q := (((degree69 * tierWidth69) / 3) + unitLoss69)
def tierRaw69 : Q := (((b + (2 * xi)) + point69) + (unitLoss69 / ceiling68))
theorem tierRaw69Price :
    (tierRaw69 : Q) = (cap : Q) ∧
    ((cap - tierRaw69) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards69 :
    ((((((2 * tierWidth69) - ceiling69) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth69) - ceiling69) * b) - (unitLoss69 / ceiling68)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth69 * b) * (degree69 ^ 2)))) - 33) / (32 * (degree69 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth69 * b) / degree69) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree69 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree69) / 25) - point69) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree69) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth69) - ceiling69) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree70 : Q := ((2 * (1 + (1 / ceiling69))) / ((3 * b) * j))
def tierWidth70 : Q := ((3 * j) / (2 * degree70))
def ceiling70 : Q := (250000000047988771819149264779 / 250000000000000000000000000000)
theorem tierStep70 :
    (ceiling70 : Q) = (((down (grid * ((2 * tierWidth70) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling69 : Q) < (ceiling70 : Q) ∧
    (tierWidth70 : Q) > (1 : Q) ∧
    ((2 * tierWidth70) : Q) > (ceiling70 : Q) := by decide +kernel

def unitLoss70 : Q := (1 / ((3 * degree70) * b))
def point70 : Q := (((degree70 * tierWidth70) / 3) + unitLoss70)
def tierRaw70 : Q := (((b + (2 * xi)) + point70) + (unitLoss70 / ceiling69))
theorem tierRaw70Price :
    (tierRaw70 : Q) = (cap : Q) ∧
    ((cap - tierRaw70) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards70 :
    ((((((2 * tierWidth70) - ceiling70) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth70) - ceiling70) * b) - (unitLoss70 / ceiling69)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth70 * b) * (degree70 ^ 2)))) - 33) / (32 * (degree70 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth70 * b) / degree70) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree70 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree70) / 25) - point70) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree70) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth70) - ceiling70) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree71 : Q := ((2 * (1 + (1 / ceiling70))) / ((3 * b) * j))
def tierWidth71 : Q := ((3 * j) / (2 * degree71))
def ceiling71 : Q := (250000000056947242489762941573 / 250000000000000000000000000000)
theorem tierStep71 :
    (ceiling71 : Q) = (((down (grid * ((2 * tierWidth71) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling70 : Q) < (ceiling71 : Q) ∧
    (tierWidth71 : Q) > (1 : Q) ∧
    ((2 * tierWidth71) : Q) > (ceiling71 : Q) := by decide +kernel

def unitLoss71 : Q := (1 / ((3 * degree71) * b))
def point71 : Q := (((degree71 * tierWidth71) / 3) + unitLoss71)
def tierRaw71 : Q := (((b + (2 * xi)) + point71) + (unitLoss71 / ceiling70))
theorem tierRaw71Price :
    (tierRaw71 : Q) = (cap : Q) ∧
    ((cap - tierRaw71) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards71 :
    ((((((2 * tierWidth71) - ceiling71) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth71) - ceiling71) * b) - (unitLoss71 / ceiling70)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth71 * b) * (degree71 ^ 2)))) - 33) / (32 * (degree71 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth71 * b) / degree71) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree71 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree71) / 25) - point71) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree71) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth71) - ceiling71) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree72 : Q := ((2 * (1 + (1 / ceiling71))) / ((3 * b) * j))
def tierWidth72 : Q := ((3 * j) / (2 * degree72))
def ceiling72 : Q := (250000000067578056316939372353 / 250000000000000000000000000000)
theorem tierStep72 :
    (ceiling72 : Q) = (((down (grid * ((2 * tierWidth72) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling71 : Q) < (ceiling72 : Q) ∧
    (tierWidth72 : Q) > (1 : Q) ∧
    ((2 * tierWidth72) : Q) > (ceiling72 : Q) := by decide +kernel

def unitLoss72 : Q := (1 / ((3 * degree72) * b))
def point72 : Q := (((degree72 * tierWidth72) / 3) + unitLoss72)
def tierRaw72 : Q := (((b + (2 * xi)) + point72) + (unitLoss72 / ceiling71))
theorem tierRaw72Price :
    (tierRaw72 : Q) = (cap : Q) ∧
    ((cap - tierRaw72) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards72 :
    ((((((2 * tierWidth72) - ceiling72) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth72) - ceiling72) * b) - (unitLoss72 / ceiling71)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth72 * b) * (degree72 ^ 2)))) - 33) / (32 * (degree72 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth72 * b) / degree72) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree72 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree72) / 25) - point72) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree72) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth72) - ceiling72) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree73 : Q := ((2 * (1 + (1 / ceiling72))) / ((3 * b) * j))
def tierWidth73 : Q := ((3 * j) / (2 * degree73))
def ceiling73 : Q := (1000000000320773607250901767303 / 1000000000000000000000000000000)
theorem tierStep73 :
    (ceiling73 : Q) = (((down (grid * ((2 * tierWidth73) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling72 : Q) < (ceiling73 : Q) ∧
    (tierWidth73 : Q) > (1 : Q) ∧
    ((2 * tierWidth73) : Q) > (ceiling73 : Q) := by decide +kernel

def unitLoss73 : Q := (1 / ((3 * degree73) * b))
def point73 : Q := (((degree73 * tierWidth73) / 3) + unitLoss73)
def tierRaw73 : Q := (((b + (2 * xi)) + point73) + (unitLoss73 / ceiling72))
theorem tierRaw73Price :
    (tierRaw73 : Q) = (cap : Q) ∧
    ((cap - tierRaw73) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards73 :
    ((((((2 * tierWidth73) - ceiling73) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth73) - ceiling73) * b) - (unitLoss73 / ceiling72)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth73 * b) * (degree73 ^ 2)))) - 33) / (32 * (degree73 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth73 * b) / degree73) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree73 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree73) / 25) - point73) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree73) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth73) - ceiling73) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree74 : Q := ((2 * (1 + (1 / ceiling73))) / ((3 * b) * j))
def tierWidth74 : Q := ((3 * j) / (2 * degree74))
def ceiling74 : Q := (1000000000380654983995101816457 / 1000000000000000000000000000000)
theorem tierStep74 :
    (ceiling74 : Q) = (((down (grid * ((2 * tierWidth74) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling73 : Q) < (ceiling74 : Q) ∧
    (tierWidth74 : Q) > (1 : Q) ∧
    ((2 * tierWidth74) : Q) > (ceiling74 : Q) := by decide +kernel

def unitLoss74 : Q := (1 / ((3 * degree74) * b))
def point74 : Q := (((degree74 * tierWidth74) / 3) + unitLoss74)
def tierRaw74 : Q := (((b + (2 * xi)) + point74) + (unitLoss74 / ceiling73))
theorem tierRaw74Price :
    (tierRaw74 : Q) = (cap : Q) ∧
    ((cap - tierRaw74) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards74 :
    ((((((2 * tierWidth74) - ceiling74) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth74) - ceiling74) * b) - (unitLoss74 / ceiling73)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth74 * b) * (degree74 ^ 2)))) - 33) / (32 * (degree74 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth74 * b) / degree74) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree74 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree74) / 25) - point74) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree74) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth74) - ceiling74) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree75 : Q := ((2 * (1 + (1 / ceiling74))) / ((3 * b) * j))
def tierWidth75 : Q := ((3 * j) / (2 * degree75))
def ceiling75 : Q := (1000000000451714854725173290207 / 1000000000000000000000000000000)
theorem tierStep75 :
    (ceiling75 : Q) = (((down (grid * ((2 * tierWidth75) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling74 : Q) < (ceiling75 : Q) ∧
    (tierWidth75 : Q) > (1 : Q) ∧
    ((2 * tierWidth75) : Q) > (ceiling75 : Q) := by decide +kernel

def unitLoss75 : Q := (1 / ((3 * degree75) * b))
def point75 : Q := (((degree75 * tierWidth75) / 3) + unitLoss75)
def tierRaw75 : Q := (((b + (2 * xi)) + point75) + (unitLoss75 / ceiling74))
theorem tierRaw75Price :
    (tierRaw75 : Q) = (cap : Q) ∧
    ((cap - tierRaw75) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards75 :
    ((((((2 * tierWidth75) - ceiling75) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth75) - ceiling75) * b) - (unitLoss75 / ceiling74)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth75 * b) * (degree75 ^ 2)))) - 33) / (32 * (degree75 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth75 * b) / degree75) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree75 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree75) / 25) - point75) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree75) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth75) - ceiling75) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree76 : Q := ((2 * (1 + (1 / ceiling75))) / ((3 * b) * j))
def tierWidth76 : Q := ((3 * j) / (2 * degree76))
def ceiling76 : Q := (1000000000536039990558543319561 / 1000000000000000000000000000000)
theorem tierStep76 :
    (ceiling76 : Q) = (((down (grid * ((2 * tierWidth76) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling75 : Q) < (ceiling76 : Q) ∧
    (tierWidth76 : Q) > (1 : Q) ∧
    ((2 * tierWidth76) : Q) > (ceiling76 : Q) := by decide +kernel

def unitLoss76 : Q := (1 / ((3 * degree76) * b))
def point76 : Q := (((degree76 * tierWidth76) / 3) + unitLoss76)
def tierRaw76 : Q := (((b + (2 * xi)) + point76) + (unitLoss76 / ceiling75))
theorem tierRaw76Price :
    (tierRaw76 : Q) = (cap : Q) ∧
    ((cap - tierRaw76) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards76 :
    ((((((2 * tierWidth76) - ceiling76) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth76) - ceiling76) * b) - (unitLoss76 / ceiling75)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth76 * b) * (degree76 ^ 2)))) - 33) / (32 * (degree76 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth76 * b) / degree76) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree76 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree76) / 25) - point76) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree76) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth76) - ceiling76) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree77 : Q := ((2 * (1 + (1 / ceiling76))) / ((3 * b) * j))
def tierWidth77 : Q := ((3 * j) / (2 * degree77))
def ceiling77 : Q := (500000000318053357708079892649 / 500000000000000000000000000000)
theorem tierStep77 :
    (ceiling77 : Q) = (((down (grid * ((2 * tierWidth77) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling76 : Q) < (ceiling77 : Q) ∧
    (tierWidth77 : Q) > (1 : Q) ∧
    ((2 * tierWidth77) : Q) > (ceiling77 : Q) := by decide +kernel

def unitLoss77 : Q := (1 / ((3 * degree77) * b))
def point77 : Q := (((degree77 * tierWidth77) / 3) + unitLoss77)
def tierRaw77 : Q := (((b + (2 * xi)) + point77) + (unitLoss77 / ceiling76))
theorem tierRaw77Price :
    (tierRaw77 : Q) = (cap : Q) ∧
    ((cap - tierRaw77) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards77 :
    ((((((2 * tierWidth77) - ceiling77) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth77) - ceiling77) * b) - (unitLoss77 / ceiling76)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth77 * b) * (degree77 ^ 2)))) - 33) / (32 * (degree77 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth77 * b) / degree77) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree77 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree77) / 25) - point77) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree77) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth77) - ceiling77) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree78 : Q := ((2 * (1 + (1 / ceiling77))) / ((3 * b) * j))
def tierWidth78 : Q := ((3 * j) / (2 * degree78))
def ceiling78 : Q := (500000000377426813344092868417 / 500000000000000000000000000000)
theorem tierStep78 :
    (ceiling78 : Q) = (((down (grid * ((2 * tierWidth78) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling77 : Q) < (ceiling78 : Q) ∧
    (tierWidth78 : Q) > (1 : Q) ∧
    ((2 * tierWidth78) : Q) > (ceiling78 : Q) := by decide +kernel

def unitLoss78 : Q := (1 / ((3 * degree78) * b))
def point78 : Q := (((degree78 * tierWidth78) / 3) + unitLoss78)
def tierRaw78 : Q := (((b + (2 * xi)) + point78) + (unitLoss78 / ceiling77))
theorem tierRaw78Price :
    (tierRaw78 : Q) = (cap : Q) ∧
    ((cap - tierRaw78) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards78 :
    ((((((2 * tierWidth78) - ceiling78) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth78) - ceiling78) * b) - (unitLoss78 / ceiling77)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth78 * b) * (degree78 ^ 2)))) - 33) / (32 * (degree78 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth78 * b) / degree78) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree78 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree78) / 25) - point78) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree78) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth78) - ceiling78) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree79 : Q := ((2 * (1 + (1 / ceiling78))) / ((3 * b) * j))
def tierWidth79 : Q := ((3 * j) / (2 * degree79))
def ceiling79 : Q := (250000000223941972799216950109 / 250000000000000000000000000000)
theorem tierStep79 :
    (ceiling79 : Q) = (((down (grid * ((2 * tierWidth79) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling78 : Q) < (ceiling79 : Q) ∧
    (tierWidth79 : Q) > (1 : Q) ∧
    ((2 * tierWidth79) : Q) > (ceiling79 : Q) := by decide +kernel

def unitLoss79 : Q := (1 / ((3 * degree79) * b))
def point79 : Q := (((degree79 * tierWidth79) / 3) + unitLoss79)
def tierRaw79 : Q := (((b + (2 * xi)) + point79) + (unitLoss79 / ceiling78))
theorem tierRaw79Price :
    (tierRaw79 : Q) = (cap : Q) ∧
    ((cap - tierRaw79) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards79 :
    ((((((2 * tierWidth79) - ceiling79) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth79) - ceiling79) * b) - (unitLoss79 / ceiling78)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth79 * b) * (degree79 ^ 2)))) - 33) / (32 * (degree79 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth79 * b) / degree79) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree79 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree79) / 25) - point79) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree79) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth79) - ceiling79) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree80 : Q := ((2 * (1 + (1 / ceiling79))) / ((3 * b) * j))
def tierWidth80 : Q := ((3 * j) / (2 * degree80))
def ceiling80 : Q := (15625000016609182041502854803 / 15625000000000000000000000000)
theorem tierStep80 :
    (ceiling80 : Q) = (((down (grid * ((2 * tierWidth80) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling79 : Q) < (ceiling80 : Q) ∧
    (tierWidth80 : Q) > (1 : Q) ∧
    ((2 * tierWidth80) : Q) > (ceiling80 : Q) := by decide +kernel

def unitLoss80 : Q := (1 / ((3 * degree80) * b))
def point80 : Q := (((degree80 * tierWidth80) / 3) + unitLoss80)
def tierRaw80 : Q := (((b + (2 * xi)) + point80) + (unitLoss80 / ceiling79))
theorem tierRaw80Price :
    (tierRaw80 : Q) = (cap : Q) ∧
    ((cap - tierRaw80) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards80 :
    ((((((2 * tierWidth80) - ceiling80) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth80) - ceiling80) * b) - (unitLoss80 / ceiling79)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth80 * b) * (degree80 ^ 2)))) - 33) / (32 * (degree80 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth80 * b) / degree80) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree80 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree80) / 25) - point80) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree80) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth80) - ceiling80) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree81 : Q := ((2 * (1 + (1 / ceiling80))) / ((3 * b) * j))
def tierWidth81 : Q := ((3 * j) / (2 * degree81))
def ceiling81 : Q := (500000000630711771952651188289 / 500000000000000000000000000000)
theorem tierStep81 :
    (ceiling81 : Q) = (((down (grid * ((2 * tierWidth81) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling80 : Q) < (ceiling81 : Q) ∧
    (tierWidth81 : Q) > (1 : Q) ∧
    ((2 * tierWidth81) : Q) > (ceiling81 : Q) := by decide +kernel

def unitLoss81 : Q := (1 / ((3 * degree81) * b))
def point81 : Q := (((degree81 * tierWidth81) / 3) + unitLoss81)
def tierRaw81 : Q := (((b + (2 * xi)) + point81) + (unitLoss81 / ceiling80))
theorem tierRaw81Price :
    (tierRaw81 : Q) = (cap : Q) ∧
    ((cap - tierRaw81) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards81 :
    ((((((2 * tierWidth81) - ceiling81) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth81) - ceiling81) * b) - (unitLoss81 / ceiling80)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth81 * b) * (degree81 ^ 2)))) - 33) / (32 * (degree81 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth81 * b) / degree81) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree81 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree81) / 25) - point81) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree81) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth81) - ceiling81) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree82 : Q := ((2 * (1 + (1 / ceiling81))) / ((3 * b) * j))
def tierWidth82 : Q := ((3 * j) / (2 * degree82))
def ceiling82 : Q := (12500000018711286432289099181 / 12500000000000000000000000000)
theorem tierStep82 :
    (ceiling82 : Q) = (((down (grid * ((2 * tierWidth82) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling81 : Q) < (ceiling82 : Q) ∧
    (tierWidth82 : Q) > (1 : Q) ∧
    ((2 * tierWidth82) : Q) > (ceiling82 : Q) := by decide +kernel

def unitLoss82 : Q := (1 / ((3 * degree82) * b))
def point82 : Q := (((degree82 * tierWidth82) / 3) + unitLoss82)
def tierRaw82 : Q := (((b + (2 * xi)) + point82) + (unitLoss82 / ceiling81))
theorem tierRaw82Price :
    (tierRaw82 : Q) = (cap : Q) ∧
    ((cap - tierRaw82) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards82 :
    ((((((2 * tierWidth82) - ceiling82) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth82) - ceiling82) * b) - (unitLoss82 / ceiling81)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth82 * b) * (degree82 ^ 2)))) - 33) / (32 * (degree82 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth82 * b) / degree82) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree82 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree82) / 25) - point82) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree82) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth82) - ceiling82) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree83 : Q := ((2 * (1 + (1 / ceiling82))) / ((3 * b) * j))
def tierWidth83 : Q := ((3 * j) / (2 * degree83))
def ceiling83 : Q := (100000000177634093910009798879 / 100000000000000000000000000000)
theorem tierStep83 :
    (ceiling83 : Q) = (((down (grid * ((2 * tierWidth83) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling82 : Q) < (ceiling83 : Q) ∧
    (tierWidth83 : Q) > (1 : Q) ∧
    ((2 * tierWidth83) : Q) > (ceiling83 : Q) := by decide +kernel

def unitLoss83 : Q := (1 / ((3 * degree83) * b))
def point83 : Q := (((degree83 * tierWidth83) / 3) + unitLoss83)
def tierRaw83 : Q := (((b + (2 * xi)) + point83) + (unitLoss83 / ceiling82))
theorem tierRaw83Price :
    (tierRaw83 : Q) = (cap : Q) ∧
    ((cap - tierRaw83) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards83 :
    ((((((2 * tierWidth83) - ceiling83) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth83) - ceiling83) * b) - (unitLoss83 / ceiling82)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth83 * b) * (degree83 ^ 2)))) - 33) / (32 * (degree83 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth83 * b) / degree83) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree83 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree83) / 25) - point83) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree83) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth83) - ceiling83) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree84 : Q := ((2 * (1 + (1 / ceiling83))) / ((3 * b) * j))
def tierWidth84 : Q := ((3 * j) / (2 * degree84))
def ceiling84 : Q := (200000000421588740062939316131 / 200000000000000000000000000000)
theorem tierStep84 :
    (ceiling84 : Q) = (((down (grid * ((2 * tierWidth84) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling83 : Q) < (ceiling84 : Q) ∧
    (tierWidth84 : Q) > (1 : Q) ∧
    ((2 * tierWidth84) : Q) > (ceiling84 : Q) := by decide +kernel

def unitLoss84 : Q := (1 / ((3 * degree84) * b))
def point84 : Q := (((degree84 * tierWidth84) / 3) + unitLoss84)
def tierRaw84 : Q := (((b + (2 * xi)) + point84) + (unitLoss84 / ceiling83))
theorem tierRaw84Price :
    (tierRaw84 : Q) = (cap : Q) ∧
    ((cap - tierRaw84) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards84 :
    ((((((2 * tierWidth84) - ceiling84) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth84) - ceiling84) * b) - (unitLoss84 / ceiling83)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth84 * b) * (degree84 ^ 2)))) - 33) / (32 * (degree84 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth84 * b) / degree84) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree84 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree84) / 25) - point84) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree84) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth84) - ceiling84) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree85 : Q := ((2 * (1 + (1 / ceiling84))) / ((3 * b) * j))
def tierWidth85 : Q := ((3 * j) / (2 * degree85))
def ceiling85 : Q := (100000000250144917045114589229 / 100000000000000000000000000000)
theorem tierStep85 :
    (ceiling85 : Q) = (((down (grid * ((2 * tierWidth85) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling84 : Q) < (ceiling85 : Q) ∧
    (tierWidth85 : Q) > (1 : Q) ∧
    ((2 * tierWidth85) : Q) > (ceiling85 : Q) := by decide +kernel

def unitLoss85 : Q := (1 / ((3 * degree85) * b))
def point85 : Q := (((degree85 * tierWidth85) / 3) + unitLoss85)
def tierRaw85 : Q := (((b + (2 * xi)) + point85) + (unitLoss85 / ceiling84))
theorem tierRaw85Price :
    (tierRaw85 : Q) = (cap : Q) ∧
    ((cap - tierRaw85) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards85 :
    ((((((2 * tierWidth85) - ceiling85) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth85) - ceiling85) * b) - (unitLoss85 / ceiling84)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth85 * b) * (degree85 ^ 2)))) - 33) / (32 * (degree85 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth85 * b) / degree85) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree85 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree85) / 25) - point85) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree85) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth85) - ceiling85) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree86 : Q := ((2 * (1 + (1 / ceiling85))) / ((3 * b) * j))
def tierWidth86 : Q := ((3 * j) / (2 * degree86))
def ceiling86 : Q := (31250000092762911876595238891 / 31250000000000000000000000000)
theorem tierStep86 :
    (ceiling86 : Q) = (((down (grid * ((2 * tierWidth86) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling85 : Q) < (ceiling86 : Q) ∧
    (tierWidth86 : Q) > (1 : Q) ∧
    ((2 * tierWidth86) : Q) > (ceiling86 : Q) := by decide +kernel

def unitLoss86 : Q := (1 / ((3 * degree86) * b))
def point86 : Q := (((degree86 * tierWidth86) / 3) + unitLoss86)
def tierRaw86 : Q := (((b + (2 * xi)) + point86) + (unitLoss86 / ceiling85))
theorem tierRaw86Price :
    (tierRaw86 : Q) = (cap : Q) ∧
    ((cap - tierRaw86) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards86 :
    ((((((2 * tierWidth86) - ceiling86) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth86) - ceiling86) * b) - (unitLoss86 / ceiling85)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth86 * b) * (degree86 ^ 2)))) - 33) / (32 * (degree86 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth86 * b) / degree86) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree86 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree86) / 25) - point86) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree86) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth86) - ceiling86) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree87 : Q := ((2 * (1 + (1 / ceiling86))) / ((3 * b) * j))
def tierWidth87 : Q := ((3 * j) / (2 * degree87))
def ceiling87 : Q := (1000000003522548770827436886693 / 1000000000000000000000000000000)
theorem tierStep87 :
    (ceiling87 : Q) = (((down (grid * ((2 * tierWidth87) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling86 : Q) < (ceiling87 : Q) ∧
    (tierWidth87 : Q) > (1 : Q) ∧
    ((2 * tierWidth87) : Q) > (ceiling87 : Q) := by decide +kernel

def unitLoss87 : Q := (1 / ((3 * degree87) * b))
def point87 : Q := (((degree87 * tierWidth87) / 3) + unitLoss87)
def tierRaw87 : Q := (((b + (2 * xi)) + point87) + (unitLoss87 / ceiling86))
theorem tierRaw87Price :
    (tierRaw87 : Q) = (cap : Q) ∧
    ((cap - tierRaw87) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards87 :
    ((((((2 * tierWidth87) - ceiling87) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth87) - ceiling87) * b) - (unitLoss87 / ceiling86)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth87 * b) * (degree87 ^ 2)))) - 33) / (32 * (degree87 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth87 * b) / degree87) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree87 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree87) / 25) - point87) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree87) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth87) - ceiling87) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree88 : Q := ((2 * (1 + (1 / ceiling87))) / ((3 * b) * j))
def tierWidth88 : Q := ((3 * j) / (2 * degree88))
def ceiling88 : Q := (1000000004180128897979895520501 / 1000000000000000000000000000000)
theorem tierStep88 :
    (ceiling88 : Q) = (((down (grid * ((2 * tierWidth88) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling87 : Q) < (ceiling88 : Q) ∧
    (tierWidth88 : Q) > (1 : Q) ∧
    ((2 * tierWidth88) : Q) > (ceiling88 : Q) := by decide +kernel

def unitLoss88 : Q := (1 / ((3 * degree88) * b))
def point88 : Q := (((degree88 * tierWidth88) / 3) + unitLoss88)
def tierRaw88 : Q := (((b + (2 * xi)) + point88) + (unitLoss88 / ceiling87))
theorem tierRaw88Price :
    (tierRaw88 : Q) = (cap : Q) ∧
    ((cap - tierRaw88) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards88 :
    ((((((2 * tierWidth88) - ceiling88) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth88) - ceiling88) * b) - (unitLoss88 / ceiling87)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth88 * b) * (degree88 ^ 2)))) - 33) / (32 * (degree88 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth88 * b) / degree88) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree88 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree88) / 25) - point88) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree88) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth88) - ceiling88) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree89 : Q := ((2 * (1 + (1 / ceiling88))) / ((3 * b) * j))
def tierWidth89 : Q := ((3 * j) / (2 * degree89))
def ceiling89 : Q := (1000000004960464307871217727617 / 1000000000000000000000000000000)
theorem tierStep89 :
    (ceiling89 : Q) = (((down (grid * ((2 * tierWidth89) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling88 : Q) < (ceiling89 : Q) ∧
    (tierWidth89 : Q) > (1 : Q) ∧
    ((2 * tierWidth89) : Q) > (ceiling89 : Q) := by decide +kernel

def unitLoss89 : Q := (1 / ((3 * degree89) * b))
def point89 : Q := (((degree89 * tierWidth89) / 3) + unitLoss89)
def tierRaw89 : Q := (((b + (2 * xi)) + point89) + (unitLoss89 / ceiling88))
theorem tierRaw89Price :
    (tierRaw89 : Q) = (cap : Q) ∧
    ((cap - tierRaw89) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards89 :
    ((((((2 * tierWidth89) - ceiling89) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth89) - ceiling89) * b) - (unitLoss89 / ceiling88)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth89 * b) * (degree89 ^ 2)))) - 33) / (32 * (degree89 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth89 * b) / degree89) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree89 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree89) / 25) - point89) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree89) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth89) - ceiling89) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree90 : Q := ((2 * (1 + (1 / ceiling89))) / ((3 * b) * j))
def tierWidth90 : Q := ((3 * j) / (2 * degree90))
def ceiling90 : Q := (25000000147161765614770945689 / 25000000000000000000000000000)
theorem tierStep90 :
    (ceiling90 : Q) = (((down (grid * ((2 * tierWidth90) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling89 : Q) < (ceiling90 : Q) ∧
    (tierWidth90 : Q) > (1 : Q) ∧
    ((2 * tierWidth90) : Q) > (ceiling90 : Q) := by decide +kernel

def unitLoss90 : Q := (1 / ((3 * degree90) * b))
def point90 : Q := (((degree90 * tierWidth90) / 3) + unitLoss90)
def tierRaw90 : Q := (((b + (2 * xi)) + point90) + (unitLoss90 / ceiling89))
theorem tierRaw90Price :
    (tierRaw90 : Q) = (cap : Q) ∧
    ((cap - tierRaw90) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards90 :
    ((((((2 * tierWidth90) - ceiling90) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth90) - ceiling90) * b) - (unitLoss90 / ceiling89)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth90 * b) * (degree90 ^ 2)))) - 33) / (32 * (degree90 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth90 * b) / degree90) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree90 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree90) / 25) - point90) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree90) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth90) - ceiling90) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree91 : Q := ((2 * (1 + (1 / ceiling90))) / ((3 * b) * j))
def tierWidth91 : Q := ((3 * j) / (2 * degree91))
def ceiling91 : Q := (500000003492670649333678329329 / 500000000000000000000000000000)
theorem tierStep91 :
    (ceiling91 : Q) = (((down (grid * ((2 * tierWidth91) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling90 : Q) < (ceiling91 : Q) ∧
    (tierWidth91 : Q) > (1 : Q) ∧
    ((2 * tierWidth91) : Q) > (ceiling91 : Q) := by decide +kernel

def unitLoss91 : Q := (1 / ((3 * degree91) * b))
def point91 : Q := (((degree91 * tierWidth91) / 3) + unitLoss91)
def tierRaw91 : Q := (((b + (2 * xi)) + point91) + (unitLoss91 / ceiling90))
theorem tierRaw91Price :
    (tierRaw91 : Q) = (cap : Q) ∧
    ((cap - tierRaw91) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards91 :
    ((((((2 * tierWidth91) - ceiling91) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth91) - ceiling91) * b) - (unitLoss91 / ceiling90)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth91 * b) * (degree91 ^ 2)))) - 33) / (32 * (degree91 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth91 * b) / degree91) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree91 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree91) / 25) - point91) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree91) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth91) - ceiling91) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree92 : Q := ((2 * (1 + (1 / ceiling91))) / ((3 * b) * j))
def tierWidth92 : Q := ((3 * j) / (2 * degree92))
def ceiling92 : Q := (20000000165786923599473007379 / 20000000000000000000000000000)
theorem tierStep92 :
    (ceiling92 : Q) = (((down (grid * ((2 * tierWidth92) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling91 : Q) < (ceiling92 : Q) ∧
    (tierWidth92 : Q) > (1 : Q) ∧
    ((2 * tierWidth92) : Q) > (ceiling92 : Q) := by decide +kernel

def unitLoss92 : Q := (1 / ((3 * degree92) * b))
def point92 : Q := (((degree92 * tierWidth92) / 3) + unitLoss92)
def tierRaw92 : Q := (((b + (2 * xi)) + point92) + (unitLoss92 / ceiling91))
theorem tierRaw92Price :
    (tierRaw92 : Q) = (cap : Q) ∧
    ((cap - tierRaw92) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards92 :
    ((((((2 * tierWidth92) - ceiling92) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth92) - ceiling92) * b) - (unitLoss92 / ceiling91)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth92 * b) * (degree92 ^ 2)))) - 33) / (32 * (degree92 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth92 * b) / degree92) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree92 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree92) / 25) - point92) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree92) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth92) - ceiling92) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree93 : Q := ((2 * (1 + (1 / ceiling92))) / ((3 * b) * j))
def tierWidth93 : Q := ((3 * j) / (2 * degree93))
def ceiling93 : Q := (100000000983677916598604628961 / 100000000000000000000000000000)
theorem tierStep93 :
    (ceiling93 : Q) = (((down (grid * ((2 * tierWidth93) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling92 : Q) < (ceiling93 : Q) ∧
    (tierWidth93 : Q) > (1 : Q) ∧
    ((2 * tierWidth93) : Q) > (ceiling93 : Q) := by decide +kernel

def unitLoss93 : Q := (1 / ((3 * degree93) * b))
def point93 : Q := (((degree93 * tierWidth93) / 3) + unitLoss93)
def tierRaw93 : Q := (((b + (2 * xi)) + point93) + (unitLoss93 / ceiling92))
theorem tierRaw93Price :
    (tierRaw93 : Q) = (cap : Q) ∧
    ((cap - tierRaw93) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards93 :
    ((((((2 * tierWidth93) - ceiling93) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth93) - ceiling93) * b) - (unitLoss93 / ceiling92)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth93 * b) * (degree93 ^ 2)))) - 33) / (32 * (degree93 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth93 * b) / degree93) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree93 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree93) / 25) - point93) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree93) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth93) - ceiling93) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree94 : Q := ((2 * (1 + (1 / ceiling93))) / ((3 * b) * j))
def tierWidth94 : Q := ((3 * j) / (2 * degree94))
def ceiling94 : Q := (50000000583654137717439709433 / 50000000000000000000000000000)
theorem tierStep94 :
    (ceiling94 : Q) = (((down (grid * ((2 * tierWidth94) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling93 : Q) < (ceiling94 : Q) ∧
    (tierWidth94 : Q) > (1 : Q) ∧
    ((2 * tierWidth94) : Q) > (ceiling94 : Q) := by decide +kernel

def unitLoss94 : Q := (1 / ((3 * degree94) * b))
def point94 : Q := (((degree94 * tierWidth94) / 3) + unitLoss94)
def tierRaw94 : Q := (((b + (2 * xi)) + point94) + (unitLoss94 / ceiling93))
theorem tierRaw94Price :
    (tierRaw94 : Q) = (cap : Q) ∧
    ((cap - tierRaw94) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards94 :
    ((((((2 * tierWidth94) - ceiling94) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth94) - ceiling94) * b) - (unitLoss94 / ceiling93)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth94 * b) * (degree94 ^ 2)))) - 33) / (32 * (degree94 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth94 * b) / degree94) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree94 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree94) / 25) - point94) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree94) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth94) - ceiling94) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree95 : Q := ((2 * (1 + (1 / ceiling94))) / ((3 * b) * j))
def tierWidth95 : Q := ((3 * j) / (2 * degree95))
def ceiling95 : Q := (1000000013852182523714764078883 / 1000000000000000000000000000000)
theorem tierStep95 :
    (ceiling95 : Q) = (((down (grid * ((2 * tierWidth95) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling94 : Q) < (ceiling95 : Q) ∧
    (tierWidth95 : Q) > (1 : Q) ∧
    ((2 * tierWidth95) : Q) > (ceiling95 : Q) := by decide +kernel

def unitLoss95 : Q := (1 / ((3 * degree95) * b))
def point95 : Q := (((degree95 * tierWidth95) / 3) + unitLoss95)
def tierRaw95 : Q := (((b + (2 * xi)) + point95) + (unitLoss95 / ceiling94))
theorem tierRaw95Price :
    (tierRaw95 : Q) = (cap : Q) ∧
    ((cap - tierRaw95) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards95 :
    ((((((2 * tierWidth95) - ceiling95) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth95) - ceiling95) * b) - (unitLoss95 / ceiling94)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth95 * b) * (degree95 ^ 2)))) - 33) / (32 * (degree95 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth95 * b) / degree95) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree95 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree95) / 25) - point95) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree95) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth95) - ceiling95) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree96 : Q := ((2 * (1 + (1 / ceiling95))) / ((3 * b) * j))
def tierWidth96 : Q := ((3 * j) / (2 * degree96))
def ceiling96 : Q := (50000000821903536581980235183 / 50000000000000000000000000000)
theorem tierStep96 :
    (ceiling96 : Q) = (((down (grid * ((2 * tierWidth96) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling95 : Q) < (ceiling96 : Q) ∧
    (tierWidth96 : Q) > (1 : Q) ∧
    ((2 * tierWidth96) : Q) > (ceiling96 : Q) := by decide +kernel

def unitLoss96 : Q := (1 / ((3 * degree96) * b))
def point96 : Q := (((degree96 * tierWidth96) / 3) + unitLoss96)
def tierRaw96 : Q := (((b + (2 * xi)) + point96) + (unitLoss96 / ceiling95))
theorem tierRaw96Price :
    (tierRaw96 : Q) = (cap : Q) ∧
    ((cap - tierRaw96) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards96 :
    ((((((2 * tierWidth96) - ceiling96) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth96) - ceiling96) * b) - (unitLoss96 / ceiling95)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth96 * b) * (degree96 ^ 2)))) - 33) / (32 * (degree96 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth96 * b) / degree96) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree96 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree96) / 25) - point96) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree96) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth96) - ceiling96) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree97 : Q := ((2 * (1 + (1 / ceiling96))) / ((3 * b) * j))
def tierWidth97 : Q := ((3 * j) / (2 * degree97))
def ceiling97 : Q := (500000009753342766967165793137 / 500000000000000000000000000000)
theorem tierStep97 :
    (ceiling97 : Q) = (((down (grid * ((2 * tierWidth97) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling96 : Q) < (ceiling97 : Q) ∧
    (tierWidth97 : Q) > (1 : Q) ∧
    ((2 * tierWidth97) : Q) > (ceiling97 : Q) := by decide +kernel

def unitLoss97 : Q := (1 / ((3 * degree97) * b))
def point97 : Q := (((degree97 * tierWidth97) / 3) + unitLoss97)
def tierRaw97 : Q := (((b + (2 * xi)) + point97) + (unitLoss97 / ceiling96))
theorem tierRaw97Price :
    (tierRaw97 : Q) = (cap : Q) ∧
    ((cap - tierRaw97) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards97 :
    ((((((2 * tierWidth97) - ceiling97) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth97) - ceiling97) * b) - (unitLoss97 / ceiling96)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth97 * b) * (degree97 ^ 2)))) - 33) / (32 * (degree97 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth97 * b) / degree97) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree97 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree97) / 25) - point97) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree97) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth97) - ceiling97) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree98 : Q := ((2 * (1 + (1 / ceiling97))) / ((3 * b) * j))
def tierWidth98 : Q := ((3 * j) / (2 * degree98))
def ceiling98 : Q := (1000000023148141011159460528171 / 1000000000000000000000000000000)
theorem tierStep98 :
    (ceiling98 : Q) = (((down (grid * ((2 * tierWidth98) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling97 : Q) < (ceiling98 : Q) ∧
    (tierWidth98 : Q) > (1 : Q) ∧
    ((2 * tierWidth98) : Q) > (ceiling98 : Q) := by decide +kernel

def unitLoss98 : Q := (1 / ((3 * degree98) * b))
def point98 : Q := (((degree98 * tierWidth98) / 3) + unitLoss98)
def tierRaw98 : Q := (((b + (2 * xi)) + point98) + (unitLoss98 / ceiling97))
theorem tierRaw98Price :
    (tierRaw98 : Q) = (cap : Q) ∧
    ((cap - tierRaw98) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards98 :
    ((((((2 * tierWidth98) - ceiling98) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth98) - ceiling98) * b) - (unitLoss98 / ceiling97)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth98 * b) * (degree98 ^ 2)))) - 33) / (32 * (degree98 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth98 * b) / degree98) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree98 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree98) / 25) - point98) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree98) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth98) - ceiling98) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree99 : Q := ((2 * (1 + (1 / ceiling98))) / ((3 * b) * j))
def tierWidth99 : Q := ((3 * j) / (2 * degree99))
def ceiling99 : Q := (500000013734686744901852662897 / 500000000000000000000000000000)
theorem tierStep99 :
    (ceiling99 : Q) = (((down (grid * ((2 * tierWidth99) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling98 : Q) < (ceiling99 : Q) ∧
    (tierWidth99 : Q) > (1 : Q) ∧
    ((2 * tierWidth99) : Q) > (ceiling99 : Q) := by decide +kernel

def unitLoss99 : Q := (1 / ((3 * degree99) * b))
def point99 : Q := (((degree99 * tierWidth99) / 3) + unitLoss99)
def tierRaw99 : Q := (((b + (2 * xi)) + point99) + (unitLoss99 / ceiling98))
theorem tierRaw99Price :
    (tierRaw99 : Q) = (cap : Q) ∧
    ((cap - tierRaw99) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards99 :
    ((((((2 * tierWidth99) - ceiling99) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth99) - ceiling99) * b) - (unitLoss99 / ceiling98)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth99 * b) * (degree99 ^ 2)))) - 33) / (32 * (degree99 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth99 * b) / degree99) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree99 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree99) / 25) - point99) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree99) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth99) - ceiling99) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree100 : Q := ((2 * (1 + (1 / ceiling99))) / ((3 * b) * j))
def tierWidth100 : Q := ((3 * j) / (2 * degree100))
def ceiling100 : Q := (50000001629864093532564076919 / 50000000000000000000000000000)
theorem tierStep100 :
    (ceiling100 : Q) = (((down (grid * ((2 * tierWidth100) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling99 : Q) < (ceiling100 : Q) ∧
    (tierWidth100 : Q) > (1 : Q) ∧
    ((2 * tierWidth100) : Q) > (ceiling100 : Q) := by decide +kernel

def unitLoss100 : Q := (1 / ((3 * degree100) * b))
def point100 : Q := (((degree100 * tierWidth100) / 3) + unitLoss100)
def tierRaw100 : Q := (((b + (2 * xi)) + point100) + (unitLoss100 / ceiling99))
theorem tierRaw100Price :
    (tierRaw100 : Q) = (cap : Q) ∧
    ((cap - tierRaw100) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards100 :
    ((((((2 * tierWidth100) - ceiling100) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth100) - ceiling100) * b) - (unitLoss100 / ceiling99)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth100 * b) * (degree100 ^ 2)))) - 33) / (32 * (degree100 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth100 * b) / degree100) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree100 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree100) / 25) - point100) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree100) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth100) - ceiling100) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree101 : Q := ((2 * (1 + (1 / ceiling100))) / ((3 * b) * j))
def tierWidth101 : Q := ((3 * j) / (2 * degree101))
def ceiling101 : Q := (1000000038682454183894224186437 / 1000000000000000000000000000000)
theorem tierStep101 :
    (ceiling101 : Q) = (((down (grid * ((2 * tierWidth101) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling100 : Q) < (ceiling101 : Q) ∧
    (tierWidth101 : Q) > (1 : Q) ∧
    ((2 * tierWidth101) : Q) > (ceiling101 : Q) := by decide +kernel

def unitLoss101 : Q := (1 / ((3 * degree101) * b))
def point101 : Q := (((degree101 * tierWidth101) / 3) + unitLoss101)
def tierRaw101 : Q := (((b + (2 * xi)) + point101) + (unitLoss101 / ceiling100))
theorem tierRaw101Price :
    (tierRaw101 : Q) = (cap : Q) ∧
    ((cap - tierRaw101) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards101 :
    ((((((2 * tierWidth101) - ceiling101) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth101) - ceiling101) * b) - (unitLoss101 / ceiling100)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth101 * b) * (degree101 ^ 2)))) - 33) / (32 * (degree101 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth101 * b) / degree101) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree101 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree101) / 25) - point101) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree101) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth101) - ceiling101) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree102 : Q := ((2 * (1 + (1 / ceiling101))) / ((3 * b) * j))
def tierWidth102 : Q := ((3 * j) / (2 * degree102))
def ceiling102 : Q := (125000005737948725711458399689 / 125000000000000000000000000000)
theorem tierStep102 :
    (ceiling102 : Q) = (((down (grid * ((2 * tierWidth102) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling101 : Q) < (ceiling102 : Q) ∧
    (tierWidth102 : Q) > (1 : Q) ∧
    ((2 * tierWidth102) : Q) > (ceiling102 : Q) := by decide +kernel

def unitLoss102 : Q := (1 / ((3 * degree102) * b))
def point102 : Q := (((degree102 * tierWidth102) / 3) + unitLoss102)
def tierRaw102 : Q := (((b + (2 * xi)) + point102) + (unitLoss102 / ceiling101))
theorem tierRaw102Price :
    (tierRaw102 : Q) = (cap : Q) ∧
    ((cap - tierRaw102) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards102 :
    ((((((2 * tierWidth102) - ceiling102) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth102) - ceiling102) * b) - (unitLoss102 / ceiling101)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth102 * b) * (degree102 ^ 2)))) - 33) / (32 * (degree102 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth102 * b) / degree102) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree102 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree102) / 25) - point102) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree102) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth102) - ceiling102) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree103 : Q := ((2 * (1 + (1 / ceiling102))) / ((3 * b) * j))
def tierWidth103 : Q := ((3 * j) / (2 * degree103))
def ceiling103 : Q := (1000000054472747199638213486877 / 1000000000000000000000000000000)
theorem tierStep103 :
    (ceiling103 : Q) = (((down (grid * ((2 * tierWidth103) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling102 : Q) < (ceiling103 : Q) ∧
    (tierWidth103 : Q) > (1 : Q) ∧
    ((2 * tierWidth103) : Q) > (ceiling103 : Q) := by decide +kernel

def unitLoss103 : Q := (1 / ((3 * degree103) * b))
def point103 : Q := (((degree103 * tierWidth103) / 3) + unitLoss103)
def tierRaw103 : Q := (((b + (2 * xi)) + point103) + (unitLoss103 / ceiling102))
theorem tierRaw103Price :
    (tierRaw103 : Q) = (cap : Q) ∧
    ((cap - tierRaw103) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards103 :
    ((((((2 * tierWidth103) - ceiling103) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth103) - ceiling103) * b) - (unitLoss103 / ceiling102)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth103 * b) * (degree103 ^ 2)))) - 33) / (32 * (degree103 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth103 * b) / degree103) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree103 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree103) / 25) - point103) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree103) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth103) - ceiling103) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree104 : Q := ((2 * (1 + (1 / ceiling103))) / ((3 * b) * j))
def tierWidth104 : Q := ((3 * j) / (2 * degree104))
def ceiling104 : Q := (1000000064641571288861823882807 / 1000000000000000000000000000000)
theorem tierStep104 :
    (ceiling104 : Q) = (((down (grid * ((2 * tierWidth104) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling103 : Q) < (ceiling104 : Q) ∧
    (tierWidth104 : Q) > (1 : Q) ∧
    ((2 * tierWidth104) : Q) > (ceiling104 : Q) := by decide +kernel

def unitLoss104 : Q := (1 / ((3 * degree104) * b))
def point104 : Q := (((degree104 * tierWidth104) / 3) + unitLoss104)
def tierRaw104 : Q := (((b + (2 * xi)) + point104) + (unitLoss104 / ceiling103))
theorem tierRaw104Price :
    (tierRaw104 : Q) = (cap : Q) ∧
    ((cap - tierRaw104) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards104 :
    ((((((2 * tierWidth104) - ceiling104) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth104) - ceiling104) * b) - (unitLoss104 / ceiling103)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth104 * b) * (degree104 ^ 2)))) - 33) / (32 * (degree104 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth104 * b) / degree104) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree104 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree104) / 25) - point104) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree104) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth104) - ceiling104) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree105 : Q := ((2 * (1 + (1 / ceiling104))) / ((3 * b) * j))
def tierWidth105 : Q := ((3 * j) / (2 * degree105))
def ceiling105 : Q := (100000007670868333208579281803 / 100000000000000000000000000000)
theorem tierStep105 :
    (ceiling105 : Q) = (((down (grid * ((2 * tierWidth105) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling104 : Q) < (ceiling105 : Q) ∧
    (tierWidth105 : Q) > (1 : Q) ∧
    ((2 * tierWidth105) : Q) > (ceiling105 : Q) := by decide +kernel

def unitLoss105 : Q := (1 / ((3 * degree105) * b))
def point105 : Q := (((degree105 * tierWidth105) / 3) + unitLoss105)
def tierRaw105 : Q := (((b + (2 * xi)) + point105) + (unitLoss105 / ceiling104))
theorem tierRaw105Price :
    (tierRaw105 : Q) = (cap : Q) ∧
    ((cap - tierRaw105) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards105 :
    ((((((2 * tierWidth105) - ceiling105) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth105) - ceiling105) * b) - (unitLoss105 / ceiling104)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth105 * b) * (degree105 ^ 2)))) - 33) / (32 * (degree105 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth105 * b) / degree105) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree105 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree105) / 25) - point105) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree105) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth105) - ceiling105) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree106 : Q := ((2 * (1 + (1 / ceiling105))) / ((3 * b) * j))
def tierWidth106 : Q := ((3 * j) / (2 * degree106))
def ceiling106 : Q := (1000000091028450314690136816681 / 1000000000000000000000000000000)
theorem tierStep106 :
    (ceiling106 : Q) = (((down (grid * ((2 * tierWidth106) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling105 : Q) < (ceiling106 : Q) ∧
    (tierWidth106 : Q) > (1 : Q) ∧
    ((2 * tierWidth106) : Q) > (ceiling106 : Q) := by decide +kernel

def unitLoss106 : Q := (1 / ((3 * degree106) * b))
def point106 : Q := (((degree106 * tierWidth106) / 3) + unitLoss106)
def tierRaw106 : Q := (((b + (2 * xi)) + point106) + (unitLoss106 / ceiling105))
theorem tierRaw106Price :
    (tierRaw106 : Q) = (cap : Q) ∧
    ((cap - tierRaw106) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards106 :
    ((((((2 * tierWidth106) - ceiling106) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth106) - ceiling106) * b) - (unitLoss106 / ceiling105)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth106 * b) * (degree106 ^ 2)))) - 33) / (32 * (degree106 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth106 * b) / degree106) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree106 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree106) / 25) - point106) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree106) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth106) - ceiling106) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree107 : Q := ((2 * (1 + (1 / ceiling106))) / ((3 * b) * j))
def tierWidth107 : Q := ((3 * j) / (2 * degree107))
def ceiling107 : Q := (500000054010695687998673093133 / 500000000000000000000000000000)
theorem tierStep107 :
    (ceiling107 : Q) = (((down (grid * ((2 * tierWidth107) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling106 : Q) < (ceiling107 : Q) ∧
    (tierWidth107 : Q) > (1 : Q) ∧
    ((2 * tierWidth107) : Q) > (ceiling107 : Q) := by decide +kernel

def unitLoss107 : Q := (1 / ((3 * degree107) * b))
def point107 : Q := (((degree107 * tierWidth107) / 3) + unitLoss107)
def tierRaw107 : Q := (((b + (2 * xi)) + point107) + (unitLoss107 / ceiling106))
theorem tierRaw107Price :
    (tierRaw107 : Q) = (cap : Q) ∧
    ((cap - tierRaw107) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards107 :
    ((((((2 * tierWidth107) - ceiling107) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth107) - ceiling107) * b) - (unitLoss107 / ceiling106)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth107 * b) * (degree107 ^ 2)))) - 33) / (32 * (degree107 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth107 * b) / degree107) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree107 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree107) / 25) - point107) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree107) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth107) - ceiling107) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree108 : Q := ((2 * (1 + (1 / ceiling107))) / ((3 * b) * j))
def tierWidth108 : Q := ((3 * j) / (2 * degree108))
def ceiling108 : Q := (1000000128186526866184936900411 / 1000000000000000000000000000000)
theorem tierStep108 :
    (ceiling108 : Q) = (((down (grid * ((2 * tierWidth108) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling107 : Q) < (ceiling108 : Q) ∧
    (tierWidth108 : Q) > (1 : Q) ∧
    ((2 * tierWidth108) : Q) > (ceiling108 : Q) := by decide +kernel

def unitLoss108 : Q := (1 / ((3 * degree108) * b))
def point108 : Q := (((degree108 * tierWidth108) / 3) + unitLoss108)
def tierRaw108 : Q := (((b + (2 * xi)) + point108) + (unitLoss108 / ceiling107))
theorem tierRaw108Price :
    (tierRaw108 : Q) = (cap : Q) ∧
    ((cap - tierRaw108) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards108 :
    ((((((2 * tierWidth108) - ceiling108) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth108) - ceiling108) * b) - (unitLoss108 / ceiling107)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth108 * b) * (degree108 ^ 2)))) - 33) / (32 * (degree108 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth108 * b) / degree108) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree108 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree108) / 25) - point108) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree108) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth108) - ceiling108) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree109 : Q := ((2 * (1 + (1 / ceiling108))) / ((3 * b) * j))
def tierWidth109 : Q := ((3 * j) / (2 * degree109))
def ceiling109 : Q := (200000030423206534380642109817 / 200000000000000000000000000000)
theorem tierStep109 :
    (ceiling109 : Q) = (((down (grid * ((2 * tierWidth109) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling108 : Q) < (ceiling109 : Q) ∧
    (tierWidth109 : Q) > (1 : Q) ∧
    ((2 * tierWidth109) : Q) > (ceiling109 : Q) := by decide +kernel

def unitLoss109 : Q := (1 / ((3 * degree109) * b))
def point109 : Q := (((degree109 * tierWidth109) / 3) + unitLoss109)
def tierRaw109 : Q := (((b + (2 * xi)) + point109) + (unitLoss109 / ceiling108))
theorem tierRaw109Price :
    (tierRaw109 : Q) = (cap : Q) ∧
    ((cap - tierRaw109) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards109 :
    ((((((2 * tierWidth109) - ceiling109) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth109) - ceiling109) * b) - (unitLoss109 / ceiling108)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth109 * b) * (degree109 ^ 2)))) - 33) / (32 * (degree109 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth109 * b) / degree109) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree109 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree109) / 25) - point109) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree109) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth109) - ceiling109) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree110 : Q := ((2 * (1 + (1 / ceiling109))) / ((3 * b) * j))
def tierWidth110 : Q := ((3 * j) / (2 * degree110))
def ceiling110 : Q := (1000000180512630143801194821447 / 1000000000000000000000000000000)
theorem tierStep110 :
    (ceiling110 : Q) = (((down (grid * ((2 * tierWidth110) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling109 : Q) < (ceiling110 : Q) ∧
    (tierWidth110 : Q) > (1 : Q) ∧
    ((2 * tierWidth110) : Q) > (ceiling110 : Q) := by decide +kernel

def unitLoss110 : Q := (1 / ((3 * degree110) * b))
def point110 : Q := (((degree110 * tierWidth110) / 3) + unitLoss110)
def tierRaw110 : Q := (((b + (2 * xi)) + point110) + (unitLoss110 / ceiling109))
theorem tierRaw110Price :
    (tierRaw110 : Q) = (cap : Q) ∧
    ((cap - tierRaw110) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards110 :
    ((((((2 * tierWidth110) - ceiling110) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth110) - ceiling110) * b) - (unitLoss110 / ceiling109)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth110 * b) * (degree110 ^ 2)))) - 33) / (32 * (degree110 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth110 * b) / degree110) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree110 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree110) / 25) - point110) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree110) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth110) - ceiling110) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree111 : Q := ((2 * (1 + (1 / ceiling110))) / ((3 * b) * j))
def tierWidth111 : Q := ((3 * j) / (2 * degree111))
def ceiling111 : Q := (31250006694069446540037170487 / 31250000000000000000000000000)
theorem tierStep111 :
    (ceiling111 : Q) = (((down (grid * ((2 * tierWidth111) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling110 : Q) < (ceiling111 : Q) ∧
    (tierWidth111 : Q) > (1 : Q) ∧
    ((2 * tierWidth111) : Q) > (ceiling111 : Q) := by decide +kernel

def unitLoss111 : Q := (1 / ((3 * degree111) * b))
def point111 : Q := (((degree111 * tierWidth111) / 3) + unitLoss111)
def tierRaw111 : Q := (((b + (2 * xi)) + point111) + (unitLoss111 / ceiling110))
theorem tierRaw111Price :
    (tierRaw111 : Q) = (cap : Q) ∧
    ((cap - tierRaw111) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards111 :
    ((((((2 * tierWidth111) - ceiling111) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth111) - ceiling111) * b) - (unitLoss111 / ceiling110)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth111 * b) * (degree111 ^ 2)))) - 33) / (32 * (degree111 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth111 * b) / degree111) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree111 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree111) / 25) - point111) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree111) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth111) - ceiling111) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree112 : Q := ((2 * (1 + (1 / ceiling111))) / ((3 * b) * j))
def tierWidth112 : Q := ((3 * j) / (2 * degree112))
def ceiling112 : Q := (500000127099191109186171605601 / 500000000000000000000000000000)
theorem tierStep112 :
    (ceiling112 : Q) = (((down (grid * ((2 * tierWidth112) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling111 : Q) < (ceiling112 : Q) ∧
    (tierWidth112 : Q) > (1 : Q) ∧
    ((2 * tierWidth112) : Q) > (ceiling112 : Q) := by decide +kernel

def unitLoss112 : Q := (1 / ((3 * degree112) * b))
def point112 : Q := (((degree112 * tierWidth112) / 3) + unitLoss112)
def tierRaw112 : Q := (((b + (2 * xi)) + point112) + (unitLoss112 / ceiling111))
theorem tierRaw112Price :
    (tierRaw112 : Q) = (cap : Q) ∧
    ((cap - tierRaw112) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards112 :
    ((((((2 * tierWidth112) - ceiling112) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth112) - ceiling112) * b) - (unitLoss112 / ceiling111)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth112 * b) * (degree112 ^ 2)))) - 33) / (32 * (degree112 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth112 * b) / degree112) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree112 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree112) / 25) - point112) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree112) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth112) - ceiling112) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree113 : Q := ((2 * (1 + (1 / ceiling112))) / ((3 * b) * j))
def tierWidth113 : Q := ((3 * j) / (2 * degree113))
def ceiling113 : Q := (125000037706426618525773819119 / 125000000000000000000000000000)
theorem tierStep113 :
    (ceiling113 : Q) = (((down (grid * ((2 * tierWidth113) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling112 : Q) < (ceiling113 : Q) ∧
    (tierWidth113 : Q) > (1 : Q) ∧
    ((2 * tierWidth113) : Q) > (ceiling113 : Q) := by decide +kernel

def unitLoss113 : Q := (1 / ((3 * degree113) * b))
def point113 : Q := (((degree113 * tierWidth113) / 3) + unitLoss113)
def tierRaw113 : Q := (((b + (2 * xi)) + point113) + (unitLoss113 / ceiling112))
theorem tierRaw113Price :
    (tierRaw113 : Q) = (cap : Q) ∧
    ((cap - tierRaw113) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards113 :
    ((((((2 * tierWidth113) - ceiling113) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth113) - ceiling113) * b) - (unitLoss113 / ceiling112)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth113 * b) * (degree113 ^ 2)))) - 33) / (32 * (degree113 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth113 * b) / degree113) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree113 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree113) / 25) - point113) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree113) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth113) - ceiling113) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree114 : Q := ((2 * (1 + (1 / ceiling113))) / ((3 * b) * j))
def tierWidth114 : Q := ((3 * j) / (2 * degree114))
def ceiling114 : Q := (500000178981415951482689563521 / 500000000000000000000000000000)
theorem tierStep114 :
    (ceiling114 : Q) = (((down (grid * ((2 * tierWidth114) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling113 : Q) < (ceiling114 : Q) ∧
    (tierWidth114 : Q) > (1 : Q) ∧
    ((2 * tierWidth114) : Q) > (ceiling114 : Q) := by decide +kernel

def unitLoss114 : Q := (1 / ((3 * degree114) * b))
def point114 : Q := (((degree114 * tierWidth114) / 3) + unitLoss114)
def tierRaw114 : Q := (((b + (2 * xi)) + point114) + (unitLoss114 / ceiling113))
theorem tierRaw114Price :
    (tierRaw114 : Q) = (cap : Q) ∧
    ((cap - tierRaw114) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards114 :
    ((((((2 * tierWidth114) - ceiling114) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth114) - ceiling114) * b) - (unitLoss114 / ceiling113)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth114 * b) * (degree114 ^ 2)))) - 33) / (32 * (degree114 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth114 * b) / degree114) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree114 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree114) / 25) - point114) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree114) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth114) - ceiling114) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree115 : Q := ((2 * (1 + (1 / ceiling114))) / ((3 * b) * j))
def tierWidth115 : Q := ((3 * j) / (2 * degree115))
def ceiling115 : Q := (1000000424786292731728758514079 / 1000000000000000000000000000000)
theorem tierStep115 :
    (ceiling115 : Q) = (((down (grid * ((2 * tierWidth115) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling114 : Q) < (ceiling115 : Q) ∧
    (tierWidth115 : Q) > (1 : Q) ∧
    ((2 * tierWidth115) : Q) > (ceiling115 : Q) := by decide +kernel

def unitLoss115 : Q := (1 / ((3 * degree115) * b))
def point115 : Q := (((degree115 * tierWidth115) / 3) + unitLoss115)
def tierRaw115 : Q := (((b + (2 * xi)) + point115) + (unitLoss115 / ceiling114))
theorem tierRaw115Price :
    (tierRaw115 : Q) = (cap : Q) ∧
    ((cap - tierRaw115) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards115 :
    ((((((2 * tierWidth115) - ceiling115) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth115) - ceiling115) * b) - (unitLoss115 / ceiling114)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth115 * b) * (degree115 ^ 2)))) - 33) / (32 * (degree115 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth115 * b) / degree115) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree115 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree115) / 25) - point115) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree115) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth115) - ceiling115) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree116 : Q := ((2 * (1 + (1 / ceiling115))) / ((3 * b) * j))
def tierWidth116 : Q := ((3 * j) / (2 * degree116))
def ceiling116 : Q := (1000000504084146081848199959899 / 1000000000000000000000000000000)
theorem tierStep116 :
    (ceiling116 : Q) = (((down (grid * ((2 * tierWidth116) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling115 : Q) < (ceiling116 : Q) ∧
    (tierWidth116 : Q) > (1 : Q) ∧
    ((2 * tierWidth116) : Q) > (ceiling116 : Q) := by decide +kernel

def unitLoss116 : Q := (1 / ((3 * degree116) * b))
def point116 : Q := (((degree116 * tierWidth116) / 3) + unitLoss116)
def tierRaw116 : Q := (((b + (2 * xi)) + point116) + (unitLoss116 / ceiling115))
theorem tierRaw116Price :
    (tierRaw116 : Q) = (cap : Q) ∧
    ((cap - tierRaw116) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards116 :
    ((((((2 * tierWidth116) - ceiling116) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth116) - ceiling116) * b) - (unitLoss116 / ceiling115)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth116 * b) * (degree116 ^ 2)))) - 33) / (32 * (degree116 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth116 * b) / degree116) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree116 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree116) / 25) - point116) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree116) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth116) - ceiling116) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree117 : Q := ((2 * (1 + (1 / ceiling116))) / ((3 * b) * j))
def tierWidth117 : Q := ((3 * j) / (2 * degree117))
def ceiling117 : Q := (390625233666041116421557759 / 390625000000000000000000000)
theorem tierStep117 :
    (ceiling117 : Q) = (((down (grid * ((2 * tierWidth117) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling116 : Q) < (ceiling117 : Q) ∧
    (tierWidth117 : Q) > (1 : Q) ∧
    ((2 * tierWidth117) : Q) > (ceiling117 : Q) := by decide +kernel

def unitLoss117 : Q := (1 / ((3 * degree117) * b))
def point117 : Q := (((degree117 * tierWidth117) / 3) + unitLoss117)
def tierRaw117 : Q := (((b + (2 * xi)) + point117) + (unitLoss117 / ceiling116))
theorem tierRaw117Price :
    (tierRaw117 : Q) = (cap : Q) ∧
    ((cap - tierRaw117) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards117 :
    ((((((2 * tierWidth117) - ceiling117) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth117) - ceiling117) * b) - (unitLoss117 / ceiling116)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth117 * b) * (degree117 ^ 2)))) - 33) / (32 * (degree117 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth117 * b) / degree117) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree117 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree117) / 25) - point117) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree117) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth117) - ceiling117) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree118 : Q := ((2 * (1 + (1 / ceiling117))) / ((3 * b) * j))
def tierWidth118 : Q := ((3 * j) / (2 * degree118))
def ceiling118 : Q := (1000000709852428849658154621989 / 1000000000000000000000000000000)
theorem tierStep118 :
    (ceiling118 : Q) = (((down (grid * ((2 * tierWidth118) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling117 : Q) < (ceiling118 : Q) ∧
    (tierWidth118 : Q) > (1 : Q) ∧
    ((2 * tierWidth118) : Q) > (ceiling118 : Q) := by decide +kernel

def unitLoss118 : Q := (1 / ((3 * degree118) * b))
def point118 : Q := (((degree118 * tierWidth118) / 3) + unitLoss118)
def tierRaw118 : Q := (((b + (2 * xi)) + point118) + (unitLoss118 / ceiling117))
theorem tierRaw118Price :
    (tierRaw118 : Q) = (cap : Q) ∧
    ((cap - tierRaw118) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards118 :
    ((((((2 * tierWidth118) - ceiling118) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth118) - ceiling118) * b) - (unitLoss118 / ceiling117)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth118 * b) * (degree118 ^ 2)))) - 33) / (32 * (degree118 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth118 * b) / degree118) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree118 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree118) / 25) - point118) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree118) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth118) - ceiling118) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree119 : Q := ((2 * (1 + (1 / ceiling118))) / ((3 * b) * j))
def tierWidth119 : Q := ((3 * j) / (2 * degree119))
def ceiling119 : Q := (500000421182734115309371117941 / 500000000000000000000000000000)
theorem tierStep119 :
    (ceiling119 : Q) = (((down (grid * ((2 * tierWidth119) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling118 : Q) < (ceiling119 : Q) ∧
    (tierWidth119 : Q) > (1 : Q) ∧
    ((2 * tierWidth119) : Q) > (ceiling119 : Q) := by decide +kernel

def unitLoss119 : Q := (1 / ((3 * degree119) * b))
def point119 : Q := (((degree119 * tierWidth119) / 3) + unitLoss119)
def tierRaw119 : Q := (((b + (2 * xi)) + point119) + (unitLoss119 / ceiling118))
theorem tierRaw119Price :
    (tierRaw119 : Q) = (cap : Q) ∧
    ((cap - tierRaw119) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards119 :
    ((((((2 * tierWidth119) - ceiling119) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth119) - ceiling119) * b) - (unitLoss119 / ceiling118)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth119 * b) * (degree119 ^ 2)))) - 33) / (32 * (degree119 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth119 * b) / degree119) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree119 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree119) / 25) - point119) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree119) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth119) - ceiling119) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree120 : Q := ((2 * (1 + (1 / ceiling119))) / ((3 * b) * j))
def tierWidth120 : Q := ((3 * j) / (2 * degree120))
def ceiling120 : Q := (1000000999615562594186552901089 / 1000000000000000000000000000000)
theorem tierStep120 :
    (ceiling120 : Q) = (((down (grid * ((2 * tierWidth120) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling119 : Q) < (ceiling120 : Q) ∧
    (tierWidth120 : Q) > (1 : Q) ∧
    ((2 * tierWidth120) : Q) > (ceiling120 : Q) := by decide +kernel

def unitLoss120 : Q := (1 / ((3 * degree120) * b))
def point120 : Q := (((degree120 * tierWidth120) / 3) + unitLoss120)
def tierRaw120 : Q := (((b + (2 * xi)) + point120) + (unitLoss120 / ceiling119))
theorem tierRaw120Price :
    (tierRaw120 : Q) = (cap : Q) ∧
    ((cap - tierRaw120) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards120 :
    ((((((2 * tierWidth120) - ceiling120) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth120) - ceiling120) * b) - (unitLoss120 / ceiling119)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth120 * b) * (degree120 ^ 2)))) - 33) / (32 * (degree120 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth120 * b) / degree120) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree120 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree120) / 25) - point120) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree120) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth120) - ceiling120) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree121 : Q := ((2 * (1 + (1 / ceiling120))) / ((3 * b) * j))
def tierWidth121 : Q := ((3 * j) / (2 * degree121))
def ceiling121 : Q := (1000001186220508871898453502703 / 1000000000000000000000000000000)
theorem tierStep121 :
    (ceiling121 : Q) = (((down (grid * ((2 * tierWidth121) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling120 : Q) < (ceiling121 : Q) ∧
    (tierWidth121 : Q) > (1 : Q) ∧
    ((2 * tierWidth121) : Q) > (ceiling121 : Q) := by decide +kernel

def unitLoss121 : Q := (1 / ((3 * degree121) * b))
def point121 : Q := (((degree121 * tierWidth121) / 3) + unitLoss121)
def tierRaw121 : Q := (((b + (2 * xi)) + point121) + (unitLoss121 / ceiling120))
theorem tierRaw121Price :
    (tierRaw121 : Q) = (cap : Q) ∧
    ((cap - tierRaw121) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards121 :
    ((((((2 * tierWidth121) - ceiling121) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth121) - ceiling121) * b) - (unitLoss121 / ceiling120)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth121 * b) * (degree121 ^ 2)))) - 33) / (32 * (degree121 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth121 * b) / degree121) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree121 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree121) / 25) - point121) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree121) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth121) - ceiling121) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree122 : Q := ((2 * (1 + (1 / ceiling121))) / ((3 * b) * j))
def tierWidth122 : Q := ((3 * j) / (2 * degree122))
def ceiling122 : Q := (1000001407660121544212638106083 / 1000000000000000000000000000000)
theorem tierStep122 :
    (ceiling122 : Q) = (((down (grid * ((2 * tierWidth122) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling121 : Q) < (ceiling122 : Q) ∧
    (tierWidth122 : Q) > (1 : Q) ∧
    ((2 * tierWidth122) : Q) > (ceiling122 : Q) := by decide +kernel

def unitLoss122 : Q := (1 / ((3 * degree122) * b))
def point122 : Q := (((degree122 * tierWidth122) / 3) + unitLoss122)
def tierRaw122 : Q := (((b + (2 * xi)) + point122) + (unitLoss122 / ceiling121))
theorem tierRaw122Price :
    (tierRaw122 : Q) = (cap : Q) ∧
    ((cap - tierRaw122) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards122 :
    ((((((2 * tierWidth122) - ceiling122) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth122) - ceiling122) * b) - (unitLoss122 / ceiling121)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth122 * b) * (degree122 ^ 2)))) - 33) / (32 * (degree122 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth122 * b) / degree122) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree122 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree122) / 25) - point122) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree122) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth122) - ceiling122) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree123 : Q := ((2 * (1 + (1 / ceiling122))) / ((3 * b) * j))
def tierWidth123 : Q := ((3 * j) / (2 * degree123))
def ceiling123 : Q := (250000417609285863022615622679 / 250000000000000000000000000000)
theorem tierStep123 :
    (ceiling123 : Q) = (((down (grid * ((2 * tierWidth123) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling122 : Q) < (ceiling123 : Q) ∧
    (tierWidth123 : Q) > (1 : Q) ∧
    ((2 * tierWidth123) : Q) > (ceiling123 : Q) := by decide +kernel

def unitLoss123 : Q := (1 / ((3 * degree123) * b))
def point123 : Q := (((degree123 * tierWidth123) / 3) + unitLoss123)
def tierRaw123 : Q := (((b + (2 * xi)) + point123) + (unitLoss123 / ceiling122))
theorem tierRaw123Price :
    (tierRaw123 : Q) = (cap : Q) ∧
    ((cap - tierRaw123) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards123 :
    ((((((2 * tierWidth123) - ceiling123) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth123) - ceiling123) * b) - (unitLoss123 / ceiling122)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth123 * b) * (degree123 ^ 2)))) - 33) / (32 * (degree123 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth123 * b) / degree123) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree123 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree123) / 25) - point123) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree123) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth123) - ceiling123) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree124 : Q := ((2 * (1 + (1 / ceiling123))) / ((3 * b) * j))
def tierWidth124 : Q := ((3 * j) / (2 * degree124))
def ceiling124 : Q := (500000991134095808368460177351 / 500000000000000000000000000000)
theorem tierStep124 :
    (ceiling124 : Q) = (((down (grid * ((2 * tierWidth124) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling123 : Q) < (ceiling124 : Q) ∧
    (tierWidth124 : Q) > (1 : Q) ∧
    ((2 * tierWidth124) : Q) > (ceiling124 : Q) := by decide +kernel

def unitLoss124 : Q := (1 / ((3 * degree124) * b))
def point124 : Q := (((degree124 * tierWidth124) / 3) + unitLoss124)
def tierRaw124 : Q := (((b + (2 * xi)) + point124) + (unitLoss124 / ceiling123))
theorem tierRaw124Price :
    (tierRaw124 : Q) = (cap : Q) ∧
    ((cap - tierRaw124) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards124 :
    ((((((2 * tierWidth124) - ceiling124) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth124) - ceiling124) * b) - (unitLoss124 / ceiling123)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth124 * b) * (degree124 ^ 2)))) - 33) / (32 * (degree124 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth124 * b) / degree124) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree124 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree124) / 25) - point124) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree124) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth124) - ceiling124) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree125 : Q := ((2 * (1 + (1 / ceiling124))) / ((3 * b) * j))
def tierWidth125 : Q := ((3 * j) / (2 * degree125))
def ceiling125 : Q := (200000470462068707748306581787 / 200000000000000000000000000000)
theorem tierStep125 :
    (ceiling125 : Q) = (((down (grid * ((2 * tierWidth125) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling124 : Q) < (ceiling125 : Q) ∧
    (tierWidth125 : Q) > (1 : Q) ∧
    ((2 * tierWidth125) : Q) > (ceiling125 : Q) := by decide +kernel

def unitLoss125 : Q := (1 / ((3 * degree125) * b))
def point125 : Q := (((degree125 * tierWidth125) / 3) + unitLoss125)
def tierRaw125 : Q := (((b + (2 * xi)) + point125) + (unitLoss125 / ceiling124))
theorem tierRaw125Price :
    (tierRaw125 : Q) = (cap : Q) ∧
    ((cap - tierRaw125) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards125 :
    ((((((2 * tierWidth125) - ceiling125) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth125) - ceiling125) * b) - (unitLoss125 / ceiling124)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth125 * b) * (degree125 ^ 2)))) - 33) / (32 * (degree125 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth125 * b) / degree125) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree125 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree125) / 25) - point125) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree125) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth125) - ceiling125) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree126 : Q := ((2 * (1 + (1 / ceiling125))) / ((3 * b) * j))
def tierWidth126 : Q := ((3 * j) / (2 * degree126))
def ceiling126 : Q := (200000558286003059511484382493 / 200000000000000000000000000000)
theorem tierStep126 :
    (ceiling126 : Q) = (((down (grid * ((2 * tierWidth126) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling125 : Q) < (ceiling126 : Q) ∧
    (tierWidth126 : Q) > (1 : Q) ∧
    ((2 * tierWidth126) : Q) > (ceiling126 : Q) := by decide +kernel

def unitLoss126 : Q := (1 / ((3 * degree126) * b))
def point126 : Q := (((degree126 * tierWidth126) / 3) + unitLoss126)
def tierRaw126 : Q := (((b + (2 * xi)) + point126) + (unitLoss126 / ceiling125))
theorem tierRaw126Price :
    (tierRaw126 : Q) = (cap : Q) ∧
    ((cap - tierRaw126) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards126 :
    ((((((2 * tierWidth126) - ceiling126) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth126) - ceiling126) * b) - (unitLoss126 / ceiling125)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth126 * b) * (degree126 ^ 2)))) - 33) / (32 * (degree126 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth126 * b) / degree126) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree126 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree126) / 25) - point126) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree126) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth126) - ceiling126) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree127 : Q := ((2 * (1 + (1 / ceiling126))) / ((3 * b) * j))
def tierWidth127 : Q := ((3 * j) / (2 * degree127))
def ceiling127 : Q := (1000003312522023627916810894433 / 1000000000000000000000000000000)
theorem tierStep127 :
    (ceiling127 : Q) = (((down (grid * ((2 * tierWidth127) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling126 : Q) < (ceiling127 : Q) ∧
    (tierWidth127 : Q) > (1 : Q) ∧
    ((2 * tierWidth127) : Q) > (ceiling127 : Q) := by decide +kernel

def unitLoss127 : Q := (1 / ((3 * degree127) * b))
def point127 : Q := (((degree127 * tierWidth127) / 3) + unitLoss127)
def tierRaw127 : Q := (((b + (2 * xi)) + point127) + (unitLoss127 / ceiling126))
theorem tierRaw127Price :
    (tierRaw127 : Q) = (cap : Q) ∧
    ((cap - tierRaw127) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards127 :
    ((((((2 * tierWidth127) - ceiling127) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth127) - ceiling127) * b) - (unitLoss127 / ceiling126)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth127 * b) * (degree127 ^ 2)))) - 33) / (32 * (degree127 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth127 * b) / degree127) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree127 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree127) / 25) - point127) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree127) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth127) - ceiling127) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree128 : Q := ((2 * (1 + (1 / ceiling127))) / ((3 * b) * j))
def tierWidth128 : Q := ((3 * j) / (2 * degree128))
def ceiling128 : Q := (1000003930888196320541998943559 / 1000000000000000000000000000000)
theorem tierStep128 :
    (ceiling128 : Q) = (((down (grid * ((2 * tierWidth128) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling127 : Q) < (ceiling128 : Q) ∧
    (tierWidth128 : Q) > (1 : Q) ∧
    ((2 * tierWidth128) : Q) > (ceiling128 : Q) := by decide +kernel

def unitLoss128 : Q := (1 / ((3 * degree128) * b))
def point128 : Q := (((degree128 * tierWidth128) / 3) + unitLoss128)
def tierRaw128 : Q := (((b + (2 * xi)) + point128) + (unitLoss128 / ceiling127))
theorem tierRaw128Price :
    (tierRaw128 : Q) = (cap : Q) ∧
    ((cap - tierRaw128) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards128 :
    ((((((2 * tierWidth128) - ceiling128) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth128) - ceiling128) * b) - (unitLoss128 / ceiling127)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth128 * b) * (degree128 ^ 2)))) - 33) / (32 * (degree128 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth128 * b) / degree128) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree128 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree128) / 25) - point128) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree128) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth128) - ceiling128) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree129 : Q := ((2 * (1 + (1 / ceiling128))) / ((3 * b) * j))
def tierWidth129 : Q := ((3 * j) / (2 * degree129))
def ceiling129 : Q := (200000932937328365843229813563 / 200000000000000000000000000000)
theorem tierStep129 :
    (ceiling129 : Q) = (((down (grid * ((2 * tierWidth129) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling128 : Q) < (ceiling129 : Q) ∧
    (tierWidth129 : Q) > (1 : Q) ∧
    ((2 * tierWidth129) : Q) > (ceiling129 : Q) := by decide +kernel

def unitLoss129 : Q := (1 / ((3 * degree129) * b))
def point129 : Q := (((degree129 * tierWidth129) / 3) + unitLoss129)
def tierRaw129 : Q := (((b + (2 * xi)) + point129) + (unitLoss129 / ceiling128))
theorem tierRaw129Price :
    (tierRaw129 : Q) = (cap : Q) ∧
    ((cap - tierRaw129) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards129 :
    ((((((2 * tierWidth129) - ceiling129) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth129) - ceiling129) * b) - (unitLoss129 / ceiling128)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth129 * b) * (degree129 ^ 2)))) - 33) / (32 * (degree129 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth129 * b) / degree129) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree129 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree129) / 25) - point129) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree129) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth129) - ceiling129) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree130 : Q := ((2 * (1 + (1 / ceiling129))) / ((3 * b) * j))
def tierWidth130 : Q := ((3 * j) / (2 * degree130))
def ceiling130 : Q := (1000005535464860895968986486303 / 1000000000000000000000000000000)
theorem tierStep130 :
    (ceiling130 : Q) = (((down (grid * ((2 * tierWidth130) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling129 : Q) < (ceiling130 : Q) ∧
    (tierWidth130 : Q) > (1 : Q) ∧
    ((2 * tierWidth130) : Q) > (ceiling130 : Q) := by decide +kernel

def unitLoss130 : Q := (1 / ((3 * degree130) * b))
def point130 : Q := (((degree130 * tierWidth130) / 3) + unitLoss130)
def tierRaw130 : Q := (((b + (2 * xi)) + point130) + (unitLoss130 / ceiling129))
theorem tierRaw130Price :
    (tierRaw130 : Q) = (cap : Q) ∧
    ((cap - tierRaw130) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards130 :
    ((((((2 * tierWidth130) - ceiling130) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth130) - ceiling130) * b) - (unitLoss130 / ceiling129)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth130 * b) * (degree130 ^ 2)))) - 33) / (32 * (degree130 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth130 * b) / degree130) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree130 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree130) / 25) - point130) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree130) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth130) - ceiling130) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree131 : Q := ((2 * (1 + (1 / ceiling130))) / ((3 * b) * j))
def tierWidth131 : Q := ((3 * j) / (2 * degree131))
def ceiling131 : Q := (200001313758468162418008963851 / 200000000000000000000000000000)
theorem tierStep131 :
    (ceiling131 : Q) = (((down (grid * ((2 * tierWidth131) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling130 : Q) < (ceiling131 : Q) ∧
    (tierWidth131 : Q) > (1 : Q) ∧
    ((2 * tierWidth131) : Q) > (ceiling131 : Q) := by decide +kernel

def unitLoss131 : Q := (1 / ((3 * degree131) * b))
def point131 : Q := (((degree131 * tierWidth131) / 3) + unitLoss131)
def tierRaw131 : Q := (((b + (2 * xi)) + point131) + (unitLoss131 / ceiling130))
theorem tierRaw131Price :
    (tierRaw131 : Q) = (cap : Q) ∧
    ((cap - tierRaw131) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards131 :
    ((((((2 * tierWidth131) - ceiling131) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth131) - ceiling131) * b) - (unitLoss131 / ceiling130)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth131 * b) * (degree131 ^ 2)))) - 33) / (32 * (degree131 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth131 * b) / degree131) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree131 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree131) / 25) - point131) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree131) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth131) - ceiling131) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree132 : Q := ((2 * (1 + (1 / ceiling131))) / ((3 * b) * j))
def tierWidth132 : Q := ((3 * j) / (2 * degree132))
def ceiling132 : Q := (1000007795011188279527491526649 / 1000000000000000000000000000000)
theorem tierStep132 :
    (ceiling132 : Q) = (((down (grid * ((2 * tierWidth132) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling131 : Q) < (ceiling132 : Q) ∧
    (tierWidth132 : Q) > (1 : Q) ∧
    ((2 * tierWidth132) : Q) > (ceiling132 : Q) := by decide +kernel

def unitLoss132 : Q := (1 / ((3 * degree132) * b))
def point132 : Q := (((degree132 * tierWidth132) / 3) + unitLoss132)
def tierRaw132 : Q := (((b + (2 * xi)) + point132) + (unitLoss132 / ceiling131))
theorem tierRaw132Price :
    (tierRaw132 : Q) = (cap : Q) ∧
    ((cap - tierRaw132) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards132 :
    ((((((2 * tierWidth132) - ceiling132) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth132) - ceiling132) * b) - (unitLoss132 / ceiling131)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth132 * b) * (degree132 ^ 2)))) - 33) / (32 * (degree132 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth132 * b) / degree132) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree132 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree132) / 25) - point132) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree132) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth132) - ceiling132) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree133 : Q := ((2 * (1 + (1 / ceiling132))) / ((3 * b) * j))
def tierWidth133 : Q := ((3 * j) / (2 * degree133))
def ceiling133 : Q := (250002312531703654223127743563 / 250000000000000000000000000000)
theorem tierStep133 :
    (ceiling133 : Q) = (((down (grid * ((2 * tierWidth133) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling132 : Q) < (ceiling133 : Q) ∧
    (tierWidth133 : Q) > (1 : Q) ∧
    ((2 * tierWidth133) : Q) > (ceiling133 : Q) := by decide +kernel

def unitLoss133 : Q := (1 / ((3 * degree133) * b))
def point133 : Q := (((degree133 * tierWidth133) / 3) + unitLoss133)
def tierRaw133 : Q := (((b + (2 * xi)) + point133) + (unitLoss133 / ceiling132))
theorem tierRaw133Price :
    (tierRaw133 : Q) = (cap : Q) ∧
    ((cap - tierRaw133) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards133 :
    ((((((2 * tierWidth133) - ceiling133) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth133) - ceiling133) * b) - (unitLoss133 / ceiling132)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth133 * b) * (degree133 ^ 2)))) - 33) / (32 * (degree133 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth133 * b) / degree133) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree133 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree133) / 25) - point133) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree133) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth133) - ceiling133) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree134 : Q := ((2 * (1 + (1 / ceiling133))) / ((3 * b) * j))
def tierWidth134 : Q := ((3 * j) / (2 * degree134))
def ceiling134 : Q := (1000010976864787793711686669877 / 1000000000000000000000000000000)
theorem tierStep134 :
    (ceiling134 : Q) = (((down (grid * ((2 * tierWidth134) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling133 : Q) < (ceiling134 : Q) ∧
    (tierWidth134 : Q) > (1 : Q) ∧
    ((2 * tierWidth134) : Q) > (ceiling134 : Q) := by decide +kernel

def unitLoss134 : Q := (1 / ((3 * degree134) * b))
def point134 : Q := (((degree134 * tierWidth134) / 3) + unitLoss134)
def tierRaw134 : Q := (((b + (2 * xi)) + point134) + (unitLoss134 / ceiling133))
theorem tierRaw134Price :
    (tierRaw134 : Q) = (cap : Q) ∧
    ((cap - tierRaw134) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards134 :
    ((((((2 * tierWidth134) - ceiling134) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth134) - ceiling134) * b) - (unitLoss134 / ceiling133)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth134 * b) * (degree134 ^ 2)))) - 33) / (32 * (degree134 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth134 * b) / degree134) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree134 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree134) / 25) - point134) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree134) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth134) - ceiling134) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree135 : Q := ((2 * (1 + (1 / ceiling134))) / ((3 * b) * j))
def tierWidth135 : Q := ((3 * j) / (2 * degree135))
def ceiling135 : Q := (100001302592482846979871733451 / 100000000000000000000000000000)
theorem tierStep135 :
    (ceiling135 : Q) = (((down (grid * ((2 * tierWidth135) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling134 : Q) < (ceiling135 : Q) ∧
    (tierWidth135 : Q) > (1 : Q) ∧
    ((2 * tierWidth135) : Q) > (ceiling135 : Q) := by decide +kernel

def unitLoss135 : Q := (1 / ((3 * degree135) * b))
def point135 : Q := (((degree135 * tierWidth135) / 3) + unitLoss135)
def tierRaw135 : Q := (((b + (2 * xi)) + point135) + (unitLoss135 / ceiling134))
theorem tierRaw135Price :
    (tierRaw135 : Q) = (cap : Q) ∧
    ((cap - tierRaw135) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards135 :
    ((((((2 * tierWidth135) - ceiling135) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth135) - ceiling135) * b) - (unitLoss135 / ceiling134)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth135 * b) * (degree135 ^ 2)))) - 33) / (32 * (degree135 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth135 * b) / degree135) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree135 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree135) / 25) - point135) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree135) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth135) - ceiling135) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree136 : Q := ((2 * (1 + (1 / ceiling135))) / ((3 * b) * j))
def tierWidth136 : Q := ((3 * j) / (2 * degree136))
def ceiling136 : Q := (1000015457468692650269033361657 / 1000000000000000000000000000000)
theorem tierStep136 :
    (ceiling136 : Q) = (((down (grid * ((2 * tierWidth136) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling135 : Q) < (ceiling136 : Q) ∧
    (tierWidth136 : Q) > (1 : Q) ∧
    ((2 * tierWidth136) : Q) > (ceiling136 : Q) := by decide +kernel

def unitLoss136 : Q := (1 / ((3 * degree136) * b))
def point136 : Q := (((degree136 * tierWidth136) / 3) + unitLoss136)
def tierRaw136 : Q := (((b + (2 * xi)) + point136) + (unitLoss136 / ceiling135))
theorem tierRaw136Price :
    (tierRaw136 : Q) = (cap : Q) ∧
    ((cap - tierRaw136) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards136 :
    ((((((2 * tierWidth136) - ceiling136) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth136) - ceiling136) * b) - (unitLoss136 / ceiling135)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth136 * b) * (degree136 ^ 2)))) - 33) / (32 * (degree136 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth136 * b) / degree136) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree136 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree136) / 25) - point136) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree136) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth136) - ceiling136) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree137 : Q := ((2 * (1 + (1 / ceiling136))) / ((3 * b) * j))
def tierWidth137 : Q := ((3 * j) / (2 * degree137))
def ceiling137 : Q := (1000018342885518216563324295131 / 1000000000000000000000000000000)
theorem tierStep137 :
    (ceiling137 : Q) = (((down (grid * ((2 * tierWidth137) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling136 : Q) < (ceiling137 : Q) ∧
    (tierWidth137 : Q) > (1 : Q) ∧
    ((2 * tierWidth137) : Q) > (ceiling137 : Q) := by decide +kernel

def unitLoss137 : Q := (1 / ((3 * degree137) * b))
def point137 : Q := (((degree137 * tierWidth137) / 3) + unitLoss137)
def tierRaw137 : Q := (((b + (2 * xi)) + point137) + (unitLoss137 / ceiling136))
theorem tierRaw137Price :
    (tierRaw137 : Q) = (cap : Q) ∧
    ((cap - tierRaw137) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards137 :
    ((((((2 * tierWidth137) - ceiling137) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth137) - ceiling137) * b) - (unitLoss137 / ceiling136)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth137 * b) * (degree137 ^ 2)))) - 33) / (32 * (degree137 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth137 * b) / degree137) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree137 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree137) / 25) - point137) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree137) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth137) - ceiling137) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree138 : Q := ((2 * (1 + (1 / ceiling137))) / ((3 * b) * j))
def tierWidth138 : Q := ((3 * j) / (2 * degree138))
def ceiling138 : Q := (1000021766886313178877501300671 / 1000000000000000000000000000000)
theorem tierStep138 :
    (ceiling138 : Q) = (((down (grid * ((2 * tierWidth138) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling137 : Q) < (ceiling138 : Q) ∧
    (tierWidth138 : Q) > (1 : Q) ∧
    ((2 * tierWidth138) : Q) > (ceiling138 : Q) := by decide +kernel

def unitLoss138 : Q := (1 / ((3 * degree138) * b))
def point138 : Q := (((degree138 * tierWidth138) / 3) + unitLoss138)
def tierRaw138 : Q := (((b + (2 * xi)) + point138) + (unitLoss138 / ceiling137))
theorem tierRaw138Price :
    (tierRaw138 : Q) = (cap : Q) ∧
    ((cap - tierRaw138) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards138 :
    ((((((2 * tierWidth138) - ceiling138) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth138) - ceiling138) * b) - (unitLoss138 / ceiling137)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth138 * b) * (degree138 ^ 2)))) - 33) / (32 * (degree138 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth138 * b) / degree138) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree138 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree138) / 25) - point138) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree138) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth138) - ceiling138) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree139 : Q := ((2 * (1 + (1 / ceiling138))) / ((3 * b) * j))
def tierWidth139 : Q := ((3 * j) / (2 * degree139))
def ceiling139 : Q := (500012914994431141869838846221 / 500000000000000000000000000000)
theorem tierStep139 :
    (ceiling139 : Q) = (((down (grid * ((2 * tierWidth139) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling138 : Q) < (ceiling139 : Q) ∧
    (tierWidth139 : Q) > (1 : Q) ∧
    ((2 * tierWidth139) : Q) > (ceiling139 : Q) := by decide +kernel

def unitLoss139 : Q := (1 / ((3 * degree139) * b))
def point139 : Q := (((degree139 * tierWidth139) / 3) + unitLoss139)
def tierRaw139 : Q := (((b + (2 * xi)) + point139) + (unitLoss139 / ceiling138))
theorem tierRaw139Price :
    (tierRaw139 : Q) = (cap : Q) ∧
    ((cap - tierRaw139) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards139 :
    ((((((2 * tierWidth139) - ceiling139) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth139) - ceiling139) * b) - (unitLoss139 / ceiling138)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth139 * b) * (degree139 ^ 2)))) - 33) / (32 * (degree139 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth139 * b) / degree139) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree139 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree139) / 25) - point139) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree139) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth139) - ceiling139) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree140 : Q := ((2 * (1 + (1 / ceiling139))) / ((3 * b) * j))
def tierWidth140 : Q := ((3 * j) / (2 * degree140))
def ceiling140 : Q := (200006130293139915489509099429 / 200000000000000000000000000000)
theorem tierStep140 :
    (ceiling140 : Q) = (((down (grid * ((2 * tierWidth140) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling139 : Q) < (ceiling140 : Q) ∧
    (tierWidth140 : Q) > (1 : Q) ∧
    ((2 * tierWidth140) : Q) > (ceiling140 : Q) := by decide +kernel

def unitLoss140 : Q := (1 / ((3 * degree140) * b))
def point140 : Q := (((degree140 * tierWidth140) / 3) + unitLoss140)
def tierRaw140 : Q := (((b + (2 * xi)) + point140) + (unitLoss140 / ceiling139))
theorem tierRaw140Price :
    (tierRaw140 : Q) = (cap : Q) ∧
    ((cap - tierRaw140) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards140 :
    ((((((2 * tierWidth140) - ceiling140) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth140) - ceiling140) * b) - (unitLoss140 / ceiling139)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth140 * b) * (degree140 ^ 2)))) - 33) / (32 * (degree140 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth140 * b) / degree140) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree140 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree140) / 25) - point140) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree140) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth140) - ceiling140) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree141 : Q := ((2 * (1 + (1 / ceiling140))) / ((3 * b) * j))
def tierWidth141 : Q := ((3 * j) / (2 * degree141))
def ceiling141 : Q := (500018186420630233674620121289 / 500000000000000000000000000000)
theorem tierStep141 :
    (ceiling141 : Q) = (((down (grid * ((2 * tierWidth141) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling140 : Q) < (ceiling141 : Q) ∧
    (tierWidth141 : Q) > (1 : Q) ∧
    ((2 * tierWidth141) : Q) > (ceiling141 : Q) := by decide +kernel

def unitLoss141 : Q := (1 / ((3 * degree141) * b))
def point141 : Q := (((degree141 * tierWidth141) / 3) + unitLoss141)
def tierRaw141 : Q := (((b + (2 * xi)) + point141) + (unitLoss141 / ceiling140))
theorem tierRaw141Price :
    (tierRaw141 : Q) = (cap : Q) ∧
    ((cap - tierRaw141) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards141 :
    ((((((2 * tierWidth141) - ceiling141) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth141) - ceiling141) * b) - (unitLoss141 / ceiling140)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth141 * b) * (degree141 ^ 2)))) - 33) / (32 * (degree141 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth141 * b) / degree141) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree141 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree141) / 25) - point141) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree141) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth141) - ceiling141) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree142 : Q := ((2 * (1 + (1 / ceiling141))) / ((3 * b) * j))
def tierWidth142 : Q := ((3 * j) / (2 * degree142))
def ceiling142 : Q := (100004316204026752212940804067 / 100000000000000000000000000000)
theorem tierStep142 :
    (ceiling142 : Q) = (((down (grid * ((2 * tierWidth142) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling141 : Q) < (ceiling142 : Q) ∧
    (tierWidth142 : Q) > (1 : Q) ∧
    ((2 * tierWidth142) : Q) > (ceiling142 : Q) := by decide +kernel

def unitLoss142 : Q := (1 / ((3 * degree142) * b))
def point142 : Q := (((degree142 * tierWidth142) / 3) + unitLoss142)
def tierRaw142 : Q := (((b + (2 * xi)) + point142) + (unitLoss142 / ceiling141))
theorem tierRaw142Price :
    (tierRaw142 : Q) = (cap : Q) ∧
    ((cap - tierRaw142) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards142 :
    ((((((2 * tierWidth142) - ceiling142) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth142) - ceiling142) * b) - (unitLoss142 / ceiling141)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth142 * b) * (degree142 ^ 2)))) - 33) / (32 * (degree142 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth142 * b) / degree142) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree142 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree142) / 25) - point142) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree142) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth142) - ceiling142) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree143 : Q := ((2 * (1 + (1 / ceiling142))) / ((3 * b) * j))
def tierWidth143 : Q := ((3 * j) / (2 * degree143))
def ceiling143 : Q := (1000051218308265788943974954371 / 1000000000000000000000000000000)
theorem tierStep143 :
    (ceiling143 : Q) = (((down (grid * ((2 * tierWidth143) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling142 : Q) < (ceiling143 : Q) ∧
    (tierWidth143 : Q) > (1 : Q) ∧
    ((2 * tierWidth143) : Q) > (ceiling143 : Q) := by decide +kernel

def unitLoss143 : Q := (1 / ((3 * degree143) * b))
def point143 : Q := (((degree143 * tierWidth143) / 3) + unitLoss143)
def tierRaw143 : Q := (((b + (2 * xi)) + point143) + (unitLoss143 / ceiling142))
theorem tierRaw143Price :
    (tierRaw143 : Q) = (cap : Q) ∧
    ((cap - tierRaw143) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards143 :
    ((((((2 * tierWidth143) - ceiling143) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth143) - ceiling143) * b) - (unitLoss143 / ceiling142)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth143 * b) * (degree143 ^ 2)))) - 33) / (32 * (degree143 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth143 * b) / degree143) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree143 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree143) / 25) - point143) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree143) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth143) - ceiling143) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree144 : Q := ((2 * (1 + (1 / ceiling143))) / ((3 * b) * j))
def tierWidth144 : Q := ((3 * j) / (2 * degree144))
def ceiling144 : Q := (200012155609505732162190257657 / 200000000000000000000000000000)
theorem tierStep144 :
    (ceiling144 : Q) = (((down (grid * ((2 * tierWidth144) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling143 : Q) < (ceiling144 : Q) ∧
    (tierWidth144 : Q) > (1 : Q) ∧
    ((2 * tierWidth144) : Q) > (ceiling144 : Q) := by decide +kernel

def unitLoss144 : Q := (1 / ((3 * degree144) * b))
def point144 : Q := (((degree144 * tierWidth144) / 3) + unitLoss144)
def tierRaw144 : Q := (((b + (2 * xi)) + point144) + (unitLoss144 / ceiling143))
theorem tierRaw144Price :
    (tierRaw144 : Q) = (cap : Q) ∧
    ((cap - tierRaw144) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards144 :
    ((((((2 * tierWidth144) - ceiling144) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth144) - ceiling144) * b) - (unitLoss144 / ceiling143)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth144 * b) * (degree144 ^ 2)))) - 33) / (32 * (degree144 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth144 * b) / degree144) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree144 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree144) / 25) - point144) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree144) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth144) - ceiling144) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree145 : Q := ((2 * (1 + (1 / ceiling144))) / ((3 * b) * j))
def tierWidth145 : Q := ((3 * j) / (2 * degree145))
def ceiling145 : Q := (1000072121737915694221698263453 / 1000000000000000000000000000000)
theorem tierStep145 :
    (ceiling145 : Q) = (((down (grid * ((2 * tierWidth145) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling144 : Q) < (ceiling145 : Q) ∧
    (tierWidth145 : Q) > (1 : Q) ∧
    ((2 * tierWidth145) : Q) > (ceiling145 : Q) := by decide +kernel

def unitLoss145 : Q := (1 / ((3 * degree145) * b))
def point145 : Q := (((degree145 * tierWidth145) / 3) + unitLoss145)
def tierRaw145 : Q := (((b + (2 * xi)) + point145) + (unitLoss145 / ceiling144))
theorem tierRaw145Price :
    (tierRaw145 : Q) = (cap : Q) ∧
    ((cap - tierRaw145) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards145 :
    ((((((2 * tierWidth145) - ceiling145) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth145) - ceiling145) * b) - (unitLoss145 / ceiling144)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth145 * b) * (degree145 ^ 2)))) - 33) / (32 * (degree145 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth145 * b) / degree145) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree145 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree145) / 25) - point145) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree145) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth145) - ceiling145) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree146 : Q := ((2 * (1 + (1 / ceiling145))) / ((3 * b) * j))
def tierWidth146 : Q := ((3 * j) / (2 * degree146))
def ceiling146 : Q := (200017116428678397633903106827 / 200000000000000000000000000000)
theorem tierStep146 :
    (ceiling146 : Q) = (((down (grid * ((2 * tierWidth146) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling145 : Q) < (ceiling146 : Q) ∧
    (tierWidth146 : Q) > (1 : Q) ∧
    ((2 * tierWidth146) : Q) > (ceiling146 : Q) := by decide +kernel

def unitLoss146 : Q := (1 / ((3 * degree146) * b))
def point146 : Q := (((degree146 * tierWidth146) / 3) + unitLoss146)
def tierRaw146 : Q := (((b + (2 * xi)) + point146) + (unitLoss146 / ceiling145))
theorem tierRaw146Price :
    (tierRaw146 : Q) = (cap : Q) ∧
    ((cap - tierRaw146) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards146 :
    ((((((2 * tierWidth146) - ceiling146) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth146) - ceiling146) * b) - (unitLoss146 / ceiling145)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth146 * b) * (degree146 ^ 2)))) - 33) / (32 * (degree146 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth146 * b) / degree146) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree146 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree146) / 25) - point146) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree146) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth146) - ceiling146) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree147 : Q := ((2 * (1 + (1 / ceiling146))) / ((3 * b) * j))
def tierWidth147 : Q := ((3 * j) / (2 * degree147))
def ceiling147 : Q := (4000406216166570403222187803 / 4000000000000000000000000000)
theorem tierStep147 :
    (ceiling147 : Q) = (((down (grid * ((2 * tierWidth147) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling146 : Q) < (ceiling147 : Q) ∧
    (tierWidth147 : Q) > (1 : Q) ∧
    ((2 * tierWidth147) : Q) > (ceiling147 : Q) := by decide +kernel

def unitLoss147 : Q := (1 / ((3 * degree147) * b))
def point147 : Q := (((degree147 * tierWidth147) / 3) + unitLoss147)
def tierRaw147 : Q := (((b + (2 * xi)) + point147) + (unitLoss147 / ceiling146))
theorem tierRaw147Price :
    (tierRaw147 : Q) = (cap : Q) ∧
    ((cap - tierRaw147) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards147 :
    ((((((2 * tierWidth147) - ceiling147) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth147) - ceiling147) * b) - (unitLoss147 / ceiling146)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth147 * b) * (degree147 ^ 2)))) - 33) / (32 * (degree147 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth147 * b) / degree147) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree147 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree147) / 25) - point147) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree147) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth147) - ceiling147) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree148 : Q := ((2 * (1 + (1 / ceiling147))) / ((3 * b) * j))
def tierWidth148 : Q := ((3 * j) / (2 * degree148))
def ceiling148 : Q := (500060252878746044772429153967 / 500000000000000000000000000000)
theorem tierStep148 :
    (ceiling148 : Q) = (((down (grid * ((2 * tierWidth148) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling147 : Q) < (ceiling148 : Q) ∧
    (tierWidth148 : Q) > (1 : Q) ∧
    ((2 * tierWidth148) : Q) > (ceiling148 : Q) := by decide +kernel

def unitLoss148 : Q := (1 / ((3 * degree148) * b))
def point148 : Q := (((degree148 * tierWidth148) / 3) + unitLoss148)
def tierRaw148 : Q := (((b + (2 * xi)) + point148) + (unitLoss148 / ceiling147))
theorem tierRaw148Price :
    (tierRaw148 : Q) = (cap : Q) ∧
    ((cap - tierRaw148) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards148 :
    ((((((2 * tierWidth148) - ceiling148) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth148) - ceiling148) * b) - (unitLoss148 / ceiling147)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth148 * b) * (degree148 ^ 2)))) - 33) / (32 * (degree148 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth148 * b) / degree148) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree148 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree148) / 25) - point148) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree148) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth148) - ceiling148) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree149 : Q := ((2 * (1 + (1 / ceiling148))) / ((3 * b) * j))
def tierWidth149 : Q := ((3 * j) / (2 * degree149))
def ceiling149 : Q := (1000142992831768917053560920607 / 1000000000000000000000000000000)
theorem tierStep149 :
    (ceiling149 : Q) = (((down (grid * ((2 * tierWidth149) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling148 : Q) < (ceiling149 : Q) ∧
    (tierWidth149 : Q) > (1 : Q) ∧
    ((2 * tierWidth149) : Q) > (ceiling149 : Q) := by decide +kernel

def unitLoss149 : Q := (1 / ((3 * degree149) * b))
def point149 : Q := (((degree149 * tierWidth149) / 3) + unitLoss149)
def tierRaw149 : Q := (((b + (2 * xi)) + point149) + (unitLoss149 / ceiling148))
theorem tierRaw149Price :
    (tierRaw149 : Q) = (cap : Q) ∧
    ((cap - tierRaw149) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards149 :
    ((((((2 * tierWidth149) - ceiling149) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth149) - ceiling149) * b) - (unitLoss149 / ceiling148)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth149 * b) * (degree149 ^ 2)))) - 33) / (32 * (degree149 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth149 * b) / degree149) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree149 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree149) / 25) - point149) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree149) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth149) - ceiling149) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree150 : Q := ((2 * (1 + (1 / ceiling149))) / ((3 * b) * j))
def tierWidth150 : Q := ((3 * j) / (2 * degree150))
def ceiling150 : Q := (20003393484341862346203864319 / 20000000000000000000000000000)
theorem tierStep150 :
    (ceiling150 : Q) = (((down (grid * ((2 * tierWidth150) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling149 : Q) < (ceiling150 : Q) ∧
    (tierWidth150 : Q) > (1 : Q) ∧
    ((2 * tierWidth150) : Q) > (ceiling150 : Q) := by decide +kernel

def unitLoss150 : Q := (1 / ((3 * degree150) * b))
def point150 : Q := (((degree150 * tierWidth150) / 3) + unitLoss150)
def tierRaw150 : Q := (((b + (2 * xi)) + point150) + (unitLoss150 / ceiling149))
theorem tierRaw150Price :
    (tierRaw150 : Q) = (cap : Q) ∧
    ((cap - tierRaw150) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards150 :
    ((((((2 * tierWidth150) - ceiling150) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth150) - ceiling150) * b) - (unitLoss150 / ceiling149)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth150 * b) * (degree150 ^ 2)))) - 33) / (32 * (degree150 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth150 * b) / degree150) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree150 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree150) / 25) - point150) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree150) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth150) - ceiling150) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree151 : Q := ((2 * (1 + (1 / ceiling150))) / ((3 * b) * j))
def tierWidth151 : Q := ((3 * j) / (2 * degree151))
def ceiling151 : Q := (62512583216389618143007527461 / 62500000000000000000000000000)
theorem tierStep151 :
    (ceiling151 : Q) = (((down (grid * ((2 * tierWidth151) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling150 : Q) < (ceiling151 : Q) ∧
    (tierWidth151 : Q) > (1 : Q) ∧
    ((2 * tierWidth151) : Q) > (ceiling151 : Q) := by decide +kernel

def unitLoss151 : Q := (1 / ((3 * degree151) * b))
def point151 : Q := (((degree151 * tierWidth151) / 3) + unitLoss151)
def tierRaw151 : Q := (((b + (2 * xi)) + point151) + (unitLoss151 / ceiling150))
theorem tierRaw151Price :
    (tierRaw151 : Q) = (cap : Q) ∧
    ((cap - tierRaw151) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards151 :
    ((((((2 * tierWidth151) - ceiling151) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth151) - ceiling151) * b) - (unitLoss151 / ceiling150)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth151 * b) * (degree151 ^ 2)))) - 33) / (32 * (degree151 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth151 * b) / degree151) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree151 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree151) / 25) - point151) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree151) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth151) - ceiling151) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree152 : Q := ((2 * (1 + (1 / ceiling151))) / ((3 * b) * j))
def tierWidth152 : Q := ((3 * j) / (2 * degree152))
def ceiling152 : Q := (125029861428596217101895028213 / 125000000000000000000000000000)
theorem tierStep152 :
    (ceiling152 : Q) = (((down (grid * ((2 * tierWidth152) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling151 : Q) < (ceiling152 : Q) ∧
    (tierWidth152 : Q) > (1 : Q) ∧
    ((2 * tierWidth152) : Q) > (ceiling152 : Q) := by decide +kernel

def unitLoss152 : Q := (1 / ((3 * degree152) * b))
def point152 : Q := (((degree152 * tierWidth152) / 3) + unitLoss152)
def tierRaw152 : Q := (((b + (2 * xi)) + point152) + (unitLoss152 / ceiling151))
theorem tierRaw152Price :
    (tierRaw152 : Q) = (cap : Q) ∧
    ((cap - tierRaw152) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards152 :
    ((((((2 * tierWidth152) - ceiling152) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth152) - ceiling152) * b) - (unitLoss152 / ceiling151)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth152 * b) * (degree152 ^ 2)))) - 33) / (32 * (degree152 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth152 * b) / degree152) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree152 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree152) / 25) - point152) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree152) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth152) - ceiling152) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree153 : Q := ((2 * (1 + (1 / ceiling152))) / ((3 * b) * j))
def tierWidth153 : Q := ((3 * j) / (2 * degree153))
def ceiling153 : Q := (1000283453179534962267366910083 / 1000000000000000000000000000000)
theorem tierStep153 :
    (ceiling153 : Q) = (((down (grid * ((2 * tierWidth153) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling152 : Q) < (ceiling153 : Q) ∧
    (tierWidth153 : Q) > (1 : Q) ∧
    ((2 * tierWidth153) : Q) > (ceiling153 : Q) := by decide +kernel

def unitLoss153 : Q := (1 / ((3 * degree153) * b))
def point153 : Q := (((degree153 * tierWidth153) / 3) + unitLoss153)
def tierRaw153 : Q := (((b + (2 * xi)) + point153) + (unitLoss153 / ceiling152))
theorem tierRaw153Price :
    (tierRaw153 : Q) = (cap : Q) ∧
    ((cap - tierRaw153) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards153 :
    ((((((2 * tierWidth153) - ceiling153) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth153) - ceiling153) * b) - (unitLoss153 / ceiling152)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth153 * b) * (degree153 ^ 2)))) - 33) / (32 * (degree153 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth153 * b) / degree153) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree153 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree153) / 25) - point153) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree153) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth153) - ceiling153) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree154 : Q := ((2 * (1 + (1 / ceiling153))) / ((3 * b) * j))
def tierWidth154 : Q := ((3 * j) / (2 * degree154))
def ceiling154 : Q := (25008407994740881887579814147 / 25000000000000000000000000000)
theorem tierStep154 :
    (ceiling154 : Q) = (((down (grid * ((2 * tierWidth154) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling153 : Q) < (ceiling154 : Q) ∧
    (tierWidth154 : Q) > (1 : Q) ∧
    ((2 * tierWidth154) : Q) > (ceiling154 : Q) := by decide +kernel

def unitLoss154 : Q := (1 / ((3 * degree154) * b))
def point154 : Q := (((degree154 * tierWidth154) / 3) + unitLoss154)
def tierRaw154 : Q := (((b + (2 * xi)) + point154) + (unitLoss154 / ceiling153))
theorem tierRaw154Price :
    (tierRaw154 : Q) = (cap : Q) ∧
    ((cap - tierRaw154) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards154 :
    ((((((2 * tierWidth154) - ceiling154) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth154) - ceiling154) * b) - (unitLoss154 / ceiling153)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth154 * b) * (degree154 ^ 2)))) - 33) / (32 * (degree154 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth154 * b) / degree154) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree154 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree154) / 25) - point154) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree154) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth154) - ceiling154) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree155 : Q := ((2 * (1 + (1 / ceiling154))) / ((3 * b) * j))
def tierWidth155 : Q := ((3 * j) / (2 * degree155))
def ceiling155 : Q := (200079807191925647748460921759 / 200000000000000000000000000000)
theorem tierStep155 :
    (ceiling155 : Q) = (((down (grid * ((2 * tierWidth155) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling154 : Q) < (ceiling155 : Q) ∧
    (tierWidth155 : Q) > (1 : Q) ∧
    ((2 * tierWidth155) : Q) > (ceiling155 : Q) := by decide +kernel

def unitLoss155 : Q := (1 / ((3 * degree155) * b))
def point155 : Q := (((degree155 * tierWidth155) / 3) + unitLoss155)
def tierRaw155 : Q := (((b + (2 * xi)) + point155) + (unitLoss155 / ceiling154))
theorem tierRaw155Price :
    (tierRaw155 : Q) = (cap : Q) ∧
    ((cap - tierRaw155) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards155 :
    ((((((2 * tierWidth155) - ceiling155) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth155) - ceiling155) * b) - (unitLoss155 / ceiling154)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth155 * b) * (degree155 ^ 2)))) - 33) / (32 * (degree155 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth155 * b) / degree155) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree155 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree155) / 25) - point155) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree155) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth155) - ceiling155) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree156 : Q := ((2 * (1 + (1 / ceiling155))) / ((3 * b) * j))
def tierWidth156 : Q := ((3 * j) / (2 * degree156))
def ceiling156 : Q := (1000473432458752233982197825641 / 1000000000000000000000000000000)
theorem tierStep156 :
    (ceiling156 : Q) = (((down (grid * ((2 * tierWidth156) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling155 : Q) < (ceiling156 : Q) ∧
    (tierWidth156 : Q) > (1 : Q) ∧
    ((2 * tierWidth156) : Q) > (ceiling156 : Q) := by decide +kernel

def unitLoss156 : Q := (1 / ((3 * degree156) * b))
def point156 : Q := (((degree156 * tierWidth156) / 3) + unitLoss156)
def tierRaw156 : Q := (((b + (2 * xi)) + point156) + (unitLoss156 / ceiling155))
theorem tierRaw156Price :
    (tierRaw156 : Q) = (cap : Q) ∧
    ((cap - tierRaw156) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards156 :
    ((((((2 * tierWidth156) - ceiling156) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth156) - ceiling156) * b) - (unitLoss156 / ceiling155)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth156 * b) * (degree156 ^ 2)))) - 33) / (32 * (degree156 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth156 * b) / degree156) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree156 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree156) / 25) - point156) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree156) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth156) - ceiling156) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree157 : Q := ((2 * (1 + (1 / ceiling156))) / ((3 * b) * j))
def tierWidth157 : Q := ((3 * j) / (2 * degree157))
def ceiling157 : Q := (62535104912228647699713508671 / 62500000000000000000000000000)
theorem tierStep157 :
    (ceiling157 : Q) = (((down (grid * ((2 * tierWidth157) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling156 : Q) < (ceiling157 : Q) ∧
    (tierWidth157 : Q) > (1 : Q) ∧
    ((2 * tierWidth157) : Q) > (ceiling157 : Q) := by decide +kernel

def unitLoss157 : Q := (1 / ((3 * degree157) * b))
def point157 : Q := (((degree157 * tierWidth157) / 3) + unitLoss157)
def tierRaw157 : Q := (((b + (2 * xi)) + point157) + (unitLoss157 / ceiling156))
theorem tierRaw157Price :
    (tierRaw157 : Q) = (cap : Q) ∧
    ((cap - tierRaw157) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards157 :
    ((((((2 * tierWidth157) - ceiling157) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth157) - ceiling157) * b) - (unitLoss157 / ceiling156)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth157 * b) * (degree157 ^ 2)))) - 33) / (32 * (degree157 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth157 * b) / degree157) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree157 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree157) / 25) - point157) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree157) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth157) - ceiling157) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree158 : Q := ((2 * (1 + (1 / ceiling157))) / ((3 * b) * j))
def tierWidth158 : Q := ((3 * j) / (2 * degree158))
def ceiling158 : Q := (250166586026594596211749615937 / 250000000000000000000000000000)
theorem tierStep158 :
    (ceiling158 : Q) = (((down (grid * ((2 * tierWidth158) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling157 : Q) < (ceiling158 : Q) ∧
    (tierWidth158 : Q) > (1 : Q) ∧
    ((2 * tierWidth158) : Q) > (ceiling158 : Q) := by decide +kernel

def unitLoss158 : Q := (1 / ((3 * degree158) * b))
def point158 : Q := (((degree158 * tierWidth158) / 3) + unitLoss158)
def tierRaw158 : Q := (((b + (2 * xi)) + point158) + (unitLoss158 / ceiling157))
theorem tierRaw158Price :
    (tierRaw158 : Q) = (cap : Q) ∧
    ((cap - tierRaw158) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards158 :
    ((((((2 * tierWidth158) - ceiling158) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth158) - ceiling158) * b) - (unitLoss158 / ceiling157)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth158 * b) * (degree158 ^ 2)))) - 33) / (32 * (degree158 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth158 * b) / degree158) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree158 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree158) / 25) - point158) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree158) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth158) - ceiling158) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree159 : Q := ((2 * (1 + (1 / ceiling158))) / ((3 * b) * j))
def tierWidth159 : Q := ((3 * j) / (2 * degree159))
def ceiling159 : Q := (250197618016235515227824096393 / 250000000000000000000000000000)
theorem tierStep159 :
    (ceiling159 : Q) = (((down (grid * ((2 * tierWidth159) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling158 : Q) < (ceiling159 : Q) ∧
    (tierWidth159 : Q) > (1 : Q) ∧
    ((2 * tierWidth159) : Q) > (ceiling159 : Q) := by decide +kernel

def unitLoss159 : Q := (1 / ((3 * degree159) * b))
def point159 : Q := (((degree159 * tierWidth159) / 3) + unitLoss159)
def tierRaw159 : Q := (((b + (2 * xi)) + point159) + (unitLoss159 / ceiling158))
theorem tierRaw159Price :
    (tierRaw159 : Q) = (cap : Q) ∧
    ((cap - tierRaw159) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards159 :
    ((((((2 * tierWidth159) - ceiling159) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth159) - ceiling159) * b) - (unitLoss159 / ceiling158)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth159 * b) * (degree159 ^ 2)))) - 33) / (32 * (degree159 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth159 * b) / degree159) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree159 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree159) / 25) - point159) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree159) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth159) - ceiling159) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree160 : Q := ((2 * (1 + (1 / ceiling159))) / ((3 * b) * j))
def tierWidth160 : Q := ((3 * j) / (2 * degree160))
def ceiling160 : Q := (1563965101032165239941272751 / 1562500000000000000000000000)
theorem tierStep160 :
    (ceiling160 : Q) = (((down (grid * ((2 * tierWidth160) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling159 : Q) < (ceiling160 : Q) ∧
    (tierWidth160 : Q) > (1 : Q) ∧
    ((2 * tierWidth160) : Q) > (ceiling160 : Q) := by decide +kernel

def unitLoss160 : Q := (1 / ((3 * degree160) * b))
def point160 : Q := (((degree160 * tierWidth160) / 3) + unitLoss160)
def tierRaw160 : Q := (((b + (2 * xi)) + point160) + (unitLoss160 / ceiling159))
theorem tierRaw160Price :
    (tierRaw160 : Q) = (cap : Q) ∧
    ((cap - tierRaw160) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards160 :
    ((((((2 * tierWidth160) - ceiling160) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth160) - ceiling160) * b) - (unitLoss160 / ceiling159)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth160 * b) * (degree160 ^ 2)))) - 33) / (32 * (degree160 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth160 * b) / degree160) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree160 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree160) / 25) - point160) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree160) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth160) - ceiling160) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree161 : Q := ((2 * (1 + (1 / ceiling160))) / ((3 * b) * j))
def tierWidth161 : Q := ((3 * j) / (2 * degree161))
def ceiling161 : Q := (31284755748260066598438750913 / 31250000000000000000000000000)
theorem tierStep161 :
    (ceiling161 : Q) = (((down (grid * ((2 * tierWidth161) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling160 : Q) < (ceiling161 : Q) ∧
    (tierWidth161 : Q) > (1 : Q) ∧
    ((2 * tierWidth161) : Q) > (ceiling161 : Q) := by decide +kernel

def unitLoss161 : Q := (1 / ((3 * degree161) * b))
def point161 : Q := (((degree161 * tierWidth161) / 3) + unitLoss161)
def tierRaw161 : Q := (((b + (2 * xi)) + point161) + (unitLoss161 / ceiling160))
theorem tierRaw161Price :
    (tierRaw161 : Q) = (cap : Q) ∧
    ((cap - tierRaw161) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards161 :
    ((((((2 * tierWidth161) - ceiling161) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth161) - ceiling161) * b) - (unitLoss161 / ceiling160)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth161 * b) * (degree161 ^ 2)))) - 33) / (32 * (degree161 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth161 * b) / degree161) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree161 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree161) / 25) - point161) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree161) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth161) - ceiling161) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree162 : Q := ((2 * (1 + (1 / ceiling161))) / ((3 * b) * j))
def tierWidth162 : Q := ((3 * j) / (2 * degree162))
def ceiling162 : Q := (250329767480289140105830869347 / 250000000000000000000000000000)
theorem tierStep162 :
    (ceiling162 : Q) = (((down (grid * ((2 * tierWidth162) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling161 : Q) < (ceiling162 : Q) ∧
    (tierWidth162 : Q) > (1 : Q) ∧
    ((2 * tierWidth162) : Q) > (ceiling162 : Q) := by decide +kernel

def unitLoss162 : Q := (1 / ((3 * degree162) * b))
def point162 : Q := (((degree162 * tierWidth162) / 3) + unitLoss162)
def tierRaw162 : Q := (((b + (2 * xi)) + point162) + (unitLoss162 / ceiling161))
theorem tierRaw162Price :
    (tierRaw162 : Q) = (cap : Q) ∧
    ((cap - tierRaw162) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards162 :
    ((((((2 * tierWidth162) - ceiling162) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth162) - ceiling162) * b) - (unitLoss162 / ceiling161)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth162 * b) * (degree162 ^ 2)))) - 33) / (32 * (degree162 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth162 * b) / degree162) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree162 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree162) / 25) - point162) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree162) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth162) - ceiling162) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree163 : Q := ((2 * (1 + (1 / ceiling162))) / ((3 * b) * j))
def tierWidth163 : Q := ((3 * j) / (2 * degree163))
def ceiling163 : Q := (200312855728452513067588795213 / 200000000000000000000000000000)
theorem tierStep163 :
    (ceiling163 : Q) = (((down (grid * ((2 * tierWidth163) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling162 : Q) < (ceiling163 : Q) ∧
    (tierWidth163 : Q) > (1 : Q) ∧
    ((2 * tierWidth163) : Q) > (ceiling163 : Q) := by decide +kernel

def unitLoss163 : Q := (1 / ((3 * degree163) * b))
def point163 : Q := (((degree163 * tierWidth163) / 3) + unitLoss163)
def tierRaw163 : Q := (((b + (2 * xi)) + point163) + (unitLoss163 / ceiling162))
theorem tierRaw163Price :
    (tierRaw163 : Q) = (cap : Q) ∧
    ((cap - tierRaw163) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards163 :
    ((((((2 * tierWidth163) - ceiling163) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth163) - ceiling163) * b) - (unitLoss163 / ceiling162)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth163 * b) * (degree163 ^ 2)))) - 33) / (32 * (degree163 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth163 * b) / degree163) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree163 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree163) / 25) - point163) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree163) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth163) - ceiling163) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree164 : Q := ((2 * (1 + (1 / ceiling163))) / ((3 * b) * j))
def tierWidth164 : Q := ((3 * j) / (2 * degree164))
def ceiling164 : Q := (500927421608572632373836353117 / 500000000000000000000000000000)
theorem tierStep164 :
    (ceiling164 : Q) = (((down (grid * ((2 * tierWidth164) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling163 : Q) < (ceiling164 : Q) ∧
    (tierWidth164 : Q) > (1 : Q) ∧
    ((2 * tierWidth164) : Q) > (ceiling164 : Q) := by decide +kernel

def unitLoss164 : Q := (1 / ((3 * degree164) * b))
def point164 : Q := (((degree164 * tierWidth164) / 3) + unitLoss164)
def tierRaw164 : Q := (((b + (2 * xi)) + point164) + (unitLoss164 / ceiling163))
theorem tierRaw164Price :
    (tierRaw164 : Q) = (cap : Q) ∧
    ((cap - tierRaw164) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards164 :
    ((((((2 * tierWidth164) - ceiling164) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth164) - ceiling164) * b) - (unitLoss164 / ceiling163)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth164 * b) * (degree164 ^ 2)))) - 33) / (32 * (degree164 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth164 * b) / degree164) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree164 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree164) / 25) - point164) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree164) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth164) - ceiling164) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree165 : Q := ((2 * (1 + (1 / ceiling164))) / ((3 * b) * j))
def tierWidth165 : Q := ((3 * j) / (2 * degree165))
def ceiling165 : Q := (1002199060892924895585114691951 / 1000000000000000000000000000000)
theorem tierStep165 :
    (ceiling165 : Q) = (((down (grid * ((2 * tierWidth165) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling164 : Q) < (ceiling165 : Q) ∧
    (tierWidth165 : Q) > (1 : Q) ∧
    ((2 * tierWidth165) : Q) > (ceiling165 : Q) := by decide +kernel

def unitLoss165 : Q := (1 / ((3 * degree165) * b))
def point165 : Q := (((degree165 * tierWidth165) / 3) + unitLoss165)
def tierRaw165 : Q := (((b + (2 * xi)) + point165) + (unitLoss165 / ceiling164))
theorem tierRaw165Price :
    (tierRaw165 : Q) = (cap : Q) ∧
    ((cap - tierRaw165) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards165 :
    ((((((2 * tierWidth165) - ceiling165) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth165) - ceiling165) * b) - (unitLoss165 / ceiling164)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth165 * b) * (degree165 ^ 2)))) - 33) / (32 * (degree165 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth165 * b) / degree165) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree165 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree165) / 25) - point165) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree165) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth165) - ceiling165) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree166 : Q := ((2 * (1 + (1 / ceiling165))) / ((3 * b) * j))
def tierWidth166 : Q := ((3 * j) / (2 * degree166))
def ceiling166 : Q := (1002606709496774197045245868279 / 1000000000000000000000000000000)
theorem tierStep166 :
    (ceiling166 : Q) = (((down (grid * ((2 * tierWidth166) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling165 : Q) < (ceiling166 : Q) ∧
    (tierWidth166 : Q) > (1 : Q) ∧
    ((2 * tierWidth166) : Q) > (ceiling166 : Q) := by decide +kernel

def unitLoss166 : Q := (1 / ((3 * degree166) * b))
def point166 : Q := (((degree166 * tierWidth166) / 3) + unitLoss166)
def tierRaw166 : Q := (((b + (2 * xi)) + point166) + (unitLoss166 / ceiling165))
theorem tierRaw166Price :
    (tierRaw166 : Q) = (cap : Q) ∧
    ((cap - tierRaw166) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards166 :
    ((((((2 * tierWidth166) - ceiling166) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth166) - ceiling166) * b) - (unitLoss166 / ceiling165)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth166 * b) * (degree166 ^ 2)))) - 33) / (32 * (degree166 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth166 * b) / degree166) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree166 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree166) / 25) - point166) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree166) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth166) - ceiling166) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree167 : Q := ((2 * (1 + (1 / ceiling166))) / ((3 * b) * j))
def tierWidth167 : Q := ((3 * j) / (2 * degree167))
def ceiling167 : Q := (501544648275186503068085186337 / 500000000000000000000000000000)
theorem tierStep167 :
    (ceiling167 : Q) = (((down (grid * ((2 * tierWidth167) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling166 : Q) < (ceiling167 : Q) ∧
    (tierWidth167 : Q) > (1 : Q) ∧
    ((2 * tierWidth167) : Q) > (ceiling167 : Q) := by decide +kernel

def unitLoss167 : Q := (1 / ((3 * degree167) * b))
def point167 : Q := (((degree167 * tierWidth167) / 3) + unitLoss167)
def tierRaw167 : Q := (((b + (2 * xi)) + point167) + (unitLoss167 / ceiling166))
theorem tierRaw167Price :
    (tierRaw167 : Q) = (cap : Q) ∧
    ((cap - tierRaw167) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards167 :
    ((((((2 * tierWidth167) - ceiling167) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth167) - ceiling167) * b) - (unitLoss167 / ceiling166)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth167 * b) * (degree167 ^ 2)))) - 33) / (32 * (degree167 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth167 * b) / degree167) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree167 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree167) / 25) - point167) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree167) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth167) - ceiling167) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree168 : Q := ((2 * (1 + (1 / ceiling167))) / ((3 * b) * j))
def tierWidth168 : Q := ((3 * j) / (2 * degree168))
def ceiling168 : Q := (200732068831888795957414439453 / 200000000000000000000000000000)
theorem tierStep168 :
    (ceiling168 : Q) = (((down (grid * ((2 * tierWidth168) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling167 : Q) < (ceiling168 : Q) ∧
    (tierWidth168 : Q) > (1 : Q) ∧
    ((2 * tierWidth168) : Q) > (ceiling168 : Q) := by decide +kernel

def unitLoss168 : Q := (1 / ((3 * degree168) * b))
def point168 : Q := (((degree168 * tierWidth168) / 3) + unitLoss168)
def tierRaw168 : Q := (((b + (2 * xi)) + point168) + (unitLoss168 / ceiling167))
theorem tierRaw168Price :
    (tierRaw168 : Q) = (cap : Q) ∧
    ((cap - tierRaw168) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards168 :
    ((((((2 * tierWidth168) - ceiling168) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth168) - ceiling168) * b) - (unitLoss168 / ceiling167)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth168 * b) * (degree168 ^ 2)))) - 33) / (32 * (degree168 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth168 * b) / degree168) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree168 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree168) / 25) - point168) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree168) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth168) - ceiling168) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree169 : Q := ((2 * (1 + (1 / ceiling168))) / ((3 * b) * j))
def tierWidth169 : Q := ((3 * j) / (2 * degree169))
def ceiling169 : Q := (251083928060454702635857830023 / 250000000000000000000000000000)
theorem tierStep169 :
    (ceiling169 : Q) = (((down (grid * ((2 * tierWidth169) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling168 : Q) < (ceiling169 : Q) ∧
    (tierWidth169 : Q) > (1 : Q) ∧
    ((2 * tierWidth169) : Q) > (ceiling169 : Q) := by decide +kernel

def unitLoss169 : Q := (1 / ((3 * degree169) * b))
def point169 : Q := (((degree169 * tierWidth169) / 3) + unitLoss169)
def tierRaw169 : Q := (((b + (2 * xi)) + point169) + (unitLoss169 / ceiling168))
theorem tierRaw169Price :
    (tierRaw169 : Q) = (cap : Q) ∧
    ((cap - tierRaw169) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards169 :
    ((((((2 * tierWidth169) - ceiling169) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth169) - ceiling169) * b) - (unitLoss169 / ceiling168)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth169 * b) * (degree169 ^ 2)))) - 33) / (32 * (degree169 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth169 * b) / degree169) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree169 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree169) / 25) - point169) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree169) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth169) - ceiling169) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree170 : Q := ((2 * (1 + (1 / ceiling169))) / ((3 * b) * j))
def tierWidth170 : Q := ((3 * j) / (2 * degree170))
def ceiling170 : Q := (1005133961626827873266763802011 / 1000000000000000000000000000000)
theorem tierStep170 :
    (ceiling170 : Q) = (((down (grid * ((2 * tierWidth170) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling169 : Q) < (ceiling170 : Q) ∧
    (tierWidth170 : Q) > (1 : Q) ∧
    ((2 * tierWidth170) : Q) > (ceiling170 : Q) := by decide +kernel

def unitLoss170 : Q := (1 / ((3 * degree170) * b))
def point170 : Q := (((degree170 * tierWidth170) / 3) + unitLoss170)
def tierRaw170 : Q := (((b + (2 * xi)) + point170) + (unitLoss170 / ceiling169))
theorem tierRaw170Price :
    (tierRaw170 : Q) = (cap : Q) ∧
    ((cap - tierRaw170) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards170 :
    ((((((2 * tierWidth170) - ceiling170) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth170) - ceiling170) * b) - (unitLoss170 / ceiling169)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth170 * b) * (degree170 ^ 2)))) - 33) / (32 * (degree170 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth170 * b) / degree170) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree170 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree170) / 25) - point170) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree170) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth170) - ceiling170) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree171 : Q := ((2 * (1 + (1 / ceiling170))) / ((3 * b) * j))
def tierWidth171 : Q := ((3 * j) / (2 * degree171))
def ceiling171 : Q := (1006076756827441747348825772781 / 1000000000000000000000000000000)
theorem tierStep171 :
    (ceiling171 : Q) = (((down (grid * ((2 * tierWidth171) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling170 : Q) < (ceiling171 : Q) ∧
    (tierWidth171 : Q) > (1 : Q) ∧
    ((2 * tierWidth171) : Q) > (ceiling171 : Q) := by decide +kernel

def unitLoss171 : Q := (1 / ((3 * degree171) * b))
def point171 : Q := (((degree171 * tierWidth171) / 3) + unitLoss171)
def tierRaw171 : Q := (((b + (2 * xi)) + point171) + (unitLoss171 / ceiling170))
theorem tierRaw171Price :
    (tierRaw171 : Q) = (cap : Q) ∧
    ((cap - tierRaw171) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards171 :
    ((((((2 * tierWidth171) - ceiling171) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth171) - ceiling171) * b) - (unitLoss171 / ceiling170)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth171 * b) * (degree171 ^ 2)))) - 33) / (32 * (degree171 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth171 * b) / degree171) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree171 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree171) / 25) - point171) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree171) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth171) - ceiling171) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree172 : Q := ((2 * (1 + (1 / ceiling171))) / ((3 * b) * j))
def tierWidth172 : Q := ((3 * j) / (2 * degree172))
def ceiling172 : Q := (1007189305582259124610822957677 / 1000000000000000000000000000000)
theorem tierStep172 :
    (ceiling172 : Q) = (((down (grid * ((2 * tierWidth172) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling171 : Q) < (ceiling172 : Q) ∧
    (tierWidth172 : Q) > (1 : Q) ∧
    ((2 * tierWidth172) : Q) > (ceiling172 : Q) := by decide +kernel

def unitLoss172 : Q := (1 / ((3 * degree172) * b))
def point172 : Q := (((degree172 * tierWidth172) / 3) + unitLoss172)
def tierRaw172 : Q := (((b + (2 * xi)) + point172) + (unitLoss172 / ceiling171))
theorem tierRaw172Price :
    (tierRaw172 : Q) = (cap : Q) ∧
    ((cap - tierRaw172) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards172 :
    ((((((2 * tierWidth172) - ceiling172) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth172) - ceiling172) * b) - (unitLoss172 / ceiling171)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth172 * b) * (degree172 ^ 2)))) - 33) / (32 * (degree172 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth172 * b) / degree172) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree172 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree172) / 25) - point172) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree172) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth172) - ceiling172) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree173 : Q := ((2 * (1 + (1 / ceiling172))) / ((3 * b) * j))
def tierWidth173 : Q := ((3 * j) / (2 * degree173))
def ceiling173 : Q := (1008500828244858037622027031763 / 1000000000000000000000000000000)
theorem tierStep173 :
    (ceiling173 : Q) = (((down (grid * ((2 * tierWidth173) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling172 : Q) < (ceiling173 : Q) ∧
    (tierWidth173 : Q) > (1 : Q) ∧
    ((2 * tierWidth173) : Q) > (ceiling173 : Q) := by decide +kernel

def unitLoss173 : Q := (1 / ((3 * degree173) * b))
def point173 : Q := (((degree173 * tierWidth173) / 3) + unitLoss173)
def tierRaw173 : Q := (((b + (2 * xi)) + point173) + (unitLoss173 / ceiling172))
theorem tierRaw173Price :
    (tierRaw173 : Q) = (cap : Q) ∧
    ((cap - tierRaw173) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards173 :
    ((((((2 * tierWidth173) - ceiling173) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth173) - ceiling173) * b) - (unitLoss173 / ceiling172)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth173 * b) * (degree173 ^ 2)))) - 33) / (32 * (degree173 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth173 * b) / degree173) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree173 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree173) / 25) - point173) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree173) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth173) - ceiling173) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree174 : Q := ((2 * (1 + (1 / ceiling173))) / ((3 * b) * j))
def tierWidth174 : Q := ((3 * j) / (2 * degree174))
def ceiling174 : Q := (202009008870147730837077935693 / 200000000000000000000000000000)
theorem tierStep174 :
    (ceiling174 : Q) = (((down (grid * ((2 * tierWidth174) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling173 : Q) < (ceiling174 : Q) ∧
    (tierWidth174 : Q) > (1 : Q) ∧
    ((2 * tierWidth174) : Q) > (ceiling174 : Q) := by decide +kernel

def unitLoss174 : Q := (1 / ((3 * degree174) * b))
def point174 : Q := (((degree174 * tierWidth174) / 3) + unitLoss174)
def tierRaw174 : Q := (((b + (2 * xi)) + point174) + (unitLoss174 / ceiling173))
theorem tierRaw174Price :
    (tierRaw174 : Q) = (cap : Q) ∧
    ((cap - tierRaw174) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards174 :
    ((((((2 * tierWidth174) - ceiling174) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth174) - ceiling174) * b) - (unitLoss174 / ceiling173)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth174 * b) * (degree174 ^ 2)))) - 33) / (32 * (degree174 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth174 * b) / degree174) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree174 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree174) / 25) - point174) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree174) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth174) - ceiling174) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree175 : Q := ((2 * (1 + (1 / ceiling174))) / ((3 * b) * j))
def tierWidth175 : Q := ((3 * j) / (2 * degree175))
def ceiling175 : Q := (1011860655748954954050461450553 / 1000000000000000000000000000000)
theorem tierStep175 :
    (ceiling175 : Q) = (((down (grid * ((2 * tierWidth175) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling174 : Q) < (ceiling175 : Q) ∧
    (tierWidth175 : Q) > (1 : Q) ∧
    ((2 * tierWidth175) : Q) > (ceiling175 : Q) := by decide +kernel

def unitLoss175 : Q := (1 / ((3 * degree175) * b))
def point175 : Q := (((degree175 * tierWidth175) / 3) + unitLoss175)
def tierRaw175 : Q := (((b + (2 * xi)) + point175) + (unitLoss175 / ceiling174))
theorem tierRaw175Price :
    (tierRaw175 : Q) = (cap : Q) ∧
    ((cap - tierRaw175) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards175 :
    ((((((2 * tierWidth175) - ceiling175) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth175) - ceiling175) * b) - (unitLoss175 / ceiling174)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth175 * b) * (degree175 ^ 2)))) - 33) / (32 * (degree175 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth175 * b) / degree175) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree175 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree175) / 25) - point175) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree175) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth175) - ceiling175) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree176 : Q := ((2 * (1 + (1 / ceiling175))) / ((3 * b) * j))
def tierWidth176 : Q := ((3 * j) / (2 * degree176))
def ceiling176 : Q := (253497948765890084149006072119 / 250000000000000000000000000000)
theorem tierStep176 :
    (ceiling176 : Q) = (((down (grid * ((2 * tierWidth176) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling175 : Q) < (ceiling176 : Q) ∧
    (tierWidth176 : Q) > (1 : Q) ∧
    ((2 * tierWidth176) : Q) > (ceiling176 : Q) := by decide +kernel

def unitLoss176 : Q := (1 / ((3 * degree176) * b))
def point176 : Q := (((degree176 * tierWidth176) / 3) + unitLoss176)
def tierRaw176 : Q := (((b + (2 * xi)) + point176) + (unitLoss176 / ceiling175))
theorem tierRaw176Price :
    (tierRaw176 : Q) = (cap : Q) ∧
    ((cap - tierRaw176) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards176 :
    ((((((2 * tierWidth176) - ceiling176) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth176) - ceiling176) * b) - (unitLoss176 / ceiling175)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth176 * b) * (degree176 ^ 2)))) - 33) / (32 * (degree176 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth176 * b) / degree176) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree176 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree176) / 25) - point176) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree176) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth176) - ceiling176) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree177 : Q := ((2 * (1 + (1 / ceiling176))) / ((3 * b) * j))
def tierWidth177 : Q := ((3 * j) / (2 * degree177))
def ceiling177 : Q := (508244197267475499293959332149 / 500000000000000000000000000000)
theorem tierStep177 :
    (ceiling177 : Q) = (((down (grid * ((2 * tierWidth177) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling176 : Q) < (ceiling177 : Q) ∧
    (tierWidth177 : Q) > (1 : Q) ∧
    ((2 * tierWidth177) : Q) > (ceiling177 : Q) := by decide +kernel

def unitLoss177 : Q := (1 / ((3 * degree177) * b))
def point177 : Q := (((degree177 * tierWidth177) / 3) + unitLoss177)
def tierRaw177 : Q := (((b + (2 * xi)) + point177) + (unitLoss177 / ceiling176))
theorem tierRaw177Price :
    (tierRaw177 : Q) = (cap : Q) ∧
    ((cap - tierRaw177) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards177 :
    ((((((2 * tierWidth177) - ceiling177) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth177) - ceiling177) * b) - (unitLoss177 / ceiling176)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth177 * b) * (degree177 ^ 2)))) - 33) / (32 * (degree177 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth177 * b) / degree177) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree177 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree177) / 25) - point177) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree177) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth177) - ceiling177) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree178 : Q := ((2 * (1 + (1 / ceiling177))) / ((3 * b) * j))
def tierWidth178 : Q := ((3 * j) / (2 * degree178))
def ceiling178 : Q := (509703206642880124980105912709 / 500000000000000000000000000000)
theorem tierStep178 :
    (ceiling178 : Q) = (((down (grid * ((2 * tierWidth178) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling177 : Q) < (ceiling178 : Q) ∧
    (tierWidth178 : Q) > (1 : Q) ∧
    ((2 * tierWidth178) : Q) > (ceiling178 : Q) := by decide +kernel

def unitLoss178 : Q := (1 / ((3 * degree178) * b))
def point178 : Q := (((degree178 * tierWidth178) / 3) + unitLoss178)
def tierRaw178 : Q := (((b + (2 * xi)) + point178) + (unitLoss178 / ceiling177))
theorem tierRaw178Price :
    (tierRaw178 : Q) = (cap : Q) ∧
    ((cap - tierRaw178) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards178 :
    ((((((2 * tierWidth178) - ceiling178) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth178) - ceiling178) * b) - (unitLoss178 / ceiling177)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth178 * b) * (degree178 ^ 2)))) - 33) / (32 * (degree178 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth178 * b) / degree178) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree178 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree178) / 25) - point178) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree178) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth178) - ceiling178) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree179 : Q := ((2 * (1 + (1 / ceiling178))) / ((3 * b) * j))
def tierWidth179 : Q := ((3 * j) / (2 * degree179))
def ceiling179 : Q := (127850980127109608833073530901 / 125000000000000000000000000000)
theorem tierStep179 :
    (ceiling179 : Q) = (((down (grid * ((2 * tierWidth179) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling178 : Q) < (ceiling179 : Q) ∧
    (tierWidth179 : Q) > (1 : Q) ∧
    ((2 * tierWidth179) : Q) > (ceiling179 : Q) := by decide +kernel

def unitLoss179 : Q := (1 / ((3 * degree179) * b))
def point179 : Q := (((degree179 * tierWidth179) / 3) + unitLoss179)
def tierRaw179 : Q := (((b + (2 * xi)) + point179) + (unitLoss179 / ceiling178))
theorem tierRaw179Price :
    (tierRaw179 : Q) = (cap : Q) ∧
    ((cap - tierRaw179) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards179 :
    ((((((2 * tierWidth179) - ceiling179) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth179) - ceiling179) * b) - (unitLoss179 / ceiling178)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth179 * b) * (degree179 ^ 2)))) - 33) / (32 * (degree179 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth179 * b) / degree179) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree179 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree179) / 25) - point179) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree179) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth179) - ceiling179) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree180 : Q := ((2 * (1 + (1 / ceiling179))) / ((3 * b) * j))
def tierWidth180 : Q := ((3 * j) / (2 * degree180))
def ceiling180 : Q := (513380187062030295442166502623 / 500000000000000000000000000000)
theorem tierStep180 :
    (ceiling180 : Q) = (((down (grid * ((2 * tierWidth180) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling179 : Q) < (ceiling180 : Q) ∧
    (tierWidth180 : Q) > (1 : Q) ∧
    ((2 * tierWidth180) : Q) > (ceiling180 : Q) := by decide +kernel

def unitLoss180 : Q := (1 / ((3 * degree180) * b))
def point180 : Q := (((degree180 * tierWidth180) / 3) + unitLoss180)
def tierRaw180 : Q := (((b + (2 * xi)) + point180) + (unitLoss180 / ceiling179))
theorem tierRaw180Price :
    (tierRaw180 : Q) = (cap : Q) ∧
    ((cap - tierRaw180) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards180 :
    ((((((2 * tierWidth180) - ceiling180) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth180) - ceiling180) * b) - (unitLoss180 / ceiling179)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth180 * b) * (degree180 ^ 2)))) - 33) / (32 * (degree180 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth180 * b) / degree180) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree180 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree180) / 25) - point180) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree180) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth180) - ceiling180) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree181 : Q := ((2 * (1 + (1 / ceiling180))) / ((3 * b) * j))
def tierWidth181 : Q := ((3 * j) / (2 * degree181))
def ceiling181 : Q := (1031336638551896529713927600099 / 1000000000000000000000000000000)
theorem tierStep181 :
    (ceiling181 : Q) = (((down (grid * ((2 * tierWidth181) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling180 : Q) < (ceiling181 : Q) ∧
    (tierWidth181 : Q) > (1 : Q) ∧
    ((2 * tierWidth181) : Q) > (ceiling181 : Q) := by decide +kernel

def unitLoss181 : Q := (1 / ((3 * degree181) * b))
def point181 : Q := (((degree181 * tierWidth181) / 3) + unitLoss181)
def tierRaw181 : Q := (((b + (2 * xi)) + point181) + (unitLoss181 / ceiling180))
theorem tierRaw181Price :
    (tierRaw181 : Q) = (cap : Q) ∧
    ((cap - tierRaw181) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards181 :
    ((((((2 * tierWidth181) - ceiling181) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth181) - ceiling181) * b) - (unitLoss181 / ceiling180)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth181 * b) * (degree181 ^ 2)))) - 33) / (32 * (degree181 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth181 * b) / degree181) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree181 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree181) / 25) - point181) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree181) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth181) - ceiling181) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree182 : Q := ((2 * (1 + (1 / ceiling181))) / ((3 * b) * j))
def tierWidth182 : Q := ((3 * j) / (2 * degree182))
def ceiling182 : Q := (64788301029761055835955662993 / 62500000000000000000000000000)
theorem tierStep182 :
    (ceiling182 : Q) = (((down (grid * ((2 * tierWidth182) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling181 : Q) < (ceiling182 : Q) ∧
    (tierWidth182 : Q) > (1 : Q) ∧
    ((2 * tierWidth182) : Q) > (ceiling182 : Q) := by decide +kernel

def unitLoss182 : Q := (1 / ((3 * degree182) * b))
def point182 : Q := (((degree182 * tierWidth182) / 3) + unitLoss182)
def tierRaw182 : Q := (((b + (2 * xi)) + point182) + (unitLoss182 / ceiling181))
theorem tierRaw182Price :
    (tierRaw182 : Q) = (cap : Q) ∧
    ((cap - tierRaw182) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards182 :
    ((((((2 * tierWidth182) - ceiling182) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth182) - ceiling182) * b) - (unitLoss182 / ceiling181)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth182 * b) * (degree182 ^ 2)))) - 33) / (32 * (degree182 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth182 * b) / degree182) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree182 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree182) / 25) - point182) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree182) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth182) - ceiling182) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree183 : Q := ((2 * (1 + (1 / ceiling182))) / ((3 * b) * j))
def tierWidth183 : Q := ((3 * j) / (2 * degree183))
def ceiling183 : Q := (521333263750966178551586405391 / 500000000000000000000000000000)
theorem tierStep183 :
    (ceiling183 : Q) = (((down (grid * ((2 * tierWidth183) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling182 : Q) < (ceiling183 : Q) ∧
    (tierWidth183 : Q) > (1 : Q) ∧
    ((2 * tierWidth183) : Q) > (ceiling183 : Q) := by decide +kernel

def unitLoss183 : Q := (1 / ((3 * degree183) * b))
def point183 : Q := (((degree183 * tierWidth183) / 3) + unitLoss183)
def tierRaw183 : Q := (((b + (2 * xi)) + point183) + (unitLoss183 / ceiling182))
theorem tierRaw183Price :
    (tierRaw183 : Q) = (cap : Q) ∧
    ((cap - tierRaw183) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards183 :
    ((((((2 * tierWidth183) - ceiling183) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth183) - ceiling183) * b) - (unitLoss183 / ceiling182)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth183 * b) * (degree183 ^ 2)))) - 33) / (32 * (degree183 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth183 * b) / degree183) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree183 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree183) / 25) - point183) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree183) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth183) - ceiling183) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree184 : Q := ((2 * (1 + (1 / ceiling183))) / ((3 * b) * j))
def tierWidth184 : Q := ((3 * j) / (2 * degree184))
def ceiling184 : Q := (524786914150751904221112516021 / 500000000000000000000000000000)
theorem tierStep184 :
    (ceiling184 : Q) = (((down (grid * ((2 * tierWidth184) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling183 : Q) < (ceiling184 : Q) ∧
    (tierWidth184 : Q) > (1 : Q) ∧
    ((2 * tierWidth184) : Q) > (ceiling184 : Q) := by decide +kernel

def unitLoss184 : Q := (1 / ((3 * degree184) * b))
def point184 : Q := (((degree184 * tierWidth184) / 3) + unitLoss184)
def tierRaw184 : Q := (((b + (2 * xi)) + point184) + (unitLoss184 / ceiling183))
theorem tierRaw184Price :
    (tierRaw184 : Q) = (cap : Q) ∧
    ((cap - tierRaw184) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards184 :
    ((((((2 * tierWidth184) - ceiling184) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth184) - ceiling184) * b) - (unitLoss184 / ceiling183)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth184 * b) * (degree184 ^ 2)))) - 33) / (32 * (degree184 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth184 * b) / degree184) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree184 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree184) / 25) - point184) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree184) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth184) - ceiling184) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree185 : Q := ((2 * (1 + (1 / ceiling184))) / ((3 * b) * j))
def tierWidth185 : Q := ((3 * j) / (2 * degree185))
def ceiling185 : Q := (1057405238239176997637336316369 / 1000000000000000000000000000000)
theorem tierStep185 :
    (ceiling185 : Q) = (((down (grid * ((2 * tierWidth185) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling184 : Q) < (ceiling185 : Q) ∧
    (tierWidth185 : Q) > (1 : Q) ∧
    ((2 * tierWidth185) : Q) > (ceiling185 : Q) := by decide +kernel

def unitLoss185 : Q := (1 / ((3 * degree185) * b))
def point185 : Q := (((degree185 * tierWidth185) / 3) + unitLoss185)
def tierRaw185 : Q := (((b + (2 * xi)) + point185) + (unitLoss185 / ceiling184))
theorem tierRaw185Price :
    (tierRaw185 : Q) = (cap : Q) ∧
    ((cap - tierRaw185) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards185 :
    ((((((2 * tierWidth185) - ceiling185) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth185) - ceiling185) * b) - (unitLoss185 / ceiling184)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth185 * b) * (degree185 ^ 2)))) - 33) / (32 * (degree185 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth185 * b) / degree185) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree185 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree185) / 25) - point185) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree185) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth185) - ceiling185) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree186 : Q := ((2 * (1 + (1 / ceiling185))) / ((3 * b) * j))
def tierWidth186 : Q := ((3 * j) / (2 * degree186))
def ceiling186 : Q := (1066220783462332359143278347537 / 1000000000000000000000000000000)
theorem tierStep186 :
    (ceiling186 : Q) = (((down (grid * ((2 * tierWidth186) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling185 : Q) < (ceiling186 : Q) ∧
    (tierWidth186 : Q) > (1 : Q) ∧
    ((2 * tierWidth186) : Q) > (ceiling186 : Q) := by decide +kernel

def unitLoss186 : Q := (1 / ((3 * degree186) * b))
def point186 : Q := (((degree186 * tierWidth186) / 3) + unitLoss186)
def tierRaw186 : Q := (((b + (2 * xi)) + point186) + (unitLoss186 / ceiling185))
theorem tierRaw186Price :
    (tierRaw186 : Q) = (cap : Q) ∧
    ((cap - tierRaw186) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards186 :
    ((((((2 * tierWidth186) - ceiling186) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth186) - ceiling186) * b) - (unitLoss186 / ceiling185)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth186 * b) * (degree186 ^ 2)))) - 33) / (32 * (degree186 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth186 * b) / degree186) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree186 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree186) / 25) - point186) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree186) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth186) - ceiling186) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree187 : Q := ((2 * (1 + (1 / ceiling186))) / ((3 * b) * j))
def tierWidth187 : Q := ((3 * j) / (2 * degree187))
def ceiling187 : Q := (1076064185842541981585850357351 / 1000000000000000000000000000000)
theorem tierStep187 :
    (ceiling187 : Q) = (((down (grid * ((2 * tierWidth187) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling186 : Q) < (ceiling187 : Q) ∧
    (tierWidth187 : Q) > (1 : Q) ∧
    ((2 * tierWidth187) : Q) > (ceiling187 : Q) := by decide +kernel

def unitLoss187 : Q := (1 / ((3 * degree187) * b))
def point187 : Q := (((degree187 * tierWidth187) / 3) + unitLoss187)
def tierRaw187 : Q := (((b + (2 * xi)) + point187) + (unitLoss187 / ceiling186))
theorem tierRaw187Price :
    (tierRaw187 : Q) = (cap : Q) ∧
    ((cap - tierRaw187) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards187 :
    ((((((2 * tierWidth187) - ceiling187) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth187) - ceiling187) * b) - (unitLoss187 / ceiling186)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth187 * b) * (degree187 ^ 2)))) - 33) / (32 * (degree187 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth187 * b) / degree187) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree187 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree187) / 25) - point187) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree187) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth187) - ceiling187) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree188 : Q := ((2 * (1 + (1 / ceiling187))) / ((3 * b) * j))
def tierWidth188 : Q := ((3 * j) / (2 * degree188))
def ceiling188 : Q := (1086956505153755822969350163597 / 1000000000000000000000000000000)
theorem tierStep188 :
    (ceiling188 : Q) = (((down (grid * ((2 * tierWidth188) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling187 : Q) < (ceiling188 : Q) ∧
    (tierWidth188 : Q) > (1 : Q) ∧
    ((2 * tierWidth188) : Q) > (ceiling188 : Q) := by decide +kernel

def unitLoss188 : Q := (1 / ((3 * degree188) * b))
def point188 : Q := (((degree188 * tierWidth188) / 3) + unitLoss188)
def tierRaw188 : Q := (((b + (2 * xi)) + point188) + (unitLoss188 / ceiling187))
theorem tierRaw188Price :
    (tierRaw188 : Q) = (cap : Q) ∧
    ((cap - tierRaw188) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards188 :
    ((((((2 * tierWidth188) - ceiling188) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth188) - ceiling188) * b) - (unitLoss188 / ceiling187)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth188 * b) * (degree188 ^ 2)))) - 33) / (32 * (degree188 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth188 * b) / degree188) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree188 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree188) / 25) - point188) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree188) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth188) - ceiling188) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree189 : Q := ((2 * (1 + (1 / ceiling188))) / ((3 * b) * j))
def tierWidth189 : Q := ((3 * j) / (2 * degree189))
def ceiling189 : Q := (549444878656995775260908538399 / 500000000000000000000000000000)
theorem tierStep189 :
    (ceiling189 : Q) = (((down (grid * ((2 * tierWidth189) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling188 : Q) < (ceiling189 : Q) ∧
    (tierWidth189 : Q) > (1 : Q) ∧
    ((2 * tierWidth189) : Q) > (ceiling189 : Q) := by decide +kernel

def unitLoss189 : Q := (1 / ((3 * degree189) * b))
def point189 : Q := (((degree189 * tierWidth189) / 3) + unitLoss189)
def tierRaw189 : Q := (((b + (2 * xi)) + point189) + (unitLoss189 / ceiling188))
theorem tierRaw189Price :
    (tierRaw189 : Q) = (cap : Q) ∧
    ((cap - tierRaw189) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards189 :
    ((((((2 * tierWidth189) - ceiling189) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth189) - ceiling189) * b) - (unitLoss189 / ceiling188)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth189 * b) * (degree189 ^ 2)))) - 33) / (32 * (degree189 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth189 * b) / degree189) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree189 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree189) / 25) - point189) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree189) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth189) - ceiling189) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree190 : Q := ((2 * (1 + (1 / ceiling189))) / ((3 * b) * j))
def tierWidth190 : Q := ((3 * j) / (2 * degree190))
def ceiling190 : Q := (1111821242883608190750495839709 / 1000000000000000000000000000000)
theorem tierStep190 :
    (ceiling190 : Q) = (((down (grid * ((2 * tierWidth190) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling189 : Q) < (ceiling190 : Q) ∧
    (tierWidth190 : Q) > (1 : Q) ∧
    ((2 * tierWidth190) : Q) > (ceiling190 : Q) := by decide +kernel

def unitLoss190 : Q := (1 / ((3 * degree190) * b))
def point190 : Q := (((degree190 * tierWidth190) / 3) + unitLoss190)
def tierRaw190 : Q := (((b + (2 * xi)) + point190) + (unitLoss190 / ceiling189))
theorem tierRaw190Price :
    (tierRaw190 : Q) = (cap : Q) ∧
    ((cap - tierRaw190) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards190 :
    ((((((2 * tierWidth190) - ceiling190) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth190) - ceiling190) * b) - (unitLoss190 / ceiling189)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth190 * b) * (degree190 ^ 2)))) - 33) / (32 * (degree190 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth190 * b) / degree190) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree190 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree190) / 25) - point190) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree190) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth190) - ceiling190) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree191 : Q := ((2 * (1 + (1 / ceiling190))) / ((3 * b) * j))
def tierWidth191 : Q := ((3 * j) / (2 * degree191))
def ceiling191 : Q := (225133894558094145521981672787 / 200000000000000000000000000000)
theorem tierStep191 :
    (ceiling191 : Q) = (((down (grid * ((2 * tierWidth191) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling190 : Q) < (ceiling191 : Q) ∧
    (tierWidth191 : Q) > (1 : Q) ∧
    ((2 * tierWidth191) : Q) > (ceiling191 : Q) := by decide +kernel

def unitLoss191 : Q := (1 / ((3 * degree191) * b))
def point191 : Q := (((degree191 * tierWidth191) / 3) + unitLoss191)
def tierRaw191 : Q := (((b + (2 * xi)) + point191) + (unitLoss191 / ceiling190))
theorem tierRaw191Price :
    (tierRaw191 : Q) = (cap : Q) ∧
    ((cap - tierRaw191) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards191 :
    ((((((2 * tierWidth191) - ceiling191) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth191) - ceiling191) * b) - (unitLoss191 / ceiling190)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth191 * b) * (degree191 ^ 2)))) - 33) / (32 * (degree191 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth191 * b) / degree191) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree191 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree191) / 25) - point191) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree191) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth191) - ceiling191) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree192 : Q := ((2 * (1 + (1 / ceiling191))) / ((3 * b) * j))
def tierWidth192 : Q := ((3 * j) / (2 * degree192))
def ceiling192 : Q := (142539075707648270361840066487 / 125000000000000000000000000000)
theorem tierStep192 :
    (ceiling192 : Q) = (((down (grid * ((2 * tierWidth192) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling191 : Q) < (ceiling192 : Q) ∧
    (tierWidth192 : Q) > (1 : Q) ∧
    ((2 * tierWidth192) : Q) > (ceiling192 : Q) := by decide +kernel

def unitLoss192 : Q := (1 / ((3 * degree192) * b))
def point192 : Q := (((degree192 * tierWidth192) / 3) + unitLoss192)
def tierRaw192 : Q := (((b + (2 * xi)) + point192) + (unitLoss192 / ceiling191))
theorem tierRaw192Price :
    (tierRaw192 : Q) = (cap : Q) ∧
    ((cap - tierRaw192) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards192 :
    ((((((2 * tierWidth192) - ceiling192) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth192) - ceiling192) * b) - (unitLoss192 / ceiling191)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth192 * b) * (degree192 ^ 2)))) - 33) / (32 * (degree192 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth192 * b) / degree192) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree192 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree192) / 25) - point192) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree192) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth192) - ceiling192) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree193 : Q := ((2 * (1 + (1 / ceiling192))) / ((3 * b) * j))
def tierWidth193 : Q := ((3 * j) / (2 * degree193))
def ceiling193 : Q := (577795077344043632479694237507 / 500000000000000000000000000000)
theorem tierStep193 :
    (ceiling193 : Q) = (((down (grid * ((2 * tierWidth193) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling192 : Q) < (ceiling193 : Q) ∧
    (tierWidth193 : Q) > (1 : Q) ∧
    ((2 * tierWidth193) : Q) > (ceiling193 : Q) := by decide +kernel

def unitLoss193 : Q := (1 / ((3 * degree193) * b))
def point193 : Q := (((degree193 * tierWidth193) / 3) + unitLoss193)
def tierRaw193 : Q := (((b + (2 * xi)) + point193) + (unitLoss193 / ceiling192))
theorem tierRaw193Price :
    (tierRaw193 : Q) = (cap : Q) ∧
    ((cap - tierRaw193) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards193 :
    ((((((2 * tierWidth193) - ceiling193) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth193) - ceiling193) * b) - (unitLoss193 / ceiling192)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth193 * b) * (degree193 ^ 2)))) - 33) / (32 * (degree193 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth193 * b) / degree193) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree193 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree193) / 25) - point193) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree193) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth193) - ceiling193) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree194 : Q := ((2 * (1 + (1 / ceiling193))) / ((3 * b) * j))
def tierWidth194 : Q := ((3 * j) / (2 * degree194))
def ceiling194 : Q := (585654179203575241225862698911 / 500000000000000000000000000000)
theorem tierStep194 :
    (ceiling194 : Q) = (((down (grid * ((2 * tierWidth194) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling193 : Q) < (ceiling194 : Q) ∧
    (tierWidth194 : Q) > (1 : Q) ∧
    ((2 * tierWidth194) : Q) > (ceiling194 : Q) := by decide +kernel

def unitLoss194 : Q := (1 / ((3 * degree194) * b))
def point194 : Q := (((degree194 * tierWidth194) / 3) + unitLoss194)
def tierRaw194 : Q := (((b + (2 * xi)) + point194) + (unitLoss194 / ceiling193))
theorem tierRaw194Price :
    (tierRaw194 : Q) = (cap : Q) ∧
    ((cap - tierRaw194) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards194 :
    ((((((2 * tierWidth194) - ceiling194) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth194) - ceiling194) * b) - (unitLoss194 / ceiling193)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth194 * b) * (degree194 ^ 2)))) - 33) / (32 * (degree194 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth194 * b) / degree194) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree194 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree194) / 25) - point194) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree194) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth194) - ceiling194) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree195 : Q := ((2 * (1 + (1 / ceiling194))) / ((3 * b) * j))
def tierWidth195 : Q := ((3 * j) / (2 * degree195))
def ceiling195 : Q := (1187249075181477295934598735817 / 1000000000000000000000000000000)
theorem tierStep195 :
    (ceiling195 : Q) = (((down (grid * ((2 * tierWidth195) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling194 : Q) < (ceiling195 : Q) ∧
    (tierWidth195 : Q) > (1 : Q) ∧
    ((2 * tierWidth195) : Q) > (ceiling195 : Q) := by decide +kernel

def unitLoss195 : Q := (1 / ((3 * degree195) * b))
def point195 : Q := (((degree195 * tierWidth195) / 3) + unitLoss195)
def tierRaw195 : Q := (((b + (2 * xi)) + point195) + (unitLoss195 / ceiling194))
theorem tierRaw195Price :
    (tierRaw195 : Q) = (cap : Q) ∧
    ((cap - tierRaw195) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards195 :
    ((((((2 * tierWidth195) - ceiling195) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth195) - ceiling195) * b) - (unitLoss195 / ceiling194)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth195 * b) * (degree195 ^ 2)))) - 33) / (32 * (degree195 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth195 * b) / degree195) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree195 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree195) / 25) - point195) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree195) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth195) - ceiling195) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree196 : Q := ((2 * (1 + (1 / ceiling195))) / ((3 * b) * j))
def tierWidth196 : Q := ((3 * j) / (2 * degree196))
def ceiling196 : Q := (601590728902547737751440356709 / 500000000000000000000000000000)
theorem tierStep196 :
    (ceiling196 : Q) = (((down (grid * ((2 * tierWidth196) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling195 : Q) < (ceiling196 : Q) ∧
    (tierWidth196 : Q) > (1 : Q) ∧
    ((2 * tierWidth196) : Q) > (ceiling196 : Q) := by decide +kernel

def unitLoss196 : Q := (1 / ((3 * degree196) * b))
def point196 : Q := (((degree196 * tierWidth196) / 3) + unitLoss196)
def tierRaw196 : Q := (((b + (2 * xi)) + point196) + (unitLoss196 / ceiling195))
theorem tierRaw196Price :
    (tierRaw196 : Q) = (cap : Q) ∧
    ((cap - tierRaw196) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards196 :
    ((((((2 * tierWidth196) - ceiling196) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth196) - ceiling196) * b) - (unitLoss196 / ceiling195)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth196 * b) * (degree196 ^ 2)))) - 33) / (32 * (degree196 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth196 * b) / degree196) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree196 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree196) / 25) - point196) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree196) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth196) - ceiling196) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree197 : Q := ((2 * (1 + (1 / ceiling196))) / ((3 * b) * j))
def tierWidth197 : Q := ((3 * j) / (2 * degree197))
def ceiling197 : Q := (48755005588986737078014384667 / 40000000000000000000000000000)
theorem tierStep197 :
    (ceiling197 : Q) = (((down (grid * ((2 * tierWidth197) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling196 : Q) < (ceiling197 : Q) ∧
    (tierWidth197 : Q) > (1 : Q) ∧
    ((2 * tierWidth197) : Q) > (ceiling197 : Q) := by decide +kernel

def unitLoss197 : Q := (1 / ((3 * degree197) * b))
def point197 : Q := (((degree197 * tierWidth197) / 3) + unitLoss197)
def tierRaw197 : Q := (((b + (2 * xi)) + point197) + (unitLoss197 / ceiling196))
theorem tierRaw197Price :
    (tierRaw197 : Q) = (cap : Q) ∧
    ((cap - tierRaw197) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards197 :
    ((((((2 * tierWidth197) - ceiling197) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth197) - ceiling197) * b) - (unitLoss197 / ceiling196)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth197 * b) * (degree197 ^ 2)))) - 33) / (32 * (degree197 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth197 * b) / degree197) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree197 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree197) / 25) - point197) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree197) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth197) - ceiling197) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree198 : Q := ((2 * (1 + (1 / ceiling197))) / ((3 * b) * j))
def tierWidth198 : Q := ((3 * j) / (2 * degree198))
def ceiling198 : Q := (308528340828792283021444782287 / 250000000000000000000000000000)
theorem tierStep198 :
    (ceiling198 : Q) = (((down (grid * ((2 * tierWidth198) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling197 : Q) < (ceiling198 : Q) ∧
    (tierWidth198 : Q) > (1 : Q) ∧
    ((2 * tierWidth198) : Q) > (ceiling198 : Q) := by decide +kernel

def unitLoss198 : Q := (1 / ((3 * degree198) * b))
def point198 : Q := (((degree198 * tierWidth198) / 3) + unitLoss198)
def tierRaw198 : Q := (((b + (2 * xi)) + point198) + (unitLoss198 / ceiling197))
theorem tierRaw198Price :
    (tierRaw198 : Q) = (cap : Q) ∧
    ((cap - tierRaw198) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards198 :
    ((((((2 * tierWidth198) - ceiling198) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth198) - ceiling198) * b) - (unitLoss198 / ceiling197)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth198 * b) * (degree198 ^ 2)))) - 33) / (32 * (degree198 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth198 * b) / degree198) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree198 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree198) / 25) - point198) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree198) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth198) - ceiling198) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree199 : Q := ((2 * (1 + (1 / ceiling198))) / ((3 * b) * j))
def tierWidth199 : Q := ((3 * j) / (2 * degree199))
def ceiling199 : Q := (1248704492376187982566701330241 / 1000000000000000000000000000000)
theorem tierStep199 :
    (ceiling199 : Q) = (((down (grid * ((2 * tierWidth199) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling198 : Q) < (ceiling199 : Q) ∧
    (tierWidth199 : Q) > (1 : Q) ∧
    ((2 * tierWidth199) : Q) > (ceiling199 : Q) := by decide +kernel

def unitLoss199 : Q := (1 / ((3 * degree199) * b))
def point199 : Q := (((degree199 * tierWidth199) / 3) + unitLoss199)
def tierRaw199 : Q := (((b + (2 * xi)) + point199) + (unitLoss199 / ceiling198))
theorem tierRaw199Price :
    (tierRaw199 : Q) = (cap : Q) ∧
    ((cap - tierRaw199) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards199 :
    ((((((2 * tierWidth199) - ceiling199) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth199) - ceiling199) * b) - (unitLoss199 / ceiling198)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth199 * b) * (degree199 ^ 2)))) - 33) / (32 * (degree199 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth199 * b) / degree199) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree199 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree199) / 25) - point199) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree199) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth199) - ceiling199) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree200 : Q := ((2 * (1 + (1 / ceiling199))) / ((3 * b) * j))
def tierWidth200 : Q := ((3 * j) / (2 * degree200))
def ceiling200 : Q := (39452833500187356514328567453 / 31250000000000000000000000000)
theorem tierStep200 :
    (ceiling200 : Q) = (((down (grid * ((2 * tierWidth200) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling199 : Q) < (ceiling200 : Q) ∧
    (tierWidth200 : Q) > (1 : Q) ∧
    ((2 * tierWidth200) : Q) > (ceiling200 : Q) := by decide +kernel

def unitLoss200 : Q := (1 / ((3 * degree200) * b))
def point200 : Q := (((degree200 * tierWidth200) / 3) + unitLoss200)
def tierRaw200 : Q := (((b + (2 * xi)) + point200) + (unitLoss200 / ceiling199))
theorem tierRaw200Price :
    (tierRaw200 : Q) = (cap : Q) ∧
    ((cap - tierRaw200) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards200 :
    ((((((2 * tierWidth200) - ceiling200) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth200) - ceiling200) * b) - (unitLoss200 / ceiling199)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth200 * b) * (degree200 ^ 2)))) - 33) / (32 * (degree200 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth200 * b) / degree200) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree200 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree200) / 25) - point200) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree200) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth200) - ceiling200) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree201 : Q := ((2 * (1 + (1 / ceiling200))) / ((3 * b) * j))
def tierWidth201 : Q := ((3 * j) / (2 * degree201))
def ceiling201 : Q := (1275352934721309003744350791507 / 1000000000000000000000000000000)
theorem tierStep201 :
    (ceiling201 : Q) = (((down (grid * ((2 * tierWidth201) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling200 : Q) < (ceiling201 : Q) ∧
    (tierWidth201 : Q) > (1 : Q) ∧
    ((2 * tierWidth201) : Q) > (ceiling201 : Q) := by decide +kernel

def unitLoss201 : Q := (1 / ((3 * degree201) * b))
def point201 : Q := (((degree201 * tierWidth201) / 3) + unitLoss201)
def tierRaw201 : Q := (((b + (2 * xi)) + point201) + (unitLoss201 / ceiling200))
theorem tierRaw201Price :
    (tierRaw201 : Q) = (cap : Q) ∧
    ((cap - tierRaw201) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards201 :
    ((((((2 * tierWidth201) - ceiling201) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth201) - ceiling201) * b) - (unitLoss201 / ceiling200)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth201 * b) * (degree201 ^ 2)))) - 33) / (32 * (degree201 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth201 * b) / degree201) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree201 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree201) / 25) - point201) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree201) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth201) - ceiling201) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree202 : Q := ((2 * (1 + (1 / ceiling201))) / ((3 * b) * j))
def tierWidth202 : Q := ((3 * j) / (2 * degree202))
def ceiling202 : Q := (643606327362687351740242732021 / 500000000000000000000000000000)
theorem tierStep202 :
    (ceiling202 : Q) = (((down (grid * ((2 * tierWidth202) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling201 : Q) < (ceiling202 : Q) ∧
    (tierWidth202 : Q) > (1 : Q) ∧
    ((2 * tierWidth202) : Q) > (ceiling202 : Q) := by decide +kernel

def unitLoss202 : Q := (1 / ((3 * degree202) * b))
def point202 : Q := (((degree202 * tierWidth202) / 3) + unitLoss202)
def tierRaw202 : Q := (((b + (2 * xi)) + point202) + (unitLoss202 / ceiling201))
theorem tierRaw202Price :
    (tierRaw202 : Q) = (cap : Q) ∧
    ((cap - tierRaw202) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards202 :
    ((((((2 * tierWidth202) - ceiling202) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth202) - ceiling202) * b) - (unitLoss202 / ceiling201)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth202 * b) * (degree202 ^ 2)))) - 33) / (32 * (degree202 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth202 * b) / degree202) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree202 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree202) / 25) - point202) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree202) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth202) - ceiling202) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree203 : Q := ((2 * (1 + (1 / ceiling202))) / ((3 * b) * j))
def tierWidth203 : Q := ((3 * j) / (2 * degree203))
def ceiling203 : Q := (649014888612873392909115574809 / 500000000000000000000000000000)
theorem tierStep203 :
    (ceiling203 : Q) = (((down (grid * ((2 * tierWidth203) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling202 : Q) < (ceiling203 : Q) ∧
    (tierWidth203 : Q) > (1 : Q) ∧
    ((2 * tierWidth203) : Q) > (ceiling203 : Q) := by decide +kernel

def unitLoss203 : Q := (1 / ((3 * degree203) * b))
def point203 : Q := (((degree203 * tierWidth203) / 3) + unitLoss203)
def tierRaw203 : Q := (((b + (2 * xi)) + point203) + (unitLoss203 / ceiling202))
theorem tierRaw203Price :
    (tierRaw203 : Q) = (cap : Q) ∧
    ((cap - tierRaw203) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards203 :
    ((((((2 * tierWidth203) - ceiling203) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth203) - ceiling203) * b) - (unitLoss203 / ceiling202)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth203 * b) * (degree203 ^ 2)))) - 33) / (32 * (degree203 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth203 * b) / degree203) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree203 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree203) / 25) - point203) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree203) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth203) - ceiling203) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree204 : Q := ((2 * (1 + (1 / ceiling203))) / ((3 * b) * j))
def tierWidth204 : Q := ((3 * j) / (2 * degree204))
def ceiling204 : Q := (653899299415469271124493140623 / 500000000000000000000000000000)
theorem tierStep204 :
    (ceiling204 : Q) = (((down (grid * ((2 * tierWidth204) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling203 : Q) < (ceiling204 : Q) ∧
    (tierWidth204 : Q) > (1 : Q) ∧
    ((2 * tierWidth204) : Q) > (ceiling204 : Q) := by decide +kernel

def unitLoss204 : Q := (1 / ((3 * degree204) * b))
def point204 : Q := (((degree204 * tierWidth204) / 3) + unitLoss204)
def tierRaw204 : Q := (((b + (2 * xi)) + point204) + (unitLoss204 / ceiling203))
theorem tierRaw204Price :
    (tierRaw204 : Q) = (cap : Q) ∧
    ((cap - tierRaw204) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards204 :
    ((((((2 * tierWidth204) - ceiling204) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth204) - ceiling204) * b) - (unitLoss204 / ceiling203)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth204 * b) * (degree204 ^ 2)))) - 33) / (32 * (degree204 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth204 * b) / degree204) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree204 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree204) / 25) - point204) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree204) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth204) - ceiling204) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree205 : Q := ((2 * (1 + (1 / ceiling204))) / ((3 * b) * j))
def tierWidth205 : Q := ((3 * j) / (2 * degree205))
def ceiling205 : Q := (658271008496257359518147666219 / 500000000000000000000000000000)
theorem tierStep205 :
    (ceiling205 : Q) = (((down (grid * ((2 * tierWidth205) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling204 : Q) < (ceiling205 : Q) ∧
    (tierWidth205 : Q) > (1 : Q) ∧
    ((2 * tierWidth205) : Q) > (ceiling205 : Q) := by decide +kernel

def unitLoss205 : Q := (1 / ((3 * degree205) * b))
def point205 : Q := (((degree205 * tierWidth205) / 3) + unitLoss205)
def tierRaw205 : Q := (((b + (2 * xi)) + point205) + (unitLoss205 / ceiling204))
theorem tierRaw205Price :
    (tierRaw205 : Q) = (cap : Q) ∧
    ((cap - tierRaw205) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards205 :
    ((((((2 * tierWidth205) - ceiling205) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth205) - ceiling205) * b) - (unitLoss205 / ceiling204)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth205 * b) * (degree205 ^ 2)))) - 33) / (32 * (degree205 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth205 * b) / degree205) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree205 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree205) / 25) - point205) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree205) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth205) - ceiling205) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree206 : Q := ((2 * (1 + (1 / ceiling205))) / ((3 * b) * j))
def tierWidth206 : Q := ((3 * j) / (2 * degree206))
def ceiling206 : Q := (82769070493080956001051257427 / 62500000000000000000000000000)
theorem tierStep206 :
    (ceiling206 : Q) = (((down (grid * ((2 * tierWidth206) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling205 : Q) < (ceiling206 : Q) ∧
    (tierWidth206 : Q) > (1 : Q) ∧
    ((2 * tierWidth206) : Q) > (ceiling206 : Q) := by decide +kernel

def unitLoss206 : Q := (1 / ((3 * degree206) * b))
def point206 : Q := (((degree206 * tierWidth206) / 3) + unitLoss206)
def tierRaw206 : Q := (((b + (2 * xi)) + point206) + (unitLoss206 / ceiling205))
theorem tierRaw206Price :
    (tierRaw206 : Q) = (cap : Q) ∧
    ((cap - tierRaw206) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards206 :
    ((((((2 * tierWidth206) - ceiling206) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth206) - ceiling206) * b) - (unitLoss206 / ceiling205)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth206 * b) * (degree206 ^ 2)))) - 33) / (32 * (degree206 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth206 * b) / degree206) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree206 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree206) / 25) - point206) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree206) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth206) - ceiling206) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree207 : Q := ((2 * (1 + (1 / ceiling206))) / ((3 * b) * j))
def tierWidth207 : Q := ((3 * j) / (2 * degree207))
def ceiling207 : Q := (66557444650358782781549561957 / 50000000000000000000000000000)
theorem tierStep207 :
    (ceiling207 : Q) = (((down (grid * ((2 * tierWidth207) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling206 : Q) < (ceiling207 : Q) ∧
    (tierWidth207 : Q) > (1 : Q) ∧
    ((2 * tierWidth207) : Q) > (ceiling207 : Q) := by decide +kernel

def unitLoss207 : Q := (1 / ((3 * degree207) * b))
def point207 : Q := (((degree207 * tierWidth207) / 3) + unitLoss207)
def tierRaw207 : Q := (((b + (2 * xi)) + point207) + (unitLoss207 / ceiling206))
theorem tierRaw207Price :
    (tierRaw207 : Q) = (cap : Q) ∧
    ((cap - tierRaw207) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards207 :
    ((((((2 * tierWidth207) - ceiling207) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth207) - ceiling207) * b) - (unitLoss207 / ceiling206)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth207 * b) * (degree207 ^ 2)))) - 33) / (32 * (degree207 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth207 * b) / degree207) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree207 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree207) / 25) - point207) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree207) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth207) - ceiling207) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree208 : Q := ((2 * (1 + (1 / ceiling207))) / ((3 * b) * j))
def tierWidth208 : Q := ((3 * j) / (2 * degree208))
def ceiling208 : Q := (334286095362339770842332999689 / 250000000000000000000000000000)
theorem tierStep208 :
    (ceiling208 : Q) = (((down (grid * ((2 * tierWidth208) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling207 : Q) < (ceiling208 : Q) ∧
    (tierWidth208 : Q) > (1 : Q) ∧
    ((2 * tierWidth208) : Q) > (ceiling208 : Q) := by decide +kernel

def unitLoss208 : Q := (1 / ((3 * degree208) * b))
def point208 : Q := (((degree208 * tierWidth208) / 3) + unitLoss208)
def tierRaw208 : Q := (((b + (2 * xi)) + point208) + (unitLoss208 / ceiling207))
theorem tierRaw208Price :
    (tierRaw208 : Q) = (cap : Q) ∧
    ((cap - tierRaw208) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards208 :
    ((((((2 * tierWidth208) - ceiling208) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth208) - ceiling208) * b) - (unitLoss208 / ceiling207)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth208 * b) * (degree208 ^ 2)))) - 33) / (32 * (degree208 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth208 * b) / degree208) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree208 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree208) / 25) - point208) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree208) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth208) - ceiling208) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree209 : Q := ((2 * (1 + (1 / ceiling208))) / ((3 * b) * j))
def tierWidth209 : Q := ((3 * j) / (2 * degree209))
def ceiling209 : Q := (1342367881967395015749152699767 / 1000000000000000000000000000000)
theorem tierStep209 :
    (ceiling209 : Q) = (((down (grid * ((2 * tierWidth209) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling208 : Q) < (ceiling209 : Q) ∧
    (tierWidth209 : Q) > (1 : Q) ∧
    ((2 * tierWidth209) : Q) > (ceiling209 : Q) := by decide +kernel

def unitLoss209 : Q := (1 / ((3 * degree209) * b))
def point209 : Q := (((degree209 * tierWidth209) / 3) + unitLoss209)
def tierRaw209 : Q := (((b + (2 * xi)) + point209) + (unitLoss209 / ceiling208))
theorem tierRaw209Price :
    (tierRaw209 : Q) = (cap : Q) ∧
    ((cap - tierRaw209) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards209 :
    ((((((2 * tierWidth209) - ceiling209) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth209) - ceiling209) * b) - (unitLoss209 / ceiling208)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth209 * b) * (degree209 ^ 2)))) - 33) / (32 * (degree209 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth209 * b) / degree209) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree209 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree209) / 25) - point209) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree209) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth209) - ceiling209) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree210 : Q := ((2 * (1 + (1 / ceiling209))) / ((3 * b) * j))
def tierWidth210 : Q := ((3 * j) / (2 * degree210))
def ceiling210 : Q := (1346896999833239892362068019149 / 1000000000000000000000000000000)
theorem tierStep210 :
    (ceiling210 : Q) = (((down (grid * ((2 * tierWidth210) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling209 : Q) < (ceiling210 : Q) ∧
    (tierWidth210 : Q) > (1 : Q) ∧
    ((2 * tierWidth210) : Q) > (ceiling210 : Q) := by decide +kernel

def unitLoss210 : Q := (1 / ((3 * degree210) * b))
def point210 : Q := (((degree210 * tierWidth210) / 3) + unitLoss210)
def tierRaw210 : Q := (((b + (2 * xi)) + point210) + (unitLoss210 / ceiling209))
theorem tierRaw210Price :
    (tierRaw210 : Q) = (cap : Q) ∧
    ((cap - tierRaw210) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards210 :
    ((((((2 * tierWidth210) - ceiling210) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth210) - ceiling210) * b) - (unitLoss210 / ceiling209)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth210 * b) * (degree210 ^ 2)))) - 33) / (32 * (degree210 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth210 * b) / degree210) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree210 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree210) / 25) - point210) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree210) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth210) - ceiling210) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree211 : Q := ((2 * (1 + (1 / ceiling210))) / ((3 * b) * j))
def tierWidth211 : Q := ((3 * j) / (2 * degree211))
def ceiling211 : Q := (675403861690972507356575583421 / 500000000000000000000000000000)
theorem tierStep211 :
    (ceiling211 : Q) = (((down (grid * ((2 * tierWidth211) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling210 : Q) < (ceiling211 : Q) ∧
    (tierWidth211 : Q) > (1 : Q) ∧
    ((2 * tierWidth211) : Q) > (ceiling211 : Q) := by decide +kernel

def unitLoss211 : Q := (1 / ((3 * degree211) * b))
def point211 : Q := (((degree211 * tierWidth211) / 3) + unitLoss211)
def tierRaw211 : Q := (((b + (2 * xi)) + point211) + (unitLoss211 / ceiling210))
theorem tierRaw211Price :
    (tierRaw211 : Q) = (cap : Q) ∧
    ((cap - tierRaw211) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards211 :
    ((((((2 * tierWidth211) - ceiling211) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth211) - ceiling211) * b) - (unitLoss211 / ceiling210)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth211 * b) * (degree211 ^ 2)))) - 33) / (32 * (degree211 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth211 * b) / degree211) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree211 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree211) / 25) - point211) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree211) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth211) - ceiling211) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree212 : Q := ((2 * (1 + (1 / ceiling211))) / ((3 * b) * j))
def tierWidth212 : Q := ((3 * j) / (2 * degree212))
def ceiling212 : Q := (338543090849411513837807696909 / 250000000000000000000000000000)
theorem tierStep212 :
    (ceiling212 : Q) = (((down (grid * ((2 * tierWidth212) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling211 : Q) < (ceiling212 : Q) ∧
    (tierWidth212 : Q) > (1 : Q) ∧
    ((2 * tierWidth212) : Q) > (ceiling212 : Q) := by decide +kernel

def unitLoss212 : Q := (1 / ((3 * degree212) * b))
def point212 : Q := (((degree212 * tierWidth212) / 3) + unitLoss212)
def tierRaw212 : Q := (((b + (2 * xi)) + point212) + (unitLoss212 / ceiling211))
theorem tierRaw212Price :
    (tierRaw212 : Q) = (cap : Q) ∧
    ((cap - tierRaw212) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards212 :
    ((((((2 * tierWidth212) - ceiling212) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth212) - ceiling212) * b) - (unitLoss212 / ceiling211)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth212 * b) * (degree212 ^ 2)))) - 33) / (32 * (degree212 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth212 * b) / degree212) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree212 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree212) / 25) - point212) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree212) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth212) - ceiling212) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree213 : Q := ((2 * (1 + (1 / ceiling212))) / ((3 * b) * j))
def tierWidth213 : Q := ((3 * j) / (2 * degree213))
def ceiling213 : Q := (678529113722269791597695359783 / 500000000000000000000000000000)
theorem tierStep213 :
    (ceiling213 : Q) = (((down (grid * ((2 * tierWidth213) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling212 : Q) < (ceiling213 : Q) ∧
    (tierWidth213 : Q) > (1 : Q) ∧
    ((2 * tierWidth213) : Q) > (ceiling213 : Q) := by decide +kernel

def unitLoss213 : Q := (1 / ((3 * degree213) * b))
def point213 : Q := (((degree213 * tierWidth213) / 3) + unitLoss213)
def tierRaw213 : Q := (((b + (2 * xi)) + point213) + (unitLoss213 / ceiling212))
theorem tierRaw213Price :
    (tierRaw213 : Q) = (cap : Q) ∧
    ((cap - tierRaw213) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards213 :
    ((((((2 * tierWidth213) - ceiling213) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth213) - ceiling213) * b) - (unitLoss213 / ceiling212)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth213 * b) * (degree213 ^ 2)))) - 33) / (32 * (degree213 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth213 * b) / degree213) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree213 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree213) / 25) - point213) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree213) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth213) - ceiling213) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree214 : Q := ((2 * (1 + (1 / ceiling213))) / ((3 * b) * j))
def tierWidth214 : Q := ((3 * j) / (2 * degree214))
def ceiling214 : Q := (1359526879753874737644798009339 / 1000000000000000000000000000000)
theorem tierStep214 :
    (ceiling214 : Q) = (((down (grid * ((2 * tierWidth214) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling213 : Q) < (ceiling214 : Q) ∧
    (tierWidth214 : Q) > (1 : Q) ∧
    ((2 * tierWidth214) : Q) > (ceiling214 : Q) := by decide +kernel

def unitLoss214 : Q := (1 / ((3 * degree214) * b))
def point214 : Q := (((degree214 * tierWidth214) / 3) + unitLoss214)
def tierRaw214 : Q := (((b + (2 * xi)) + point214) + (unitLoss214 / ceiling213))
theorem tierRaw214Price :
    (tierRaw214 : Q) = (cap : Q) ∧
    ((cap - tierRaw214) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards214 :
    ((((((2 * tierWidth214) - ceiling214) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth214) - ceiling214) * b) - (unitLoss214 / ceiling213)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth214 * b) * (degree214 ^ 2)))) - 33) / (32 * (degree214 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth214 * b) / degree214) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree214 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree214) / 25) - point214) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree214) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth214) - ceiling214) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def degree215 : Q := ((2 * (1 + (1 / ceiling214))) / ((3 * b) * j))
def tierWidth215 : Q := ((3 * j) / (2 * degree215))
def ceiling215 : Q := (1361633844721269273628687634027 / 1000000000000000000000000000000)
theorem tierStep215 :
    (ceiling215 : Q) = (((down (grid * ((2 * tierWidth215) - ((j + (3 * xi)) / b)))) / grid) : Q) ∧
    (ceiling214 : Q) < (ceiling215 : Q) ∧
    (tierWidth215 : Q) > (1 : Q) ∧
    ((2 * tierWidth215) : Q) > (ceiling215 : Q) := by decide +kernel

def unitLoss215 : Q := (1 / ((3 * degree215) * b))
def point215 : Q := (((degree215 * tierWidth215) / 3) + unitLoss215)
def tierRaw215 : Q := (((b + (2 * xi)) + point215) + (unitLoss215 / ceiling214))
theorem tierRaw215Price :
    (tierRaw215 : Q) = (cap : Q) ∧
    ((cap - tierRaw215) : Q) = (0 : Q) := by decide +kernel

theorem tierGuards215 :
    ((((((2 * tierWidth215) - ceiling215) * b) - j) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * tierWidth215) - ceiling215) * b) - (unitLoss215 / ceiling214)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((tierWidth215 * b) * (degree215 ^ 2)))) - 33) / (32 * (degree215 ^ 3))) : Q) > (0 : Q) ∧
    (((tierWidth215 * b) / degree215) : Q) > (0 : Q) ∧
    (((15 / 4) - (1 / (degree215 ^ 3))) : Q) > (0 : Q) ∧
    (((((36 * degree215) / 25) - point215) - xi) : Q) > (0 : Q) ∧
    (((((25 * degree215) / 12) - j) - xi) : Q) > (0 : Q) ∧
    ((((((2 * tierWidth215) - ceiling215) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def v : Q := (291805683251247488158017 / 50000000000000000000000)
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
    ((cap - nearRaw) : Q) = ((34135828823255537675637512849898317386675078116410026018504126454589850947733212412697797707669915631 / 453534068453741924981946386803808299929251982906107899458190448588396988543450492259899801600000000000000000000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((85490467207985463207360417922590030537771093578677285281408286365209399468146645990244047206493 / 623825650169253022071972234489506273432948528027339297263403925504000000000000000000000000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((276724140447463018802804911699012939062397284357478540893459112317802107 / 1442886667020131015152534779710574426657302156944000000000000000000000000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((724468386792275979251786242585663980916419043037954204365561102583166188704174796079404993576255180420359103829362878824433602588291029207 / 11438700085501131338136123210459082977111810546983794684660395694062165675832713076109936346481021747851915637555200000000000000000000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((565749621636993677522749 / 500000000000000000000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((76901197817939677522749 / 250000000000000000000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((76901197817939677522749 / 250000000000000000000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((440538699961766942659243 / 1700000000000000000000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((244424211909527 / 125000000000000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((565749621636993677522749 / 500000000000000000000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((76901197817939677522749 / 250000000000000000000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((70718702704624209690343 / 62500000000000000000000) : Q) := by decide +kernel

def farHi : Q := (52921346245293 / 250000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((3984805283360499603405281 / 32000000000000000000000000) : Q) := by decide +kernel

def topHi : Q := (374210427995679 / 1000000000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((48301532471562804517035535924810163 / 1500000000000000000000000000000000000) : Q) := by decide +kernel

def s : Q := 36893488147419103231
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
    ((cap - privateScreens) : Q) = ((403414488579978316959799461041221850525335106017138239725801470705968753840673684817222785847426819883155346350830447 / 5360727590501668906222269734367366619796304032645813960437404005370659351010406255558656000000000000000000000000000000000000000000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((403550423149108384614306267972987041383553808799396660362522418989479021077465077905444906830774648819170782076105583 / 5360727590501668906222269734367366619796304032645813960437404005370659351010406255558656000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def splitBatch : Q := 0
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((244424211909527 / 125000000000000) : Q) := by decide +kernel

def bridgeParent1 : Q := (38 / 25)
def bridgeDegree1 : Q := (597 / 500)
def bridgeHeight1 : Q := (27 / 20)
def entryWidth1 : Q := (107 / 50)
def cleanWidth1 : Q := (341 / 250)
def bridgeLoss1 : Q := (1 / ((3 * bridgeDegree1) * b))
theorem bridgeOrder1 :
    (1 : Q) < (bridgeHeight1 : Q) ∧
    (bridgeHeight1 : Q) < (ceiling215 : Q) ∧
    (ceiling215 : Q) < (bridgeParent1 : Q) ∧
    (bridgeParent1 : Q) < (entryWidth1 : Q) ∧
    (cleanWidth1 : Q) > (bridgeHeight1 : Q) ∧
    (b : Q) > ((bridgeLoss1 / ceiling215) : Q) ∧
    (((15 * (bridgeDegree1 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry1Point : Q := ((((bridgeDegree1 * entryWidth1) / 3) + bridgeLoss1) / bridgeHeight1)
def entry1Joint : Q := (entry1Point + (bridgeLoss1 / ceiling215))
def entry1Raw : Q := (pad + entry1Joint)
theorem entry1RawPrice :
    (entry1Raw : Q) < (cap : Q) ∧
    ((cap - entry1Raw) : Q) = ((10109882622110173389481748473093485947593898659211011978488438692603867518429471 / 13562235293293259439224930055317753062304440474359176678194500000000000000000000000) : Q) := by decide +kernel

theorem entry1Guards :
    ((((((2 * entryWidth1) - (bridgeParent1 + bridgeHeight1)) * b) - entry1Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth1) - (bridgeParent1 + bridgeHeight1)) * b) - (bridgeLoss1 / ceiling215)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth1 * b) * (bridgeDegree1 ^ 2)))) - 33) / (32 * (bridgeDegree1 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth1 * b) / bridgeDegree1) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree1) / 25) - entry1Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree1) / 12) - entry1Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth1 : Q) > (bridgeHeight1 : Q) := by decide +kernel

theorem entry1Radius :
    (entryWidth1 : Q) < ((3 * bridgeHeight1) : Q) ∧
    (((8 * bridgeHeight1) * b) : Q) > ((2 * entry1Point) : Q) := by decide +kernel

def cleanup1Point : Q := ((((bridgeDegree1 * cleanWidth1) / 3) + bridgeLoss1) / 1)
def cleanup1Joint : Q := (cleanup1Point + (bridgeLoss1 / ceiling215))
def cleanup1Raw : Q := (pad + cleanup1Joint)
theorem cleanup1RawPrice :
    (cleanup1Raw : Q) < (cap : Q) ∧
    ((cap - cleanup1Raw) : Q) = ((155394412223516940885538274553261268057484422460975110217583144353134166894191 / 167435003620904437521295432781700655090178277461224403434500000000000000000000000) : Q) := by decide +kernel

theorem cleanup1Guards :
    ((((((2 * cleanWidth1) - bridgeHeight1) * b) - cleanup1Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth1) - bridgeHeight1) * b) - (bridgeLoss1 / ceiling215)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth1 * b) * (bridgeDegree1 ^ 2)))) - 33) / (32 * (bridgeDegree1 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth1 * b) / bridgeDegree1) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree1) / 25) - cleanup1Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree1) / 12) - cleanup1Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth1 : Q) > (1 : Q) := by decide +kernel

theorem cleanup1Radius :
    (cleanWidth1 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup1Point) : Q) := by decide +kernel

def bridgeParent2 : Q := 2
def bridgeDegree2 : Q := (1103 / 1000)
def bridgeHeight2 : Q := (709 / 500)
def entryWidth2 : Q := (1217 / 500)
def cleanWidth2 : Q := (711 / 500)
def bridgeLoss2 : Q := (1 / ((3 * bridgeDegree2) * b))
theorem bridgeOrder2 :
    (1 : Q) < (bridgeHeight2 : Q) ∧
    (bridgeHeight2 : Q) < (bridgeParent1 : Q) ∧
    (bridgeParent1 : Q) < (bridgeParent2 : Q) ∧
    (bridgeParent2 : Q) < (entryWidth2 : Q) ∧
    (cleanWidth2 : Q) > (bridgeHeight2 : Q) ∧
    (b : Q) > ((bridgeLoss2 / bridgeParent1) : Q) ∧
    (((15 * (bridgeDegree2 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry2Point : Q := ((((bridgeDegree2 * entryWidth2) / 3) + bridgeLoss2) / bridgeHeight2)
def entry2Joint : Q := (entry2Point + (bridgeLoss2 / bridgeParent1))
def entry2Raw : Q := (pad + entry2Joint)
theorem entry2RawPrice :
    (entry2Raw : Q) < (cap : Q) ∧
    ((cap - entry2Raw) : Q) = ((3727404207897479302176341424274568509335716548128571 / 9181384819277242762521639281644500000000000000000000000) : Q) := by decide +kernel

theorem entry2Guards :
    ((((((2 * entryWidth2) - (bridgeParent2 + bridgeHeight2)) * b) - entry2Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth2) - (bridgeParent2 + bridgeHeight2)) * b) - (bridgeLoss2 / bridgeParent1)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth2 * b) * (bridgeDegree2 ^ 2)))) - 33) / (32 * (bridgeDegree2 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth2 * b) / bridgeDegree2) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree2) / 25) - entry2Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree2) / 12) - entry2Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth2 : Q) > (bridgeHeight2 : Q) := by decide +kernel

theorem entry2Radius :
    (entryWidth2 : Q) < ((3 * bridgeHeight2) : Q) ∧
    (((8 * bridgeHeight2) * b) : Q) > ((2 * entry2Point) : Q) := by decide +kernel

def cleanup2Point : Q := ((((bridgeDegree2 * cleanWidth2) / 3) + bridgeLoss2) / 1)
def cleanup2Joint : Q := (cleanup2Point + (bridgeLoss2 / bridgeParent1))
def cleanup2Raw : Q := (pad + cleanup2Joint)
theorem cleanup2RawPrice :
    (cleanup2Raw : Q) < (cap : Q) ∧
    ((cap - cleanup2Raw) : Q) = ((2409497524827794838669911048031165730764323717973 / 4316589007652676428077874603500000000000000000000000) : Q) := by decide +kernel

theorem cleanup2Guards :
    ((((((2 * cleanWidth2) - bridgeHeight2) * b) - cleanup2Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth2) - bridgeHeight2) * b) - (bridgeLoss2 / bridgeParent1)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth2 * b) * (bridgeDegree2 ^ 2)))) - 33) / (32 * (bridgeDegree2 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth2 * b) / bridgeDegree2) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree2) / 25) - cleanup2Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree2) / 12) - cleanup2Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth2 : Q) > (1 : Q) := by decide +kernel

theorem cleanup2Radius :
    (cleanWidth2 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup2Point) : Q) := by decide +kernel

def bridgeParent3 : Q := (14 / 5)
def bridgeDegree3 : Q := (991 / 1000)
def bridgeHeight3 : Q := (783 / 500)
def entryWidth3 : Q := (3159 / 1000)
def cleanWidth3 : Q := (157 / 100)
def bridgeLoss3 : Q := (1 / ((3 * bridgeDegree3) * b))
theorem bridgeOrder3 :
    (1 : Q) < (bridgeHeight3 : Q) ∧
    (bridgeHeight3 : Q) < (bridgeParent2 : Q) ∧
    (bridgeParent2 : Q) < (bridgeParent3 : Q) ∧
    (bridgeParent3 : Q) < (entryWidth3 : Q) ∧
    (cleanWidth3 : Q) > (bridgeHeight3 : Q) ∧
    (b : Q) > ((bridgeLoss3 / bridgeParent2) : Q) ∧
    (((15 * (bridgeDegree3 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry3Point : Q := ((((bridgeDegree3 * entryWidth3) / 3) + bridgeLoss3) / bridgeHeight3)
def entry3Joint : Q := (entry3Point + (bridgeLoss3 / bridgeParent2))
def entry3Raw : Q := (pad + entry3Joint)
theorem entry3RawPrice :
    (entry3Raw : Q) < (cap : Q) ∧
    ((cap - entry3Raw) : Q) = ((147822883864916566057771975669272668790919876213051 / 479477528785863992803785517804500000000000000000000000) : Q) := by decide +kernel

theorem entry3Guards :
    ((((((2 * entryWidth3) - (bridgeParent3 + bridgeHeight3)) * b) - entry3Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth3) - (bridgeParent3 + bridgeHeight3)) * b) - (bridgeLoss3 / bridgeParent2)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth3 * b) * (bridgeDegree3 ^ 2)))) - 33) / (32 * (bridgeDegree3 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth3 * b) / bridgeDegree3) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree3) / 25) - entry3Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree3) / 12) - entry3Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth3 : Q) > (bridgeHeight3 : Q) := by decide +kernel

theorem entry3Radius :
    (entryWidth3 : Q) < ((3 * bridgeHeight3) : Q) ∧
    (((8 * bridgeHeight3) * b) : Q) > ((2 * entry3Point) : Q) := by decide +kernel

def cleanup3Point : Q := ((((bridgeDegree3 * cleanWidth3) / 3) + bridgeLoss3) / 1)
def cleanup3Joint : Q := (cleanup3Point + (bridgeLoss3 / bridgeParent2))
def cleanup3Raw : Q := (pad + cleanup3Joint)
theorem cleanup3RawPrice :
    (cleanup3Raw : Q) < (cap : Q) ∧
    ((cap - cleanup3Raw) : Q) = ((300417306171809339735741464662474672785338283797 / 612359551450656440362433611500000000000000000000000) : Q) := by decide +kernel

theorem cleanup3Guards :
    ((((((2 * cleanWidth3) - bridgeHeight3) * b) - cleanup3Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth3) - bridgeHeight3) * b) - (bridgeLoss3 / bridgeParent2)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth3 * b) * (bridgeDegree3 ^ 2)))) - 33) / (32 * (bridgeDegree3 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth3 * b) / bridgeDegree3) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree3) / 25) - cleanup3Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree3) / 12) - cleanup3Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth3 : Q) > (1 : Q) := by decide +kernel

theorem cleanup3Radius :
    (cleanWidth3 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup3Point) : Q) := by decide +kernel

def bridgeParent4 : Q := (37 / 10)
def bridgeDegree4 : Q := (917 / 1000)
def bridgeHeight4 : Q := (1737 / 1000)
def entryWidth4 : Q := (4089 / 1000)
def cleanWidth4 : Q := (1741 / 1000)
def bridgeLoss4 : Q := (1 / ((3 * bridgeDegree4) * b))
theorem bridgeOrder4 :
    (1 : Q) < (bridgeHeight4 : Q) ∧
    (bridgeHeight4 : Q) < (bridgeParent3 : Q) ∧
    (bridgeParent3 : Q) < (bridgeParent4 : Q) ∧
    (bridgeParent4 : Q) < (entryWidth4 : Q) ∧
    (cleanWidth4 : Q) > (bridgeHeight4 : Q) ∧
    (b : Q) > ((bridgeLoss4 / bridgeParent3) : Q) ∧
    (((15 * (bridgeDegree4 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry4Point : Q := ((((bridgeDegree4 * entryWidth4) / 3) + bridgeLoss4) / bridgeHeight4)
def entry4Joint : Q := (entry4Point + (bridgeLoss4 / bridgeParent3))
def entry4Raw : Q := (pad + entry4Joint)
theorem entry4RawPrice :
    (entry4Raw : Q) < (cap : Q) ∧
    ((cap - entry4Raw) : Q) = ((2529723497381095625274460112358878001055482495151001 / 6889695624463353714149730947329500000000000000000000000) : Q) := by decide +kernel

theorem entry4Guards :
    ((((((2 * entryWidth4) - (bridgeParent4 + bridgeHeight4)) * b) - entry4Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth4) - (bridgeParent4 + bridgeHeight4)) * b) - (bridgeLoss4 / bridgeParent3)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth4 * b) * (bridgeDegree4 ^ 2)))) - 33) / (32 * (bridgeDegree4 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth4 * b) / bridgeDegree4) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree4) / 25) - entry4Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree4) / 12) - entry4Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth4 : Q) > (bridgeHeight4 : Q) := by decide +kernel

theorem entry4Radius :
    (entryWidth4 : Q) < ((3 * bridgeHeight4) : Q) ∧
    (((8 * bridgeHeight4) * b) : Q) > ((2 * entry4Point) : Q) := by decide +kernel

def cleanup4Point : Q := ((((bridgeDegree4 * cleanWidth4) / 3) + bridgeLoss4) / 1)
def cleanup4Joint : Q := (cleanup4Point + (bridgeLoss4 / bridgeParent3))
def cleanup4Raw : Q := (pad + cleanup4Joint)
theorem cleanup4RawPrice :
    (cleanup4Raw : Q) < (cap : Q) ∧
    ((cap - cleanup4Raw) : Q) = ((2216995017518452402883386487865548359847715886673 / 3966433865551729253972211253500000000000000000000000) : Q) := by decide +kernel

theorem cleanup4Guards :
    ((((((2 * cleanWidth4) - bridgeHeight4) * b) - cleanup4Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth4) - bridgeHeight4) * b) - (bridgeLoss4 / bridgeParent3)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth4 * b) * (bridgeDegree4 ^ 2)))) - 33) / (32 * (bridgeDegree4 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth4 * b) / bridgeDegree4) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree4) / 25) - cleanup4Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree4) / 12) - cleanup4Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth4 : Q) > (1 : Q) := by decide +kernel

theorem cleanup4Radius :
    (cleanWidth4 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup4Point) : Q) := by decide +kernel

def bridgeParent5 : Q := (9 / 2)
def bridgeDegree5 : Q := (443 / 500)
def bridgeHeight5 : Q := (1861 / 1000)
def entryWidth5 : Q := (1201 / 250)
def cleanWidth5 : Q := (373 / 200)
def bridgeLoss5 : Q := (1 / ((3 * bridgeDegree5) * b))
theorem bridgeOrder5 :
    (1 : Q) < (bridgeHeight5 : Q) ∧
    (bridgeHeight5 : Q) < (bridgeParent4 : Q) ∧
    (bridgeParent4 : Q) < (bridgeParent5 : Q) ∧
    (bridgeParent5 : Q) < (entryWidth5 : Q) ∧
    (cleanWidth5 : Q) > (bridgeHeight5 : Q) ∧
    (b : Q) > ((bridgeLoss5 / bridgeParent4) : Q) ∧
    (((15 * (bridgeDegree5 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry5Point : Q := ((((bridgeDegree5 * entryWidth5) / 3) + bridgeLoss5) / bridgeHeight5)
def entry5Joint : Q := (entry5Point + (bridgeLoss5 / bridgeParent4))
def entry5Raw : Q := (pad + entry5Joint)
theorem entry5RawPrice :
    (entry5Raw : Q) < (cap : Q) ∧
    ((cap - entry5Raw) : Q) = ((6299628536144730537622670646951817154372509511486017 / 18848841618534175355921279915101500000000000000000000000) : Q) := by decide +kernel

theorem entry5Guards :
    ((((((2 * entryWidth5) - (bridgeParent5 + bridgeHeight5)) * b) - entry5Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth5) - (bridgeParent5 + bridgeHeight5)) * b) - (bridgeLoss5 / bridgeParent4)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth5 * b) * (bridgeDegree5 ^ 2)))) - 33) / (32 * (bridgeDegree5 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth5 * b) / bridgeDegree5) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree5) / 25) - entry5Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree5) / 12) - entry5Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth5 : Q) > (bridgeHeight5 : Q) := by decide +kernel

theorem entry5Radius :
    (entryWidth5 : Q) < ((3 * bridgeHeight5) : Q) ∧
    (((8 * bridgeHeight5) * b) : Q) > ((2 * entry5Point) : Q) := by decide +kernel

def cleanup5Point : Q := ((((bridgeDegree5 * cleanWidth5) / 3) + bridgeLoss5) / 1)
def cleanup5Joint : Q := (cleanup5Point + (bridgeLoss5 / bridgeParent4))
def cleanup5Raw : Q := (pad + cleanup5Joint)
theorem cleanup5RawPrice :
    (cleanup5Raw : Q) < (cap : Q) ∧
    ((cap - cleanup5Raw) : Q) = ((2184469630323560832987256652877417545114187625199 / 3376113490692132429862310570500000000000000000000000) : Q) := by decide +kernel

theorem cleanup5Guards :
    ((((((2 * cleanWidth5) - bridgeHeight5) * b) - cleanup5Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth5) - bridgeHeight5) * b) - (bridgeLoss5 / bridgeParent4)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth5 * b) * (bridgeDegree5 ^ 2)))) - 33) / (32 * (bridgeDegree5 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth5 * b) / bridgeDegree5) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree5) / 25) - cleanup5Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree5) / 12) - cleanup5Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth5 : Q) > (1 : Q) := by decide +kernel

theorem cleanup5Radius :
    (cleanWidth5 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup5Point) : Q) := by decide +kernel

def bridgeParent6 : Q := 5
def bridgeDegree6 : Q := (869 / 1000)
def bridgeHeight6 : Q := (242 / 125)
def entryWidth6 : Q := (2631 / 500)
def cleanWidth6 : Q := (97 / 50)
def bridgeLoss6 : Q := (1 / ((3 * bridgeDegree6) * b))
theorem bridgeOrder6 :
    (1 : Q) < (bridgeHeight6 : Q) ∧
    (bridgeHeight6 : Q) < (bridgeParent5 : Q) ∧
    (bridgeParent5 : Q) < (bridgeParent6 : Q) ∧
    (bridgeParent6 : Q) < (entryWidth6 : Q) ∧
    (cleanWidth6 : Q) > (bridgeHeight6 : Q) ∧
    (b : Q) > ((bridgeLoss6 / bridgeParent5) : Q) ∧
    (((15 * (bridgeDegree6 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry6Point : Q := ((((bridgeDegree6 * entryWidth6) / 3) + bridgeLoss6) / bridgeHeight6)
def entry6Joint : Q := (entry6Point + (bridgeLoss6 / bridgeParent5))
def entry6Raw : Q := (pad + entry6Joint)
theorem entry6RawPrice :
    (entry6Raw : Q) < (cap : Q) ∧
    ((cap - entry6Raw) : Q) = ((146278930243612171169608058467185662783400420612247 / 584763824701680793571166282886500000000000000000000000) : Q) := by decide +kernel

theorem entry6Guards :
    ((((((2 * entryWidth6) - (bridgeParent6 + bridgeHeight6)) * b) - entry6Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth6) - (bridgeParent6 + bridgeHeight6)) * b) - (bridgeLoss6 / bridgeParent5)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth6 * b) * (bridgeDegree6 ^ 2)))) - 33) / (32 * (bridgeDegree6 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth6 * b) / bridgeDegree6) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree6) / 25) - entry6Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree6) / 12) - entry6Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth6 : Q) > (bridgeHeight6 : Q) := by decide +kernel

theorem entry6Radius :
    (entryWidth6 : Q) < ((3 * bridgeHeight6) : Q) ∧
    (((8 * bridgeHeight6) * b) : Q) > ((2 * entry6Point) : Q) := by decide +kernel

def cleanup6Point : Q := ((((bridgeDegree6 * cleanWidth6) / 3) + bridgeLoss6) / 1)
def cleanup6Joint : Q := (cleanup6Point + (bridgeLoss6 / bridgeParent5))
def cleanup6Raw : Q := (pad + cleanup6Joint)
theorem cleanup6RawPrice :
    (cleanup6Raw : Q) < (cap : Q) ∧
    ((cap - cleanup6Raw) : Q) = ((225277716075044973510788676810569618920661473037 / 439341716530188424921988191500000000000000000000000) : Q) := by decide +kernel

theorem cleanup6Guards :
    ((((((2 * cleanWidth6) - bridgeHeight6) * b) - cleanup6Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth6) - bridgeHeight6) * b) - (bridgeLoss6 / bridgeParent5)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth6 * b) * (bridgeDegree6 ^ 2)))) - 33) / (32 * (bridgeDegree6 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth6 * b) / bridgeDegree6) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree6) / 25) - cleanup6Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree6) / 12) - cleanup6Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth6 : Q) > (1 : Q) := by decide +kernel

theorem cleanup6Radius :
    (cleanWidth6 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup6Point) : Q) := by decide +kernel

def bridgeDegree7 : Q := ((((11 / 5) + (1 / bridgeParent6)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss7 : Q := (1 / ((3 * bridgeDegree7) * b))
def cleanWidth7 : Q := (((3 * (j - (bridgeLoss7 * (1 + (1 / bridgeParent6))))) / bridgeDegree7) - xi)
def bridgeHeight7 : Q := (cleanWidth7 - (1 / (10 ^ 22)))
def entryWidth7 : Q := (((3 * (((j - (bridgeLoss7 / bridgeParent6)) * bridgeHeight7) - bridgeLoss7)) / bridgeDegree7) - xi)
def bridgeParent7 : Q := (5523241373007688279566946067389 / 1000000000000000000000000000000)
theorem bridgeStep7 :
    (bridgeParent7 : Q) = ((min v ((down ((entryWidth7 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder7 :
    (1 : Q) < (bridgeHeight7 : Q) ∧
    (bridgeHeight7 : Q) < (bridgeParent6 : Q) ∧
    (bridgeParent6 : Q) < (bridgeParent7 : Q) ∧
    (bridgeParent7 : Q) < (entryWidth7 : Q) ∧
    (cleanWidth7 : Q) > (bridgeHeight7 : Q) ∧
    (b : Q) > ((bridgeLoss7 / bridgeParent6) : Q) ∧
    (((15 * (bridgeDegree7 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry7Point : Q := ((((bridgeDegree7 * entryWidth7) / 3) + bridgeLoss7) / bridgeHeight7)
def entry7Joint : Q := (entry7Point + (bridgeLoss7 / bridgeParent6))
def entry7Raw : Q := (pad + entry7Joint)
theorem entry7RawPrice :
    (entry7Raw : Q) < (cap : Q) ∧
    ((cap - entry7Raw) : Q) = ((8000000000000000000002796707846934474623459332703548597060609831898643674417378339449666347689454332488683118382622489777223461972326671253415449654631758007221616263089292903371251717377492200245106550660169 / 5531316216269411089333625841563103025325875896815160367072901084980369244674107194314684581277534327850584592682382195312871141048867804992213155150591805277411541908539436386636139568185807573919114838282144230000000000000000000000) : Q) := by decide +kernel

theorem entry7Guards :
    ((((((2 * entryWidth7) - (bridgeParent7 + bridgeHeight7)) * b) - entry7Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth7) - (bridgeParent7 + bridgeHeight7)) * b) - (bridgeLoss7 / bridgeParent6)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth7 * b) * (bridgeDegree7 ^ 2)))) - 33) / (32 * (bridgeDegree7 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth7 * b) / bridgeDegree7) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree7) / 25) - entry7Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree7) / 12) - entry7Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth7 : Q) > (bridgeHeight7 : Q) := by decide +kernel

theorem entry7Radius :
    (entryWidth7 : Q) < ((3 * bridgeHeight7) : Q) ∧
    (((8 * bridgeHeight7) * b) : Q) > ((2 * entry7Point) : Q) := by decide +kernel

def cleanup7Point : Q := ((((bridgeDegree7 * cleanWidth7) / 3) + bridgeLoss7) / 1)
def cleanup7Joint : Q := (cleanup7Point + (bridgeLoss7 / bridgeParent6))
def cleanup7Raw : Q := (pad + cleanup7Joint)
theorem cleanup7RawPrice :
    (cleanup7Raw : Q) < (cap : Q) ∧
    ((cap - cleanup7Raw) : Q) = ((2000000000000000000000233058987244539551954917233716615363159362710489 / 699176961733618655864751701149846089478088131467000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup7Guards :
    ((((((2 * cleanWidth7) - bridgeHeight7) * b) - cleanup7Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth7) - bridgeHeight7) * b) - (bridgeLoss7 / bridgeParent6)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth7 * b) * (bridgeDegree7 ^ 2)))) - 33) / (32 * (bridgeDegree7 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth7 * b) / bridgeDegree7) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree7) / 25) - cleanup7Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree7) / 12) - cleanup7Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth7 : Q) > (1 : Q) := by decide +kernel

theorem cleanup7Radius :
    (cleanWidth7 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup7Point) : Q) := by decide +kernel

def bridgeDegree8 : Q := ((((11 / 5) + (1 / bridgeParent7)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss8 : Q := (1 / ((3 * bridgeDegree8) * b))
def cleanWidth8 : Q := (((3 * (j - (bridgeLoss8 * (1 + (1 / bridgeParent7))))) / bridgeDegree8) - xi)
def bridgeHeight8 : Q := (cleanWidth8 - (1 / (10 ^ 22)))
def entryWidth8 : Q := (((3 * (((j - (bridgeLoss8 / bridgeParent7)) * bridgeHeight8) - bridgeLoss8)) / bridgeDegree8) - xi)
def bridgeParent8 : Q := (357994234301015547913108340579 / 62500000000000000000000000000)
theorem bridgeStep8 :
    (bridgeParent8 : Q) = ((min v ((down ((entryWidth8 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder8 :
    (1 : Q) < (bridgeHeight8 : Q) ∧
    (bridgeHeight8 : Q) < (bridgeParent7 : Q) ∧
    (bridgeParent7 : Q) < (bridgeParent8 : Q) ∧
    (bridgeParent8 : Q) < (entryWidth8 : Q) ∧
    (cleanWidth8 : Q) > (bridgeHeight8 : Q) ∧
    (b : Q) > ((bridgeLoss8 / bridgeParent7) : Q) ∧
    (((15 * (bridgeDegree8 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry8Point : Q := ((((bridgeDegree8 * entryWidth8) / 3) + bridgeLoss8) / bridgeHeight8)
def entry8Joint : Q := (entry8Point + (bridgeLoss8 / bridgeParent7))
def entry8Raw : Q := (pad + entry8Joint)
theorem entry8RawPrice :
    (entry8Raw : Q) < (cap : Q) ∧
    ((cap - entry8Raw) : Q) = ((35539338471938642045758581467163725128535483533691138902369492491648985962718321550404508487393716679021100684141615146948709342429515983364512181954968580456402360771351374111980635246230683482056952651410130959435837790219979869021247395056161885433594502671100550827097164984495974783461059776737247 / 25163689627608812366608557792268340077505382160948069361011997307601471033414325113372053390928278604519556061839118391876247845094530835565980250060743927596618003890168579299415116249253996160214161427404148188735150928335275859111706872116964958202816738208616643499141368291832268321457850273676708490000000000000000000000) : Q) := by decide +kernel

theorem entry8Guards :
    ((((((2 * entryWidth8) - (bridgeParent8 + bridgeHeight8)) * b) - entry8Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth8) - (bridgeParent8 + bridgeHeight8)) * b) - (bridgeLoss8 / bridgeParent7)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth8 * b) * (bridgeDegree8 ^ 2)))) - 33) / (32 * (bridgeDegree8 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth8 * b) / bridgeDegree8) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree8) / 25) - entry8Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree8) / 12) - entry8Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth8 : Q) > (bridgeHeight8 : Q) := by decide +kernel

theorem entry8Radius :
    (entryWidth8 : Q) < ((3 * bridgeHeight8) : Q) ∧
    (((8 * bridgeHeight8) * b) : Q) > ((2 * entry8Point) : Q) := by decide +kernel

def cleanup8Point : Q := ((((bridgeDegree8 * cleanWidth8) / 3) + bridgeLoss8) / 1)
def cleanup8Joint : Q := (cleanup8Point + (bridgeLoss8 / bridgeParent7))
def cleanup8Raw : Q := (pad + cleanup8Joint)
theorem cleanup8RawPrice :
    (cleanup8Raw : Q) < (cap : Q) ∧
    ((cap - cleanup8Raw) : Q) = ((32877827551542285537622065093761600935833025421700932719228066526100231617119964529252914570873429663 / 11585169366302807499076265102798157684199578300694851359893587758743712620288989000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup8Guards :
    ((((((2 * cleanWidth8) - bridgeHeight8) * b) - cleanup8Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth8) - bridgeHeight8) * b) - (bridgeLoss8 / bridgeParent7)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth8 * b) * (bridgeDegree8 ^ 2)))) - 33) / (32 * (bridgeDegree8 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth8 * b) / bridgeDegree8) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree8) / 25) - cleanup8Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree8) / 12) - cleanup8Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth8 : Q) > (1 : Q) := by decide +kernel

theorem cleanup8Radius :
    (cleanWidth8 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup8Point) : Q) := by decide +kernel

def bridgeDegree9 : Q := ((((11 / 5) + (1 / bridgeParent8)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss9 : Q := (1 / ((3 * bridgeDegree9) * b))
def cleanWidth9 : Q := (((3 * (j - (bridgeLoss9 * (1 + (1 / bridgeParent8))))) / bridgeDegree9) - xi)
def bridgeHeight9 : Q := (cleanWidth9 - (1 / (10 ^ 22)))
def entryWidth9 : Q := (((3 * (((j - (bridgeLoss9 / bridgeParent8)) * bridgeHeight9) - bridgeLoss9)) / bridgeDegree9) - xi)
def bridgeParent9 : Q := (5799769709414593978827353434663 / 1000000000000000000000000000000)
theorem bridgeStep9 :
    (bridgeParent9 : Q) = ((min v ((down ((entryWidth9 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder9 :
    (1 : Q) < (bridgeHeight9 : Q) ∧
    (bridgeHeight9 : Q) < (bridgeParent8 : Q) ∧
    (bridgeParent8 : Q) < (bridgeParent9 : Q) ∧
    (bridgeParent9 : Q) < (entryWidth9 : Q) ∧
    (cleanWidth9 : Q) > (bridgeHeight9 : Q) ∧
    (b : Q) > ((bridgeLoss9 / bridgeParent8) : Q) ∧
    (((15 * (bridgeDegree9 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry9Point : Q := ((((bridgeDegree9 * entryWidth9) / 3) + bridgeLoss9) / bridgeHeight9)
def entry9Joint : Q := (entry9Point + (bridgeLoss9 / bridgeParent8))
def entry9Raw : Q := (pad + entry9Joint)
theorem entry9RawPrice :
    (entry9Raw : Q) < (cap : Q) ∧
    ((cap - entry9Raw) : Q) = ((355505946589255030451985505777767913396072709390661541856140984686751064305908898845761839137191731529462133188326179866694307189390929595038058453492710307486307386537181489265294595428458909738072181784863918685503266601154673761859095819095870365441024165309843721683664125175505154476288987091 / 253779526947439629302960598795675554912527167915367159860159435717192105184157290704500415353433048676895045666832563252889765118848782071669301089974812154660058259404490301537552932031423470353056702433177942959469990412017790167503877290679885465998675400726278413281784043512083299022824634259970000000000000000000000) : Q) := by decide +kernel

theorem entry9Guards :
    ((((((2 * entryWidth9) - (bridgeParent9 + bridgeHeight9)) * b) - entry9Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth9) - (bridgeParent9 + bridgeHeight9)) * b) - (bridgeLoss9 / bridgeParent8)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth9 * b) * (bridgeDegree9 ^ 2)))) - 33) / (32 * (bridgeDegree9 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth9 * b) / bridgeDegree9) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree9) / 25) - entry9Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree9) / 12) - entry9Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth9 : Q) > (bridgeHeight9 : Q) := by decide +kernel

theorem entry9Radius :
    (entryWidth9 : Q) < ((3 * bridgeHeight9) : Q) ∧
    (((8 * bridgeHeight9) * b) : Q) > ((2 * entry9Point) : Q) := by decide +kernel

def cleanup9Point : Q := ((((bridgeDegree9 * cleanWidth9) / 3) + bridgeLoss9) / 1)
def cleanup9Joint : Q := (cleanup9Point + (bridgeLoss9 / bridgeParent8))
def cleanup9Raw : Q := (pad + cleanup9Joint)
theorem cleanup9RawPrice :
    (cleanup9Raw : Q) < (cap : Q) ∧
    ((cap - cleanup9Raw) : Q) = ((708406096218528504507448724835185579086326292998712506858418288320697960297890112107784782387633131 / 250301321056737258978878996137520575254864962093880893670336323354347162899393000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup9Guards :
    ((((((2 * cleanWidth9) - bridgeHeight9) * b) - cleanup9Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth9) - bridgeHeight9) * b) - (bridgeLoss9 / bridgeParent8)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth9 * b) * (bridgeDegree9 ^ 2)))) - 33) / (32 * (bridgeDegree9 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth9 * b) / bridgeDegree9) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree9) / 25) - cleanup9Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree9) / 12) - cleanup9Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth9 : Q) > (1 : Q) := by decide +kernel

theorem cleanup9Radius :
    (cleanWidth9 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup9Point) : Q) := by decide +kernel

def bridgeDegree10 : Q := ((((11 / 5) + (1 / bridgeParent9)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss10 : Q := (1 / ((3 * bridgeDegree10) * b))
def cleanWidth10 : Q := (((3 * (j - (bridgeLoss10 * (1 + (1 / bridgeParent9))))) / bridgeDegree10) - xi)
def bridgeHeight10 : Q := (cleanWidth10 - (1 / (10 ^ 22)))
def entryWidth10 : Q := (((3 * (((j - (bridgeLoss10 / bridgeParent9)) * bridgeHeight10) - bridgeLoss10)) / bridgeDegree10) - xi)
def bridgeParent10 : Q := (728003614129524563666397537567 / 125000000000000000000000000000)
theorem bridgeStep10 :
    (bridgeParent10 : Q) = ((min v ((down ((entryWidth10 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder10 :
    (1 : Q) < (bridgeHeight10 : Q) ∧
    (bridgeHeight10 : Q) < (bridgeParent9 : Q) ∧
    (bridgeParent9 : Q) < (bridgeParent10 : Q) ∧
    (bridgeParent10 : Q) < (entryWidth10 : Q) ∧
    (cleanWidth10 : Q) > (bridgeHeight10 : Q) ∧
    (b : Q) > ((bridgeLoss10 / bridgeParent9) : Q) ∧
    (((15 * (bridgeDegree10 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry10Point : Q := ((((bridgeDegree10 * entryWidth10) / 3) + bridgeLoss10) / bridgeHeight10)
def entry10Joint : Q := (entry10Point + (bridgeLoss10 / bridgeParent9))
def entry10Raw : Q := (pad + entry10Joint)
theorem entry10RawPrice :
    (entry10Raw : Q) < (cap : Q) ∧
    ((cap - entry10Raw) : Q) = ((40703087640550830274962476333291102558102305572239735317237084630429275795635943542153306808062975538036176932801184937352541290073195916041516770759660425213577060859439805159368724585354548911285389180771972838309145627355848591068716588564297226706090831667501728981275518783485188176968938828803061 / 29135635788133483755284923400432494641591846479709836384565704043328151435596027802500509721267570611867384489393231866510530892578477705359516363270554995010570839484930358923472726923470770950203889374415914722111361745512634557119650950272289210094744212637236430277120575256184107901600250186494989870000000000000000000000) : Q) := by decide +kernel

theorem entry10Guards :
    ((((((2 * entryWidth10) - (bridgeParent10 + bridgeHeight10)) * b) - entry10Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth10) - (bridgeParent10 + bridgeHeight10)) * b) - (bridgeLoss10 / bridgeParent9)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth10 * b) * (bridgeDegree10 ^ 2)))) - 33) / (32 * (bridgeDegree10 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth10 * b) / bridgeDegree10) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree10) / 25) - entry10Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree10) / 12) - entry10Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth10 : Q) > (bridgeHeight10 : Q) := by decide +kernel

theorem entry10Radius :
    (entryWidth10 : Q) < ((3 * bridgeHeight10) : Q) ∧
    (((8 * bridgeHeight10) * b) : Q) > ((2 * entry10Point) : Q) := by decide +kernel

def cleanup10Point : Q := ((((bridgeDegree10 * cleanWidth10) / 3) + bridgeLoss10) / 1)
def cleanup10Joint : Q := (cleanup10Point + (bridgeLoss10 / bridgeParent9))
def cleanup10Raw : Q := (pad + cleanup10Joint)
theorem cleanup10RawPrice :
    (cleanup10Raw : Q) < (cap : Q) ∧
    ((cap - cleanup10Raw) : Q) = ((34398733401780266883554498956010683168165711243312732628571334656756781178123926005946373838338840621 / 12165196092549504497133729938197885714003970270343534371778017839121515016521863000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup10Guards :
    ((((((2 * cleanWidth10) - bridgeHeight10) * b) - cleanup10Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth10) - bridgeHeight10) * b) - (bridgeLoss10 / bridgeParent9)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth10 * b) * (bridgeDegree10 ^ 2)))) - 33) / (32 * (bridgeDegree10 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth10 * b) / bridgeDegree10) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree10) / 25) - cleanup10Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree10) / 12) - cleanup10Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth10 : Q) > (1 : Q) := by decide +kernel

theorem cleanup10Radius :
    (cleanWidth10 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup10Point) : Q) := by decide +kernel

def bridgeDegree11 : Q := ((((11 / 5) + (1 / bridgeParent10)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss11 : Q := (1 / ((3 * bridgeDegree11) * b))
def cleanWidth11 : Q := (((3 * (j - (bridgeLoss11 * (1 + (1 / bridgeParent10))))) / bridgeDegree11) - xi)
def bridgeHeight11 : Q := (cleanWidth11 - (1 / (10 ^ 22)))
def entryWidth11 : Q := (((3 * (((j - (bridgeLoss11 / bridgeParent10)) * bridgeHeight11) - bridgeLoss11)) / bridgeDegree11) - xi)
def bridgeParent11 : Q := (1458027227822324964397791550211 / 250000000000000000000000000000)
theorem bridgeStep11 :
    (bridgeParent11 : Q) = ((min v ((down ((entryWidth11 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder11 :
    (1 : Q) < (bridgeHeight11 : Q) ∧
    (bridgeHeight11 : Q) < (bridgeParent10 : Q) ∧
    (bridgeParent10 : Q) < (bridgeParent11 : Q) ∧
    (bridgeParent11 : Q) < (entryWidth11 : Q) ∧
    (cleanWidth11 : Q) > (bridgeHeight11 : Q) ∧
    (b : Q) > ((bridgeLoss11 / bridgeParent10) : Q) ∧
    (((15 * (bridgeDegree11 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry11Point : Q := ((((bridgeDegree11 * entryWidth11) / 3) + bridgeLoss11) / bridgeHeight11)
def entry11Joint : Q := (entry11Point + (bridgeLoss11 / bridgeParent10))
def entry11Raw : Q := (pad + entry11Joint)
theorem entry11RawPrice :
    (entry11Raw : Q) < (cap : Q) ∧
    ((cap - entry11Raw) : Q) = ((80426882617124944399446381224384002425541926600225597826284862401302496369072800149109829676832366248530656816951277758221414775029455859822866300286734748430125960072203122967018964121597054550702772530983166074450690099147013809962675837903045703220053343562768955092154182029523724546680332329069 / 57622600930480085187418798525955292809881799343043767932756725272005277957228275774129650111151921597060980801266993356943204822432864607688109903790586787502597516061693232600815147344672592521155472854632067983947005384123480565675461564401107241472758994500541962796443195928637170899595490331407230000000000000000000000) : Q) := by decide +kernel

theorem entry11Guards :
    ((((((2 * entryWidth11) - (bridgeParent11 + bridgeHeight11)) * b) - entry11Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth11) - (bridgeParent11 + bridgeHeight11)) * b) - (bridgeLoss11 / bridgeParent10)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth11 * b) * (bridgeDegree11 ^ 2)))) - 33) / (32 * (bridgeDegree11 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth11 * b) / bridgeDegree11) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree11) / 25) - entry11Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree11) / 12) - entry11Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth11 : Q) > (bridgeHeight11 : Q) := by decide +kernel

theorem entry11Radius :
    (entryWidth11 : Q) < ((3 * bridgeHeight11) : Q) ∧
    (((8 * bridgeHeight11) * b) : Q) > ((2 * entry11Point) : Q) := by decide +kernel

def cleanup11Point : Q := ((((bridgeDegree11 * cleanWidth11) / 3) + bridgeLoss11) / 1)
def cleanup11Joint : Q := (cleanup11Point + (bridgeLoss11 / bridgeParent10))
def cleanup11Raw : Q := (pad + cleanup11Joint)
theorem cleanup11RawPrice :
    (cleanup11Raw : Q) < (cap : Q) ∧
    ((cap - cleanup11Raw) : Q) = ((4316519877712385100165695459973558174677661506018082125319547238862413523101550992002933616967320789 / 1527010065174524032984518054246375958641716587240569304652976008800850901962367000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup11Guards :
    ((((((2 * cleanWidth11) - bridgeHeight11) * b) - cleanup11Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth11) - bridgeHeight11) * b) - (bridgeLoss11 / bridgeParent10)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth11 * b) * (bridgeDegree11 ^ 2)))) - 33) / (32 * (bridgeDegree11 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth11 * b) / bridgeDegree11) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree11) / 25) - cleanup11Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree11) / 12) - cleanup11Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth11 : Q) > (1 : Q) := by decide +kernel

theorem cleanup11Radius :
    (cleanWidth11 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup11Point) : Q) := by decide +kernel

def bridgeDegree12 : Q := ((((11 / 5) + (1 / bridgeParent11)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss12 : Q := (1 / ((3 * bridgeDegree12) * b))
def cleanWidth12 : Q := (((3 * (j - (bridgeLoss12 * (1 + (1 / bridgeParent11))))) / bridgeDegree12) - xi)
def bridgeHeight12 : Q := (cleanWidth12 - (1 / (10 ^ 22)))
def entryWidth12 : Q := (((3 * (((j - (bridgeLoss12 / bridgeParent11)) * bridgeHeight12) - bridgeLoss12)) / bridgeDegree12) - xi)
def bridgeParent12 : Q := (2917394011613122668712904272091 / 500000000000000000000000000000)
theorem bridgeStep12 :
    (bridgeParent12 : Q) = ((min v ((down ((entryWidth12 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder12 :
    (1 : Q) < (bridgeHeight12 : Q) ∧
    (bridgeHeight12 : Q) < (bridgeParent11 : Q) ∧
    (bridgeParent11 : Q) < (bridgeParent12 : Q) ∧
    (bridgeParent12 : Q) < (entryWidth12 : Q) ∧
    (cleanWidth12 : Q) > (bridgeHeight12 : Q) ∧
    (b : Q) > ((bridgeLoss12 / bridgeParent11) : Q) ∧
    (((15 * (bridgeDegree12 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry12Point : Q := ((((bridgeDegree12 * entryWidth12) / 3) + bridgeLoss12) / bridgeHeight12)
def entry12Joint : Q := (entry12Point + (bridgeLoss12 / bridgeParent11))
def entry12Raw : Q := (pad + entry12Joint)
theorem entry12RawPrice :
    (entry12Raw : Q) < (cap : Q) ∧
    ((cap - entry12Raw) : Q) = ((23922308245751040589762622486897597892687099617595088462115598269450672274238985485464728643576038883179504130641267245840839791773293158396683854372606809837683473737438869817701016320852615522727949386313570302331024402177395019818148664051100421901286616537235174642305232936216225852783089884339 / 17144522340997117728597313649182305554636723034971613125276728238005461834068834620130462115209707168708000660887722086501968487702581303005360486651177430733384168128277174513085867084799301246844577710027431314396406360942466835684222979961694756614001555761188637478598720344828645468581580338168130000000000000000000000) : Q) := by decide +kernel

theorem entry12Guards :
    ((((((2 * entryWidth12) - (bridgeParent12 + bridgeHeight12)) * b) - entry12Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth12) - (bridgeParent12 + bridgeHeight12)) * b) - (bridgeLoss12 / bridgeParent11)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth12 * b) * (bridgeDegree12 ^ 2)))) - 33) / (32 * (bridgeDegree12 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth12 * b) / bridgeDegree12) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree12) / 25) - entry12Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree12) / 12) - entry12Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth12 : Q) > (bridgeHeight12 : Q) := by decide +kernel

theorem entry12Radius :
    (entryWidth12 : Q) < ((3 * bridgeHeight12) : Q) ∧
    (((8 * bridgeHeight12) * b) : Q) > ((2 * entry12Point) : Q) := by decide +kernel

def cleanup12Point : Q := ((((bridgeDegree12 * cleanWidth12) / 3) + bridgeLoss12) / 1)
def cleanup12Joint : Q := (cleanup12Point + (bridgeLoss12 / bridgeParent11))
def cleanup12Raw : Q := (pad + cleanup12Joint)
theorem cleanup12RawPrice :
    (cleanup12Raw : Q) < (cap : Q) ∧
    ((cap - cleanup12Raw) : Q) = ((2881383251007595768062957648402591234597217101745374862109328888788557682573547990978640246099863179 / 1019419047273703791651305236124586327986666365673047720643972935920738299589537000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup12Guards :
    ((((((2 * cleanWidth12) - bridgeHeight12) * b) - cleanup12Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth12) - bridgeHeight12) * b) - (bridgeLoss12 / bridgeParent11)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth12 * b) * (bridgeDegree12 ^ 2)))) - 33) / (32 * (bridgeDegree12 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth12 * b) / bridgeDegree12) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree12) / 25) - cleanup12Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree12) / 12) - cleanup12Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth12 : Q) > (1 : Q) := by decide +kernel

theorem cleanup12Radius :
    (cleanWidth12 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup12Point) : Q) := by decide +kernel

def bridgeDegree13 : Q := ((((11 / 5) + (1 / bridgeParent12)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss13 : Q := (1 / ((3 * bridgeDegree13) * b))
def cleanWidth13 : Q := (((3 * (j - (bridgeLoss13 * (1 + (1 / bridgeParent12))))) / bridgeDegree13) - xi)
def bridgeHeight13 : Q := (cleanWidth13 - (1 / (10 ^ 22)))
def entryWidth13 : Q := (((3 * (((j - (bridgeLoss13 / bridgeParent12)) * bridgeHeight13) - bridgeLoss13)) / bridgeDegree13) - xi)
def bridgeParent13 : Q := (5835675018216926907172547418899 / 1000000000000000000000000000000)
theorem bridgeStep13 :
    (bridgeParent13 : Q) = ((min v ((down ((entryWidth13 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder13 :
    (1 : Q) < (bridgeHeight13 : Q) ∧
    (bridgeHeight13 : Q) < (bridgeParent12 : Q) ∧
    (bridgeParent12 : Q) < (bridgeParent13 : Q) ∧
    (bridgeParent13 : Q) < (entryWidth13 : Q) ∧
    (cleanWidth13 : Q) > (bridgeHeight13 : Q) ∧
    (b : Q) > ((bridgeLoss13 / bridgeParent12) : Q) ∧
    (((15 * (bridgeDegree13 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry13Point : Q := ((((bridgeDegree13 * entryWidth13) / 3) + bridgeLoss13) / bridgeHeight13)
def entry13Joint : Q := (entry13Point + (bridgeLoss13 / bridgeParent12))
def entry13Raw : Q := (pad + entry13Joint)
theorem entry13RawPrice :
    (entry13Raw : Q) < (cap : Q) ∧
    ((cap - entry13Raw) : Q) = ((5173827560945573299096866970285767240252627725169121147803959760497181613641314557921035135757251052568725724690913603568021469618446663090060228926539067782478792945458566385282000242734891358961875133055497604325229867175557359398971251197569908678397809027409836530395044836739762330834725037412473 / 3708322641154384184537929742245375349095201807139690432498141678592927083483686112713190815930336057202290511116134742478120474859671292341608610525929843047676588199169291571601500299499868185906119187967519036813651984939619079930339923473391340374353341704977084358157367554114338430824540737653883910000000000000000000000) : Q) := by decide +kernel

theorem entry13Guards :
    ((((((2 * entryWidth13) - (bridgeParent13 + bridgeHeight13)) * b) - entry13Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth13) - (bridgeParent13 + bridgeHeight13)) * b) - (bridgeLoss13 / bridgeParent12)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth13 * b) * (bridgeDegree13 ^ 2)))) - 33) / (32 * (bridgeDegree13 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth13 * b) / bridgeDegree13) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree13) / 25) - entry13Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree13) / 12) - entry13Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth13 : Q) > (bridgeHeight13 : Q) := by decide +kernel

theorem entry13Radius :
    (entryWidth13 : Q) < ((3 * bridgeHeight13) : Q) ∧
    (((8 * bridgeHeight13) * b) : Q) > ((2 * entry13Point) : Q) := by decide +kernel

def cleanup13Point : Q := ((((bridgeDegree13 * cleanWidth13) / 3) + bridgeLoss13) / 1)
def cleanup13Joint : Q := (cleanup13Point + (bridgeLoss13 / bridgeParent12))
def cleanup13Raw : Q := (pad + cleanup13Joint)
theorem cleanup13RawPrice :
    (cleanup13Raw : Q) < (cap : Q) ∧
    ((cap - cleanup13Raw) : Q) = ((17295667063872174677923013271181719516488658393057482495574484315372294863560977241067413827946987497 / 6119324043658549465975179172447486723452946116884590682931723202241483840962491000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup13Guards :
    ((((((2 * cleanWidth13) - bridgeHeight13) * b) - cleanup13Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth13) - bridgeHeight13) * b) - (bridgeLoss13 / bridgeParent12)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth13 * b) * (bridgeDegree13 ^ 2)))) - 33) / (32 * (bridgeDegree13 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth13 * b) / bridgeDegree13) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree13) / 25) - cleanup13Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree13) / 12) - cleanup13Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth13 : Q) > (1 : Q) := by decide +kernel

theorem cleanup13Radius :
    (cleanWidth13 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup13Point) : Q) := by decide +kernel

def bridgeDegree14 : Q := ((((11 / 5) + (1 / bridgeParent13)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss14 : Q := (1 / ((3 * bridgeDegree14) * b))
def cleanWidth14 : Q := (((3 * (j - (bridgeLoss14 * (1 + (1 / bridgeParent13))))) / bridgeDegree14) - xi)
def bridgeHeight14 : Q := (cleanWidth14 - (1 / (10 ^ 22)))
def entryWidth14 : Q := (((3 * (((j - (bridgeLoss14 / bridgeParent13)) * bridgeHeight14) - bridgeLoss14)) / bridgeDegree14) - xi)
def bridgeParent14 : Q := (5835968537338684532010508845191 / 1000000000000000000000000000000)
theorem bridgeStep14 :
    (bridgeParent14 : Q) = ((min v ((down ((entryWidth14 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder14 :
    (1 : Q) < (bridgeHeight14 : Q) ∧
    (bridgeHeight14 : Q) < (bridgeParent13 : Q) ∧
    (bridgeParent13 : Q) < (bridgeParent14 : Q) ∧
    (bridgeParent14 : Q) < (entryWidth14 : Q) ∧
    (cleanWidth14 : Q) > (bridgeHeight14 : Q) ∧
    (b : Q) > ((bridgeLoss14 / bridgeParent13) : Q) ∧
    (((15 * (bridgeDegree14 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry14Point : Q := ((((bridgeDegree14 * entryWidth14) / 3) + bridgeLoss14) / bridgeHeight14)
def entry14Joint : Q := (entry14Point + (bridgeLoss14 / bridgeParent13))
def entry14Raw : Q := (pad + entry14Joint)
theorem entry14RawPrice :
    (entry14Raw : Q) < (cap : Q) ∧
    ((cap - entry14Raw) : Q) = ((56801282741063949329995794153482338123545736988661915531645284888782047303751581988437447283227281598133827826452891333230630526902542308235687566335331835863922033310034590554025229338569133164322799390863566539042516484372828771000572563905819127325051893258473147064771840713071645150320478824153 / 40713460606865279951852673821770303767910977986482834554161175616931735699536965670522150392209083774453985154591754097992490139419619616863385212943087465630594711678854478582448343213657014189210912337933492937311293425462005234432318249402181465550152829880775823347540477276746357100394241988029510000000000000000000000) : Q) := by decide +kernel

theorem entry14Guards :
    ((((((2 * entryWidth14) - (bridgeParent14 + bridgeHeight14)) * b) - entry14Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth14) - (bridgeParent14 + bridgeHeight14)) * b) - (bridgeLoss14 / bridgeParent13)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth14 * b) * (bridgeDegree14 ^ 2)))) - 33) / (32 * (bridgeDegree14 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth14 * b) / bridgeDegree14) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree14) / 25) - entry14Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree14) / 12) - entry14Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth14 : Q) > (bridgeHeight14 : Q) := by decide +kernel

theorem entry14Radius :
    (entryWidth14 : Q) < ((3 * bridgeHeight14) : Q) ∧
    (((8 * bridgeHeight14) * b) : Q) > ((2 * entry14Point) : Q) := by decide +kernel

def cleanup14Point : Q := ((((bridgeDegree14 * cleanWidth14) / 3) + bridgeLoss14) / 1)
def cleanup14Joint : Q := (cleanup14Point + (bridgeLoss14 / bridgeParent13))
def cleanup14Raw : Q := (pad + cleanup14Joint)
theorem cleanup14RawPrice :
    (cleanup14Raw : Q) < (cap : Q) ∧
    ((cap - cleanup14Raw) : Q) = ((3844023622243677554383676774830377965628515982569134241943025590295309747094134344265741208514710537 / 1360056509633896885547947707402725829076770885929241282403032797223625544131611000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup14Guards :
    ((((((2 * cleanWidth14) - bridgeHeight14) * b) - cleanup14Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth14) - bridgeHeight14) * b) - (bridgeLoss14 / bridgeParent13)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth14 * b) * (bridgeDegree14 ^ 2)))) - 33) / (32 * (bridgeDegree14 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth14 * b) / bridgeDegree14) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree14) / 25) - cleanup14Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree14) / 12) - cleanup14Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth14 : Q) > (1 : Q) := by decide +kernel

theorem cleanup14Radius :
    (cleanWidth14 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup14Point) : Q) := by decide +kernel

def bridgeDegree15 : Q := ((((11 / 5) + (1 / bridgeParent14)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss15 : Q := (1 / ((3 * bridgeDegree15) * b))
def cleanWidth15 : Q := (((3 * (j - (bridgeLoss15 * (1 + (1 / bridgeParent14))))) / bridgeDegree15) - xi)
def bridgeHeight15 : Q := (cleanWidth15 - (1 / (10 ^ 22)))
def entryWidth15 : Q := (((3 * (((j - (bridgeLoss15 / bridgeParent14)) * bridgeHeight15) - bridgeLoss15)) / bridgeDegree15) - xi)
def bridgeParent15 : Q := (5836065651026769553736336756013 / 1000000000000000000000000000000)
theorem bridgeStep15 :
    (bridgeParent15 : Q) = ((min v ((down ((entryWidth15 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder15 :
    (1 : Q) < (bridgeHeight15 : Q) ∧
    (bridgeHeight15 : Q) < (bridgeParent14 : Q) ∧
    (bridgeParent14 : Q) < (bridgeParent15 : Q) ∧
    (bridgeParent15 : Q) < (entryWidth15 : Q) ∧
    (cleanWidth15 : Q) > (bridgeHeight15 : Q) ∧
    (b : Q) > ((bridgeLoss15 / bridgeParent14) : Q) ∧
    (((15 * (bridgeDegree15 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry15Point : Q := ((((bridgeDegree15 * entryWidth15) / 3) + bridgeLoss15) / bridgeHeight15)
def entry15Joint : Q := (entry15Point + (bridgeLoss15 / bridgeParent14))
def entry15Raw : Q := (pad + entry15Joint)
theorem entry15RawPrice :
    (entry15Raw : Q) < (cap : Q) ∧
    ((cap - entry15Raw) : Q) = ((1533849334955272908029400237728995140901556270694055850596027219398063351617540391011547500765348347824163394504205583221265672848373583062791739346968839900486083810429420287952528977876557287552311239713311302467376007687581168358150883735000205198584619482823786161001345449544560658248009491045199 / 1099429314916835064975771404744524749944553353305484089816694993543423387063674537058469194716473928657594872472020352086526809056592307863180266261799713177315620068640980498584537042553578908850195216175181396515134848136755150081553953289048982423147810458491138288027871872061274982778156867955084330000000000000000000000) : Q) := by decide +kernel

theorem entry15Guards :
    ((((((2 * entryWidth15) - (bridgeParent15 + bridgeHeight15)) * b) - entry15Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth15) - (bridgeParent15 + bridgeHeight15)) * b) - (bridgeLoss15 / bridgeParent14)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth15 * b) * (bridgeDegree15 ^ 2)))) - 33) / (32 * (bridgeDegree15 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth15 * b) / bridgeDegree15) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree15) / 25) - entry15Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree15) / 12) - entry15Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth15 : Q) > (bridgeHeight15 : Q) := by decide +kernel

theorem entry15Radius :
    (entryWidth15 : Q) < ((3 * bridgeHeight15) : Q) ∧
    (((8 * bridgeHeight15) * b) : Q) > ((2 * entry15Point) : Q) := by decide +kernel

def cleanup15Point : Q := ((((bridgeDegree15 * cleanWidth15) / 3) + bridgeLoss15) / 1)
def cleanup15Joint : Q := (cleanup15Point + (bridgeLoss15 / bridgeParent14))
def cleanup15Raw : Q := (pad + cleanup15Joint)
theorem cleanup15RawPrice :
    (cleanup15Raw : Q) < (cap : Q) ∧
    ((cap - cleanup15Raw) : Q) = ((11532608985120921642020626341100403150624286733846935907771740486916900828562029152443534747052908399 / 4080374750709451872860201540807723315221460750702485686087457330604241158725197000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup15Guards :
    ((((((2 * cleanWidth15) - bridgeHeight15) * b) - cleanup15Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth15) - bridgeHeight15) * b) - (bridgeLoss15 / bridgeParent14)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth15 * b) * (bridgeDegree15 ^ 2)))) - 33) / (32 * (bridgeDegree15 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth15 * b) / bridgeDegree15) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree15) / 25) - cleanup15Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree15) / 12) - cleanup15Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth15 : Q) > (1 : Q) := by decide +kernel

theorem cleanup15Radius :
    (cleanWidth15 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup15Point) : Q) := by decide +kernel

def bridgeDegree16 : Q := ((((11 / 5) + (1 / bridgeParent15)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss16 : Q := (1 / ((3 * bridgeDegree16) * b))
def cleanWidth16 : Q := (((3 * (j - (bridgeLoss16 * (1 + (1 / bridgeParent15))))) / bridgeDegree16) - xi)
def bridgeHeight16 : Q := (cleanWidth16 - (1 / (10 ^ 22)))
def entryWidth16 : Q := (((3 * (((j - (bridgeLoss16 / bridgeParent15)) * bridgeHeight16) - bridgeLoss16)) / bridgeDegree16) - xi)
def bridgeParent16 : Q := (729512222537878391262495633757 / 125000000000000000000000000000)
theorem bridgeStep16 :
    (bridgeParent16 : Q) = ((min v ((down ((entryWidth16 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder16 :
    (1 : Q) < (bridgeHeight16 : Q) ∧
    (bridgeHeight16 : Q) < (bridgeParent15 : Q) ∧
    (bridgeParent15 : Q) < (bridgeParent16 : Q) ∧
    (bridgeParent16 : Q) < (entryWidth16 : Q) ∧
    (cleanWidth16 : Q) > (bridgeHeight16 : Q) ∧
    (b : Q) > ((bridgeLoss16 / bridgeParent15) : Q) ∧
    (((15 * (bridgeDegree16 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry16Point : Q := ((((bridgeDegree16 * entryWidth16) / 3) + bridgeLoss16) / bridgeHeight16)
def entry16Joint : Q := (entry16Point + (bridgeLoss16 / bridgeParent15))
def entry16Raw : Q := (pad + entry16Joint)
theorem entry16RawPrice :
    (entry16Raw : Q) < (cap : Q) ∧
    ((cap - entry16Raw) : Q) = ((41415850132731200250584929421942699451546400666990516908872987885543137536495267952806710812376610094869966340031257958497731649166614188382582077722536565481148705823987180674466271277353990671153948367033445439404142114807026617469934611529693874579428648781966966990438166171660263413710567139960911 / 29686073430619465839178949942017468643165429773921716670503814986249206615800666546562994214261391901881933504078962529115880542977646361234550448278854636725589852673618543930325854700547303760856866015933698822324257184802315132537370327989591824278108779531817122521415844421293333073475512843812899370000000000000000000000) : Q) := by decide +kernel

theorem entry16Guards :
    ((((((2 * entryWidth16) - (bridgeParent16 + bridgeHeight16)) * b) - entry16Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth16) - (bridgeParent16 + bridgeHeight16)) * b) - (bridgeLoss16 / bridgeParent15)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth16 * b) * (bridgeDegree16 ^ 2)))) - 33) / (32 * (bridgeDegree16 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth16 * b) / bridgeDegree16) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree16) / 25) - entry16Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree16) / 12) - entry16Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth16 : Q) > (bridgeHeight16 : Q) := by decide +kernel

theorem entry16Radius :
    (entryWidth16 : Q) < ((3 * bridgeHeight16) : Q) ∧
    (((8 * bridgeHeight16) * b) : Q) > ((2 * entry16Point) : Q) := by decide +kernel

def cleanup16Point : Q := ((((bridgeDegree16 * cleanWidth16) / 3) + bridgeLoss16) / 1)
def cleanup16Joint : Q := (cleanup16Point + (bridgeLoss16 / bridgeParent15))
def cleanup16Raw : Q := (pad + cleanup16Joint)
theorem cleanup16RawPrice :
    (cleanup16Raw : Q) < (cap : Q) ∧
    ((cap - cleanup16Raw) : Q) = ((34598361080647232545553932600721862829904673403877096352395938582311935858274131505971220727446761071 / 12241327951088489714020211631289057187815746935807574822394517913662182340283213000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup16Guards :
    ((((((2 * cleanWidth16) - bridgeHeight16) * b) - cleanup16Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth16) - bridgeHeight16) * b) - (bridgeLoss16 / bridgeParent15)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth16 * b) * (bridgeDegree16 ^ 2)))) - 33) / (32 * (bridgeDegree16 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth16 * b) / bridgeDegree16) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree16) / 25) - cleanup16Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree16) / 12) - cleanup16Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth16 : Q) > (1 : Q) := by decide +kernel

theorem cleanup16Radius :
    (cleanWidth16 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup16Point) : Q) := by decide +kernel

def bridgeDegree17 : Q := ((((11 / 5) + (1 / bridgeParent16)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss17 : Q := (1 / ((3 * bridgeDegree17) * b))
def cleanWidth17 : Q := (((3 * (j - (bridgeLoss17 * (1 + (1 / bridgeParent16))))) / bridgeDegree17) - xi)
def bridgeHeight17 : Q := (cleanWidth17 - (1 / (10 ^ 22)))
def entryWidth17 : Q := (((3 * (((j - (bridgeLoss17 / bridgeParent16)) * bridgeHeight17) - bridgeLoss17)) / bridgeDegree17) - xi)
def bridgeParent17 : Q := (2918054204911415086270681760541 / 500000000000000000000000000000)
theorem bridgeStep17 :
    (bridgeParent17 : Q) = ((min v ((down ((entryWidth17 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder17 :
    (1 : Q) < (bridgeHeight17 : Q) ∧
    (bridgeHeight17 : Q) < (bridgeParent16 : Q) ∧
    (bridgeParent16 : Q) < (bridgeParent17 : Q) ∧
    (bridgeParent17 : Q) < (entryWidth17 : Q) ∧
    (cleanWidth17 : Q) > (bridgeHeight17 : Q) ∧
    (b : Q) > ((bridgeLoss17 / bridgeParent16) : Q) ∧
    (((15 * (bridgeDegree17 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry17Point : Q := ((((bridgeDegree17 * entryWidth17) / 3) + bridgeLoss17) / bridgeHeight17)
def entry17Joint : Q := (entry17Point + (bridgeLoss17 / bridgeParent16))
def entry17Raw : Q := (pad + entry17Joint)
theorem entry17RawPrice :
    (entry17Raw : Q) < (cap : Q) ∧
    ((cap - entry17Raw) : Q) = ((110962375498172084662107203917095337689726478494110436238881760880346386564207904600939143972387562505156871060633011618466986502374599631387976726387116583201229646315909067600240091193063555563546206661192541560608534272804661735240187867295101274111911205138944676093580456373320236979661032471 / 79535761009556994917339971641249258804958580089209254348476657222483138186955955364417214241585646449735533846934325679968885359055494821083652153307993614635341179366116606400179889199746161211420808854450439899506808067152032108027215446504204863426815318608777605466692901816804321796711859284570000000000000000000000) : Q) := by decide +kernel

theorem entry17Guards :
    ((((((2 * entryWidth17) - (bridgeParent17 + bridgeHeight17)) * b) - entry17Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth17) - (bridgeParent17 + bridgeHeight17)) * b) - (bridgeLoss17 / bridgeParent16)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth17 * b) * (bridgeDegree17 ^ 2)))) - 33) / (32 * (bridgeDegree17 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth17 * b) / bridgeDegree17) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree17) / 25) - entry17Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree17) / 12) - entry17Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth17 : Q) > (bridgeHeight17 : Q) := by decide +kernel

theorem entry17Radius :
    (entryWidth17 : Q) < ((3 * bridgeHeight17) : Q) ∧
    (((8 * bridgeHeight17) * b) : Q) > ((2 * entry17Point) : Q) := by decide +kernel

def cleanup17Point : Q := ((((bridgeDegree17 * cleanWidth17) / 3) + bridgeLoss17) / 1)
def cleanup17Joint : Q := (cleanup17Point + (bridgeLoss17 / bridgeParent16))
def cleanup17Raw : Q := (pad + cleanup17Joint)
theorem cleanup17RawPrice :
    (cleanup17Raw : Q) < (cap : Q) ∧
    ((cap - cleanup17Raw) : Q) = ((480535247106481239104915115978089063699680625179765197722311815493363912008718247255892347788792391 / 170019379767191099041875539295593166935446480091736026154741767677043366377173000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup17Guards :
    ((((((2 * cleanWidth17) - bridgeHeight17) * b) - cleanup17Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth17) - bridgeHeight17) * b) - (bridgeLoss17 / bridgeParent16)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth17 * b) * (bridgeDegree17 ^ 2)))) - 33) / (32 * (bridgeDegree17 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth17 * b) / bridgeDegree17) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree17) / 25) - cleanup17Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree17) / 12) - cleanup17Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth17 : Q) > (1 : Q) := by decide +kernel

theorem cleanup17Radius :
    (cleanWidth17 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup17Point) : Q) := by decide +kernel

def bridgeDegree18 : Q := ((((11 / 5) + (1 / bridgeParent17)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss18 : Q := (1 / ((3 * bridgeDegree18) * b))
def cleanWidth18 : Q := (((3 * (j - (bridgeLoss18 * (1 + (1 / bridgeParent17))))) / bridgeDegree18) - xi)
def bridgeHeight18 : Q := (cleanWidth18 - (1 / (10 ^ 22)))
def entryWidth18 : Q := (((3 * (((j - (bridgeLoss18 / bridgeParent17)) * bridgeHeight18) - bridgeLoss18)) / bridgeDegree18) - xi)
def bridgeParent18 : Q := (5836111926429292950837184275347 / 1000000000000000000000000000000)
theorem bridgeStep18 :
    (bridgeParent18 : Q) = ((min v ((down ((entryWidth18 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder18 :
    (1 : Q) < (bridgeHeight18 : Q) ∧
    (bridgeHeight18 : Q) < (bridgeParent17 : Q) ∧
    (bridgeParent17 : Q) < (bridgeParent18 : Q) ∧
    (bridgeParent18 : Q) < (entryWidth18 : Q) ∧
    (cleanWidth18 : Q) > (bridgeHeight18 : Q) ∧
    (b : Q) > ((bridgeLoss18 / bridgeParent17) : Q) ∧
    (((15 * (bridgeDegree18 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry18Point : Q := ((((bridgeDegree18 * entryWidth18) / 3) + bridgeLoss18) / bridgeHeight18)
def entry18Joint : Q := (entry18Point + (bridgeLoss18 / bridgeParent17))
def entry18Raw : Q := (pad + entry18Joint)
theorem entry18RawPrice :
    (entry18Raw : Q) < (cap : Q) ∧
    ((cap - entry18Raw) : Q) = ((5177086834867895009240244899545330354535739125579252857738662859934758483469609361232241580605135806743093265086802555459914315492879689947033695487677994626067283658091652132278848874064991531395868450528714303417313845871663791604806906886709971523997965910888376825293609538956069219367852747401023 / 3710840741698869067772378437721660865343091717005554761013223910369667461329283674163301617442504453886687039934149051446544510383916450335028784501813999387599372255259445361881656906349870551054855421825711055759477916927843154517221772877214822873790620863782485713751051037303957157608608593357662410000000000000000000000) : Q) := by decide +kernel

theorem entry18Guards :
    ((((((2 * entryWidth18) - (bridgeParent18 + bridgeHeight18)) * b) - entry18Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth18) - (bridgeParent18 + bridgeHeight18)) * b) - (bridgeLoss18 / bridgeParent17)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth18 * b) * (bridgeDegree18 ^ 2)))) - 33) / (32 * (bridgeDegree18 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth18 * b) / bridgeDegree18) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree18) / 25) - entry18Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree18) / 12) - entry18Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth18 : Q) > (bridgeHeight18 : Q) := by decide +kernel

theorem entry18Radius :
    (entryWidth18 : Q) < ((3 * bridgeHeight18) : Q) ∧
    (((8 * bridgeHeight18) * b) : Q) > ((2 * entry18Point) : Q) := by decide +kernel

def cleanup18Point : Q := ((((bridgeDegree18 * cleanWidth18) / 3) + bridgeLoss18) / 1)
def cleanup18Joint : Q := (cleanup18Point + (bridgeLoss18 / bridgeParent17))
def cleanup18Raw : Q := (pad + cleanup18Joint)
theorem cleanup18RawPrice :
    (cleanup18Raw : Q) < (cap : Q) ∧
    ((cap - cleanup18Raw) : Q) = ((17299298127012782974490789919248663973477775887164214400376662821515691284460275688222430244621043647 / 6120708819491920433327661492643201129988464547073853380827064667290733863130941000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup18Guards :
    ((((((2 * cleanWidth18) - bridgeHeight18) * b) - cleanup18Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth18) - bridgeHeight18) * b) - (bridgeLoss18 / bridgeParent17)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth18 * b) * (bridgeDegree18 ^ 2)))) - 33) / (32 * (bridgeDegree18 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth18 * b) / bridgeDegree18) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree18) / 25) - cleanup18Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree18) / 12) - cleanup18Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth18 : Q) > (1 : Q) := by decide +kernel

theorem cleanup18Radius :
    (cleanWidth18 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup18Point) : Q) := by decide +kernel

def bridgeDegree19 : Q := ((((11 / 5) + (1 / bridgeParent18)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss19 : Q := (1 / ((3 * bridgeDegree19) * b))
def cleanWidth19 : Q := (((3 * (j - (bridgeLoss19 * (1 + (1 / bridgeParent18))))) / bridgeDegree19) - xi)
def bridgeHeight19 : Q := (cleanWidth19 - (1 / (10 ^ 22)))
def entryWidth19 : Q := (((3 * (((j - (bridgeLoss19 / bridgeParent18)) * bridgeHeight19) - bridgeLoss19)) / bridgeDegree19) - xi)
def bridgeParent19 : Q := (1459028272459990068662968240413 / 250000000000000000000000000000)
theorem bridgeStep19 :
    (bridgeParent19 : Q) = ((min v ((down ((entryWidth19 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder19 :
    (1 : Q) < (bridgeHeight19 : Q) ∧
    (bridgeHeight19 : Q) < (bridgeParent18 : Q) ∧
    (bridgeParent18 : Q) < (bridgeParent19 : Q) ∧
    (bridgeParent19 : Q) < (entryWidth19 : Q) ∧
    (cleanWidth19 : Q) > (bridgeHeight19 : Q) ∧
    (b : Q) > ((bridgeLoss19 / bridgeParent18) : Q) ∧
    (((15 * (bridgeDegree19 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry19Point : Q := ((((bridgeDegree19 * entryWidth19) / 3) + bridgeLoss19) / bridgeHeight19)
def entry19Joint : Q := (entry19Point + (bridgeLoss19 / bridgeParent18))
def entry19Raw : Q := (pad + entry19Joint)
theorem entry19RawPrice :
    (entry19Raw : Q) < (cap : Q) ∧
    ((cap - entry19Raw) : Q) = ((1533954227309832608721227390440518453763693458447513074534216756882553117279297056130448137397810564537625524395659388642571767812784088612045555041688770155015445836366441233875324402983064629916777705024223184693082873278107697427235889464457823565107064621453107398380961505176885497639948722149987 / 1099510355471813674086824826230071627930612561133512070339185010411221594695037651639665417206076129716683703127196195471102728913776576119953183399565134758996558101292342115520374807071153140029573681045548632783297191888182460396784037044588015720302285803210985948080311693082367785778816921690504290000000000000000000000) : Q) := by decide +kernel

theorem entry19Guards :
    ((((((2 * entryWidth19) - (bridgeParent19 + bridgeHeight19)) * b) - entry19Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth19) - (bridgeParent19 + bridgeHeight19)) * b) - (bridgeLoss19 / bridgeParent18)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth19 * b) * (bridgeDegree19 ^ 2)))) - 33) / (32 * (bridgeDegree19 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth19 * b) / bridgeDegree19) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree19) / 25) - entry19Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree19) / 12) - entry19Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth19 : Q) > (bridgeHeight19 : Q) := by decide +kernel

theorem entry19Radius :
    (entryWidth19 : Q) < ((3 * bridgeHeight19) : Q) ∧
    (((8 * bridgeHeight19) * b) : Q) > ((2 * entry19Point) : Q) := by decide +kernel

def cleanup19Point : Q := ((((bridgeDegree19 * cleanWidth19) / 3) + bridgeLoss19) / 1)
def cleanup19Joint : Q := (cleanup19Point + (bridgeLoss19 / bridgeParent18))
def cleanup19Raw : Q := (pad + cleanup19Joint)
theorem cleanup19RawPrice :
    (cleanup19Raw : Q) < (cap : Q) ∧
    ((cap - cleanup19Raw) : Q) = ((11532871865120370409869531329804519389737896123157036298472643280468032948798279917063809067221014683 / 4080475005058169213688369471108895417929841404098846394839751191427201663044049000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup19Guards :
    ((((((2 * cleanWidth19) - bridgeHeight19) * b) - cleanup19Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth19) - bridgeHeight19) * b) - (bridgeLoss19 / bridgeParent18)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth19 * b) * (bridgeDegree19 ^ 2)))) - 33) / (32 * (bridgeDegree19 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth19 * b) / bridgeDegree19) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree19) / 25) - cleanup19Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree19) / 12) - cleanup19Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth19 : Q) > (1 : Q) := by decide +kernel

theorem cleanup19Radius :
    (cleanWidth19 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup19Point) : Q) := by decide +kernel

def bridgeDegree20 : Q := ((((11 / 5) + (1 / bridgeParent19)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss20 : Q := (1 / ((3 * bridgeDegree20) * b))
def cleanWidth20 : Q := (((3 * (j - (bridgeLoss20 * (1 + (1 / bridgeParent19))))) / bridgeDegree20) - xi)
def bridgeHeight20 : Q := (cleanWidth20 - (1 / (10 ^ 22)))
def entryWidth20 : Q := (((3 * (((j - (bridgeLoss20 / bridgeParent19)) * bridgeHeight20) - bridgeLoss20)) / bridgeDegree20) - xi)
def bridgeParent20 : Q := (1167222694946949794410856600427 / 200000000000000000000000000000)
theorem bridgeStep20 :
    (bridgeParent20 : Q) = ((min v ((down ((entryWidth20 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder20 :
    (1 : Q) < (bridgeHeight20 : Q) ∧
    (bridgeHeight20 : Q) < (bridgeParent19 : Q) ∧
    (bridgeParent19 : Q) < (bridgeParent20 : Q) ∧
    (bridgeParent20 : Q) < (entryWidth20 : Q) ∧
    (cleanWidth20 : Q) > (bridgeHeight20 : Q) ∧
    (b : Q) > ((bridgeLoss20 / bridgeParent19) : Q) ∧
    (((15 * (bridgeDegree20 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry20Point : Q := ((((bridgeDegree20 * entryWidth20) / 3) + bridgeLoss20) / bridgeHeight20)
def entry20Joint : Q := (entry20Point + (bridgeLoss20 / bridgeParent19))
def entry20Raw : Q := (pad + entry20Joint)
theorem entry20RawPrice :
    (entry20Raw : Q) < (cap : Q) ∧
    ((cap - entry20Raw) : Q) = ((647137298696008399658731536871111075658203275434913436873320406206189766810227392065808662450643743792499114457058575400300556580966691427588256240133138217013443616442038160829026157533091544639321645782176867280421547844321985839554793234239648059575997943655158312599147041188059914469605794901311 / 463856208619415952148069700523611466855749008170251767039511297507169656840849350492155757622246810064846929750250714895482404164754479826923289293919694018092635238624097417619498382809434107591392783192174284189782365505823387003240533146601448367891211247410993154575944890357160228225030087682567370000000000000000000000) : Q) := by decide +kernel

theorem entry20Guards :
    ((((((2 * entryWidth20) - (bridgeParent20 + bridgeHeight20)) * b) - entry20Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth20) - (bridgeParent20 + bridgeHeight20)) * b) - (bridgeLoss20 / bridgeParent19)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth20 * b) * (bridgeDegree20 ^ 2)))) - 33) / (32 * (bridgeDegree20 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth20 * b) / bridgeDegree20) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree20) / 25) - entry20Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree20) / 12) - entry20Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth20 : Q) > (bridgeHeight20 : Q) := by decide +kernel

theorem entry20Radius :
    (entryWidth20 : Q) < ((3 * bridgeHeight20) : Q) ∧
    (((8 * bridgeHeight20) * b) : Q) > ((2 * entry20Point) : Q) := by decide +kernel

def cleanup20Point : Q := ((((bridgeDegree20 * cleanWidth20) / 3) + bridgeLoss20) / 1)
def cleanup20Joint : Q := (cleanup20Point + (bridgeLoss20 / bridgeParent19))
def cleanup20Raw : Q := (pad + cleanup20Joint)
theorem cleanup20RawPrice :
    (cleanup20Raw : Q) < (cap : Q) ∧
    ((cap - cleanup20Raw) : Q) = ((8649655498529945377647345441226122026210408724103692860681118010307427027569914555311794016006375871 / 3060356863866078631226172311078582043354030922281082709743665935382048019127613000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup20Guards :
    ((((((2 * cleanWidth20) - bridgeHeight20) * b) - cleanup20Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth20) - bridgeHeight20) * b) - (bridgeLoss20 / bridgeParent19)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth20 * b) * (bridgeDegree20 ^ 2)))) - 33) / (32 * (bridgeDegree20 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth20 * b) / bridgeDegree20) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree20) / 25) - cleanup20Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree20) / 12) - cleanup20Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth20 : Q) > (1 : Q) := by decide +kernel

theorem cleanup20Radius :
    (cleanWidth20 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup20Point) : Q) := by decide +kernel

def bridgeDegree21 : Q := ((((11 / 5) + (1 / bridgeParent20)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss21 : Q := (1 / ((3 * bridgeDegree21) * b))
def cleanWidth21 : Q := (((3 * (j - (bridgeLoss21 * (1 + (1 / bridgeParent20))))) / bridgeDegree21) - xi)
def bridgeHeight21 : Q := (cleanWidth21 - (1 / (10 ^ 22)))
def entryWidth21 : Q := (((3 * (((j - (bridgeLoss21 / bridgeParent20)) * bridgeHeight21) - bridgeLoss21)) / bridgeDegree21) - xi)
def bridgeParent21 : Q := (364757100129416749577263270497 / 62500000000000000000000000000)
theorem bridgeStep21 :
    (bridgeParent21 : Q) = ((min v ((down ((entryWidth21 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder21 :
    (1 : Q) < (bridgeHeight21 : Q) ∧
    (bridgeHeight21 : Q) < (bridgeParent20 : Q) ∧
    (bridgeParent20 : Q) < (bridgeParent21 : Q) ∧
    (bridgeParent21 : Q) < (entryWidth21 : Q) ∧
    (cleanWidth21 : Q) > (bridgeHeight21 : Q) ∧
    (b : Q) > ((bridgeLoss21 / bridgeParent20) : Q) ∧
    (((15 * (bridgeDegree21 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry21Point : Q := ((((bridgeDegree21 * entryWidth21) / 3) + bridgeLoss21) / bridgeHeight21)
def entry21Joint : Q := (entry21Point + (bridgeLoss21 / bridgeParent20))
def entry21Raw : Q := (pad + entry21Joint)
theorem entry21RawPrice :
    (entry21Raw : Q) < (cap : Q) ∧
    ((cap - entry21Raw) : Q) = ((331334357750560519962988826595860920756793822233185090145924985422006309575637952981470051904511810453920124941830434231438748434294550725197048047764663598309928779751216128890242418887125347625700765919735665892763228702431135603173712683340309807954200209566313307175056538766258072391454631665929 / 237494425801789082185206141446686935797222763580559208083505349753256853149778712371667266271771923909808699256410778773766821823729290469070214430865525618005746017912799475405670849652693955992484004252927409735194160080327787856900171494519934704800484810895771751998234172922714836110819971550243430000000000000000000000) : Q) := by decide +kernel

theorem entry21Guards :
    ((((((2 * entryWidth21) - (bridgeParent21 + bridgeHeight21)) * b) - entry21Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth21) - (bridgeParent21 + bridgeHeight21)) * b) - (bridgeLoss21 / bridgeParent20)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth21 * b) * (bridgeDegree21 ^ 2)))) - 33) / (32 * (bridgeDegree21 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth21 * b) / bridgeDegree21) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree21) / 25) - entry21Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree21) / 12) - entry21Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth21 : Q) > (bridgeHeight21 : Q) := by decide +kernel

theorem entry21Radius :
    (entryWidth21 : Q) < ((3 * bridgeHeight21) : Q) ∧
    (((8 * bridgeHeight21) * b) : Q) > ((2 * entry21Point) : Q) := by decide +kernel

def cleanup21Point : Q := ((((bridgeDegree21 * cleanWidth21) / 3) + bridgeLoss21) / 1)
def cleanup21Joint : Q := (cleanup21Point + (bridgeLoss21 / bridgeParent20))
def cleanup21Raw : Q := (pad + cleanup21Joint)
theorem cleanup21RawPrice :
    (cleanup21Raw : Q) < (cap : Q) ∧
    ((cap - cleanup21Raw) : Q) = ((6919724822208223869260527397566019534758037571918897642994816392510176209866941767912200028264336409 / 2448285652558604274112715756692928984449177530528629600825303736600084793009227000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup21Guards :
    ((((((2 * cleanWidth21) - bridgeHeight21) * b) - cleanup21Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth21) - bridgeHeight21) * b) - (bridgeLoss21 / bridgeParent20)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth21 * b) * (bridgeDegree21 ^ 2)))) - 33) / (32 * (bridgeDegree21 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth21 * b) / bridgeDegree21) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree21) / 25) - cleanup21Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree21) / 12) - cleanup21Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth21 : Q) > (1 : Q) := by decide +kernel

theorem cleanup21Radius :
    (cleanWidth21 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup21Point) : Q) := by decide +kernel

def bridgeDegree22 : Q := ((((11 / 5) + (1 / bridgeParent21)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss22 : Q := (1 / ((3 * bridgeDegree22) * b))
def cleanWidth22 : Q := (((3 * (j - (bridgeLoss22 * (1 + (1 / bridgeParent21))))) / bridgeDegree22) - xi)
def bridgeHeight22 : Q := (cleanWidth22 - (1 / (10 ^ 22)))
def entryWidth22 : Q := (((3 * (((j - (bridgeLoss22 / bridgeParent21)) * bridgeHeight22) - bridgeLoss22)) / bridgeDegree22) - xi)
def bridgeParent22 : Q := (2918056822098798086100845474327 / 500000000000000000000000000000)
theorem bridgeStep22 :
    (bridgeParent22 : Q) = ((min v ((down ((entryWidth22 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder22 :
    (1 : Q) < (bridgeHeight22 : Q) ∧
    (bridgeHeight22 : Q) < (bridgeParent21 : Q) ∧
    (bridgeParent21 : Q) < (bridgeParent22 : Q) ∧
    (bridgeParent22 : Q) < (entryWidth22 : Q) ∧
    (cleanWidth22 : Q) > (bridgeHeight22 : Q) ∧
    (b : Q) > ((bridgeLoss22 / bridgeParent21) : Q) ∧
    (((15 * (bridgeDegree22 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry22Point : Q := ((((bridgeDegree22 * entryWidth22) / 3) + bridgeLoss22) / bridgeHeight22)
def entry22Joint : Q := (entry22Point + (bridgeLoss22 / bridgeParent21))
def entry22Raw : Q := (pad + entry22Joint)
theorem entry22RawPrice :
    (entry22Raw : Q) < (cap : Q) ∧
    ((cap - entry22Raw) : Q) = ((10111522762183669892639068942144590209588023095676519754405756378725335317318168943239028584032953799625350457177261748818951195839285091345185527606139196922022554030495800403103554764111591732944545938314794522453574948249564482608194102926925922641362561166934364663038783565850514316519345857299 / 7247755168066054684380655598812098191721319599299931847548067146116288749981716212070769378136773566314636953468674572245626253219017169625182189602501722450239950487436853175954214822226415730305632403097558699141923280847366327018936326142841000298043611848238030115051093376249330275548615867091330000000000000000000000) : Q) := by decide +kernel

theorem entry22Guards :
    ((((((2 * entryWidth22) - (bridgeParent22 + bridgeHeight22)) * b) - entry22Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth22) - (bridgeParent22 + bridgeHeight22)) * b) - (bridgeLoss22 / bridgeParent21)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth22 * b) * (bridgeDegree22 ^ 2)))) - 33) / (32 * (bridgeDegree22 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth22 * b) / bridgeDegree22) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree22) / 25) - entry22Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree22) / 12) - entry22Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth22 : Q) > (bridgeHeight22 : Q) := by decide +kernel

theorem entry22Radius :
    (entryWidth22 : Q) < ((3 * bridgeHeight22) : Q) ∧
    (((8 * bridgeHeight22) * b) : Q) > ((2 * entry22Point) : Q) := by decide +kernel

def cleanup22Point : Q := ((((bridgeDegree22 * cleanWidth22) / 3) + bridgeLoss22) / 1)
def cleanup22Joint : Q := (cleanup22Point + (bridgeLoss22 / bridgeParent21))
def cleanup22Raw : Q := (pad + cleanup22Joint)
theorem cleanup22RawPrice :
    (cleanup22Raw : Q) < (cap : Q) ∧
    ((cap - cleanup22Raw) : Q) = ((2162414050711792122675203017494539250923185996332765754998098500299837543447490250995372440118429099 / 765089283117752769557988998297264994295500899512630342470752986117320355287297000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup22Guards :
    ((((((2 * cleanWidth22) - bridgeHeight22) * b) - cleanup22Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth22) - bridgeHeight22) * b) - (bridgeLoss22 / bridgeParent21)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth22 * b) * (bridgeDegree22 ^ 2)))) - 33) / (32 * (bridgeDegree22 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth22 * b) / bridgeDegree22) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree22) / 25) - cleanup22Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree22) / 12) - cleanup22Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth22 : Q) > (1 : Q) := by decide +kernel

theorem cleanup22Radius :
    (cleanWidth22 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup22Point) : Q) := by decide +kernel

def bridgeDegree23 : Q := ((((11 / 5) + (1 / bridgeParent22)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss23 : Q := (1 / ((3 * bridgeDegree23) * b))
def cleanWidth23 : Q := (((3 * (j - (bridgeLoss23 * (1 + (1 / bridgeParent22))))) / bridgeDegree23) - xi)
def bridgeHeight23 : Q := (cleanWidth23 - (1 / (10 ^ 22)))
def entryWidth23 : Q := (((3 * (((j - (bridgeLoss23 / bridgeParent22)) * bridgeHeight23) - bridgeLoss23)) / bridgeDegree23) - xi)
def bridgeParent23 : Q := (5836113658134575224817235110217 / 1000000000000000000000000000000)
theorem bridgeStep23 :
    (bridgeParent23 : Q) = ((min v ((down ((entryWidth23 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder23 :
    (1 : Q) < (bridgeHeight23 : Q) ∧
    (bridgeHeight23 : Q) < (bridgeParent22 : Q) ∧
    (bridgeParent22 : Q) < (bridgeParent23 : Q) ∧
    (bridgeParent23 : Q) < (entryWidth23 : Q) ∧
    (cleanWidth23 : Q) > (bridgeHeight23 : Q) ∧
    (b : Q) > ((bridgeLoss23 / bridgeParent22) : Q) ∧
    (((15 * (bridgeDegree23 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry23Point : Q := ((((bridgeDegree23 * entryWidth23) / 3) + bridgeLoss23) / bridgeHeight23)
def entry23Joint : Q := (entry23Point + (bridgeLoss23 / bridgeParent22))
def entry23Raw : Q := (pad + entry23Joint)
theorem entry23RawPrice :
    (entry23Raw : Q) < (cap : Q) ∧
    ((cap - entry23Raw) : Q) = ((5177099758247160194953764679912148466510161359173093253504033460031949841389143336817216519216350840771777739904684339084111379511920016302391132278005152386135648236880865765261298396559263173962634295862002793812753961680059140169072553668788755332071663587118274531203400737754658577128056797321829 / 3710850726408128850697777575668889963972868344597767362700159478345582817482227090035101964953135126276675436704309571703720435880758204929398521053763660248377694567360962650158904862750912993738645111542808631475378234157447891564835103148461183966747538623616034424767958499074542669547741256883796430000000000000000000000) : Q) := by decide +kernel

theorem entry23Guards :
    ((((((2 * entryWidth23) - (bridgeParent23 + bridgeHeight23)) * b) - entry23Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth23) - (bridgeParent23 + bridgeHeight23)) * b) - (bridgeLoss23 / bridgeParent22)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth23 * b) * (bridgeDegree23 ^ 2)))) - 33) / (32 * (bridgeDegree23 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth23 * b) / bridgeDegree23) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree23) / 25) - entry23Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree23) / 12) - entry23Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth23 : Q) > (bridgeHeight23 : Q) := by decide +kernel

theorem entry23Radius :
    (entryWidth23 : Q) < ((3 * bridgeHeight23) : Q) ∧
    (((8 * bridgeHeight23) * b) : Q) > ((2 * entry23Point) : Q) := by decide +kernel

def cleanup23Point : Q := ((((bridgeDegree23 * cleanWidth23) / 3) + bridgeLoss23) / 1)
def cleanup23Joint : Q := (cleanup23Point + (bridgeLoss23 / bridgeParent22))
def cleanup23Raw : Q := (pad + cleanup23Joint)
theorem cleanup23RawPrice :
    (cleanup23Raw : Q) < (cap : Q) ∧
    ((cap - cleanup23Raw) : Q) = ((17299312521543389473556690346901541096211157694608274281270163223350042068444398719853652898749347709 / 6120714309123288633473083824822843810489670050126205333196159560958696248043127000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup23Guards :
    ((((((2 * cleanWidth23) - bridgeHeight23) * b) - cleanup23Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth23) - bridgeHeight23) * b) - (bridgeLoss23 / bridgeParent22)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth23 * b) * (bridgeDegree23 ^ 2)))) - 33) / (32 * (bridgeDegree23 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth23 * b) / bridgeDegree23) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree23) / 25) - cleanup23Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree23) / 12) - cleanup23Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth23 : Q) > (1 : Q) := by decide +kernel

theorem cleanup23Radius :
    (cleanWidth23 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup23Point) : Q) := by decide +kernel

def bridgeDegree24 : Q := ((((11 / 5) + (1 / bridgeParent23)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss24 : Q := (1 / ((3 * bridgeDegree24) * b))
def cleanWidth24 : Q := (((3 * (j - (bridgeLoss24 * (1 + (1 / bridgeParent23))))) / bridgeDegree24) - xi)
def bridgeHeight24 : Q := (cleanWidth24 - (1 / (10 ^ 22)))
def entryWidth24 : Q := (((3 * (((j - (bridgeLoss24 / bridgeParent23)) * bridgeHeight24) - bridgeLoss24)) / bridgeDegree24) - xi)
def bridgeParent24 : Q := (729514207843173514760250729261 / 125000000000000000000000000000)
theorem bridgeStep24 :
    (bridgeParent24 : Q) = ((min v ((down ((entryWidth24 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder24 :
    (1 : Q) < (bridgeHeight24 : Q) ∧
    (bridgeHeight24 : Q) < (bridgeParent23 : Q) ∧
    (bridgeParent23 : Q) < (bridgeParent24 : Q) ∧
    (bridgeParent24 : Q) < (entryWidth24 : Q) ∧
    (cleanWidth24 : Q) > (bridgeHeight24 : Q) ∧
    (b : Q) > ((bridgeLoss24 / bridgeParent23) : Q) ∧
    (((15 * (bridgeDegree24 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry24Point : Q := ((((bridgeDegree24 * entryWidth24) / 3) + bridgeLoss24) / bridgeHeight24)
def entry24Joint : Q := (entry24Point + (bridgeLoss24 / bridgeParent23))
def entry24Raw : Q := (pad + entry24Joint)
theorem entry24RawPrice :
    (entry24Raw : Q) < (cap : Q) ∧
    ((cap - entry24Raw) : Q) = ((41416798341254500984593457808044745955245586775597013705648926800459046753322387721349603132374882998696842260531207275887677738502194364472488792119662967787505542815985031849040670732573595582711266367087095160002746177748725160506074677963719649854722962447279855039901649669866294958793645294132219 / 29686806023946491590740028684581174438491449370709442754599109535901209669625709489224586997350889113187168056259319759565380485838740579370375462029495984094980968093398159072524279248539233586598094615094364668929781976996923182417282710324172505166336952605472082466262411713955502663598097052936367730000000000000000000000) : Q) := by decide +kernel

theorem entry24Guards :
    ((((((2 * entryWidth24) - (bridgeParent24 + bridgeHeight24)) * b) - entry24Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth24) - (bridgeParent24 + bridgeHeight24)) * b) - (bridgeLoss24 / bridgeParent23)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth24 * b) * (bridgeDegree24 ^ 2)))) - 33) / (32 * (bridgeDegree24 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth24 * b) / bridgeDegree24) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree24) / 25) - entry24Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree24) / 12) - entry24Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth24 : Q) > (bridgeHeight24 : Q) := by decide +kernel

theorem entry24Radius :
    (entryWidth24 : Q) < ((3 * bridgeHeight24) : Q) ∧
    (((8 * bridgeHeight24) * b) : Q) > ((2 * entry24Point) : Q) := by decide +kernel

def cleanup24Point : Q := ((((bridgeDegree24 * cleanWidth24) / 3) + bridgeLoss24) / 1)
def cleanup24Joint : Q := (cleanup24Point + (bridgeLoss24 / bridgeParent23))
def cleanup24Raw : Q := (pad + cleanup24Joint)
theorem cleanup24RawPrice :
    (cleanup24Raw : Q) < (cap : Q) ∧
    ((cap - cleanup24Raw) : Q) = ((34598625119740163736498873582409326607092068212324186489974907459580773828744237124771733873330898339 / 12241428647479821276204636972559469924722378742321486232711374315201619992695017000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup24Guards :
    ((((((2 * cleanWidth24) - bridgeHeight24) * b) - cleanup24Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth24) - bridgeHeight24) * b) - (bridgeLoss24 / bridgeParent23)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth24 * b) * (bridgeDegree24 ^ 2)))) - 33) / (32 * (bridgeDegree24 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth24 * b) / bridgeDegree24) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree24) / 25) - cleanup24Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree24) / 12) - cleanup24Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth24 : Q) > (1 : Q) := by decide +kernel

theorem cleanup24Radius :
    (cleanWidth24 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup24Point) : Q) := by decide +kernel

def bridgeDegree25 : Q := ((((11 / 5) + (1 / bridgeParent24)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss25 : Q := (1 / ((3 * bridgeDegree25) * b))
def cleanWidth25 : Q := (((3 * (j - (bridgeLoss25 * (1 + (1 / bridgeParent24))))) / bridgeDegree25) - xi)
def bridgeHeight25 : Q := (cleanWidth25 - (1 / (10 ^ 22)))
def entryWidth25 : Q := (((3 * (((j - (bridgeLoss25 / bridgeParent24)) * bridgeHeight25) - bridgeLoss25)) / bridgeDegree25) - xi)
def bridgeParent25 : Q := (2918056832135398638049597396671 / 500000000000000000000000000000)
theorem bridgeStep25 :
    (bridgeParent25 : Q) = ((min v ((down ((entryWidth25 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder25 :
    (1 : Q) < (bridgeHeight25 : Q) ∧
    (bridgeHeight25 : Q) < (bridgeParent24 : Q) ∧
    (bridgeParent24 : Q) < (bridgeParent25 : Q) ∧
    (bridgeParent25 : Q) < (entryWidth25 : Q) ∧
    (cleanWidth25 : Q) > (bridgeHeight25 : Q) ∧
    (b : Q) > ((bridgeLoss25 / bridgeParent24) : Q) ∧
    (((15 * (bridgeDegree25 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry25Point : Q := ((((bridgeDegree25 * entryWidth25) / 3) + bridgeLoss25) / bridgeHeight25)
def entry25Joint : Q := (entry25Point + (bridgeLoss25 / bridgeParent24))
def entry25Raw : Q := (pad + entry25Joint)
theorem entry25RawPrice :
    (entry25Raw : Q) < (cap : Q) ∧
    ((cap - entry25Raw) : Q) = ((80892184438135342888739725261476920079149195900851378968121720656994269559527945296760019951637111825295516310305550015315188110864812163119140246480618776652110597405310617198830892299310867591387637135775218187178121852056806041476551946731305569064425778085777811927872728970708092906650691649103 / 57982043152946371375461340757987902810024467764265522092035330590353694392260332782878755000166167975520708210304985723370224929499380140312779118472037654963169721806525718833454272515977092450553744919370096840392083260835866847177424018726111043756578836463981960196066461000726329340805271755796010000000000000000000000) : Q) := by decide +kernel

theorem entry25Guards :
    ((((((2 * entryWidth25) - (bridgeParent25 + bridgeHeight25)) * b) - entry25Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth25) - (bridgeParent25 + bridgeHeight25)) * b) - (bridgeLoss25 / bridgeParent24)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth25 * b) * (bridgeDegree25 ^ 2)))) - 33) / (32 * (bridgeDegree25 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth25 * b) / bridgeDegree25) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree25) / 25) - entry25Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree25) / 12) - entry25Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth25 : Q) > (bridgeHeight25 : Q) := by decide +kernel

theorem entry25Radius :
    (entryWidth25 : Q) < ((3 * bridgeHeight25) : Q) ∧
    (((8 * bridgeHeight25) * b) : Q) > ((2 * entry25Point) : Q) := by decide +kernel

def cleanup25Point : Q := ((((bridgeDegree25 * cleanWidth25) / 3) + bridgeLoss25) / 1)
def cleanup25Joint : Q := (cleanup25Point + (bridgeLoss25 / bridgeParent24))
def cleanup25Raw : Q := (pad + cleanup25Joint)
theorem cleanup25RawPrice :
    (cleanup25Raw : Q) < (cap : Q) ∧
    ((cap - cleanup25Raw) : Q) = ((4324828143137454331181889070462881297655237908805558144232675304150311519069243349925865815591755887 / 1530178582143892965713726416674432698025912450934557207730049777597446775267661000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup25Guards :
    ((((((2 * cleanWidth25) - bridgeHeight25) * b) - cleanup25Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth25) - bridgeHeight25) * b) - (bridgeLoss25 / bridgeParent24)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth25 * b) * (bridgeDegree25 ^ 2)))) - 33) / (32 * (bridgeDegree25 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth25 * b) / bridgeDegree25) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree25) / 25) - cleanup25Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree25) / 12) - cleanup25Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth25 : Q) > (1 : Q) := by decide +kernel

theorem cleanup25Radius :
    (cleanWidth25 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup25Point) : Q) := by decide +kernel

def bridgeDegree26 : Q := ((((11 / 5) + (1 / bridgeParent25)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss26 : Q := (1 / ((3 * bridgeDegree26) * b))
def cleanWidth26 : Q := (((3 * (j - (bridgeLoss26 * (1 + (1 / bridgeParent25))))) / bridgeDegree26) - xi)
def bridgeHeight26 : Q := (cleanWidth26 - (1 / (10 ^ 22)))
def entryWidth26 : Q := (((3 * (((j - (bridgeLoss26 / bridgeParent25)) * bridgeHeight26) - bridgeLoss26)) / bridgeDegree26) - xi)
def bridgeParent26 : Q := (5836113664775452995436546388843 / 1000000000000000000000000000000)
theorem bridgeStep26 :
    (bridgeParent26 : Q) = ((min v ((down ((entryWidth26 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder26 :
    (1 : Q) < (bridgeHeight26 : Q) ∧
    (bridgeHeight26 : Q) < (bridgeParent25 : Q) ∧
    (bridgeParent25 : Q) < (bridgeParent26 : Q) ∧
    (bridgeParent26 : Q) < (entryWidth26 : Q) ∧
    (cleanWidth26 : Q) > (bridgeHeight26 : Q) ∧
    (b : Q) > ((bridgeLoss26 / bridgeParent25) : Q) ∧
    (((15 * (bridgeDegree26 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry26Point : Q := ((((bridgeDegree26 * entryWidth26) / 3) + bridgeLoss26) / bridgeHeight26)
def entry26Joint : Q := (entry26Point + (bridgeLoss26 / bridgeParent25))
def entry26Raw : Q := (pad + entry26Joint)
theorem entry26RawPrice :
    (entry26Raw : Q) < (cap : Q) ∧
    ((cap - entry26Raw) : Q) = ((5177099807806815208498860668477493899582364041619631680831975817918783723573669924749189569586138914823358318036243040209885537082020464536298218481476316429221446690596435548845541293579482520147680400211346353761834133760974093036436404789051029563262694511984979341656198969901103639428465916161293 / 3710850764698328988247464935923963927552969394698458310321610054144545320701613645391739362986403772007802741655344441411963069417420580665661379793917336319836811104176761425822081225938765514969633736062729024369952702180588235469374976344277676291739306948776219824838122185407495798988606247666773310000000000000000000000) : Q) := by decide +kernel

theorem entry26Guards :
    ((((((2 * entryWidth26) - (bridgeParent26 + bridgeHeight26)) * b) - entry26Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth26) - (bridgeParent26 + bridgeHeight26)) * b) - (bridgeLoss26 / bridgeParent25)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth26 * b) * (bridgeDegree26 ^ 2)))) - 33) / (32 * (bridgeDegree26 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth26 * b) / bridgeDegree26) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree26) / 25) - entry26Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree26) / 12) - entry26Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth26 : Q) > (bridgeHeight26 : Q) := by decide +kernel

theorem entry26Radius :
    (entryWidth26 : Q) < ((3 * bridgeHeight26) : Q) ∧
    (((8 * bridgeHeight26) * b) : Q) > ((2 * entry26Point) : Q) := by decide +kernel

def cleanup26Point : Q := ((((bridgeDegree26 * cleanWidth26) / 3) + bridgeLoss26) / 1)
def cleanup26Joint : Q := (cleanup26Point + (bridgeLoss26 / bridgeParent25))
def cleanup26Raw : Q := (pad + cleanup26Joint)
theorem cleanup26RawPrice :
    (cleanup26Raw : Q) < (cap : Q) ∧
    ((cap - cleanup26Raw) : Q) = ((17299312576744692509274825919800558456091203183011453735602005060511399203759699039638365065996146357 / 6120714330175368273609549034361206806015181534197611279097118915095197988439071000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup26Guards :
    ((((((2 * cleanWidth26) - bridgeHeight26) * b) - cleanup26Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth26) - bridgeHeight26) * b) - (bridgeLoss26 / bridgeParent25)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth26 * b) * (bridgeDegree26 ^ 2)))) - 33) / (32 * (bridgeDegree26 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth26 * b) / bridgeDegree26) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree26) / 25) - cleanup26Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree26) / 12) - cleanup26Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth26 : Q) > (1 : Q) := by decide +kernel

theorem cleanup26Radius :
    (cleanWidth26 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup26Point) : Q) := by decide +kernel

def bridgeDegree27 : Q := ((((11 / 5) + (1 / bridgeParent26)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss27 : Q := (1 / ((3 * bridgeDegree27) * b))
def cleanWidth27 : Q := (((3 * (j - (bridgeLoss27 * (1 + (1 / bridgeParent26))))) / bridgeDegree27) - xi)
def bridgeHeight27 : Q := (cleanWidth27 - (1 / (10 ^ 22)))
def entryWidth27 : Q := (((3 * (((j - (bridgeLoss27 / bridgeParent26)) * bridgeHeight27) - bridgeLoss27)) / bridgeDegree27) - xi)
def bridgeParent27 : Q := (5836113664942409771360959284209 / 1000000000000000000000000000000)
theorem bridgeStep27 :
    (bridgeParent27 : Q) = ((min v ((down ((entryWidth27 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder27 :
    (1 : Q) < (bridgeHeight27 : Q) ∧
    (bridgeHeight27 : Q) < (bridgeParent26 : Q) ∧
    (bridgeParent26 : Q) < (bridgeParent27 : Q) ∧
    (bridgeParent27 : Q) < (entryWidth27 : Q) ∧
    (cleanWidth27 : Q) > (bridgeHeight27 : Q) ∧
    (b : Q) > ((bridgeLoss27 / bridgeParent26) : Q) ∧
    (((15 * (bridgeDegree27 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry27Point : Q := ((((bridgeDegree27 * entryWidth27) / 3) + bridgeLoss27) / bridgeHeight27)
def entry27Joint : Q := (entry27Point + (bridgeLoss27 / bridgeParent26))
def entry27Raw : Q := (pad + entry27Joint)
theorem entry27RawPrice :
    (entry27Raw : Q) < (cap : Q) ∧
    ((cap - entry27Raw) : Q) = ((1533955498978602390814125075069882721917184088807316379510527820740956596756958486845506382154988884364412296161362369103015721306120927041140550442680106449491167546604498119369510387682935973484696641378582940747844634118309386398611209761259803368177695230116271838082984501940464600302852395335083 / 1099511337973621950274544262623459259852864156808858991000027717902346456250637599713339883396916948361705493543236625674471579890533262003424220409056979456566750898122828156695603063931983937138293577195873305077301434745397290149389405444588302484470837383013551720032561365780306681900058709539422610000000000000000000000) : Q) := by decide +kernel

theorem entry27Guards :
    ((((((2 * entryWidth27) - (bridgeParent27 + bridgeHeight27)) * b) - entry27Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth27) - (bridgeParent27 + bridgeHeight27)) * b) - (bridgeLoss27 / bridgeParent26)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth27 * b) * (bridgeDegree27 ^ 2)))) - 33) / (32 * (bridgeDegree27 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth27 * b) / bridgeDegree27) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree27) / 25) - entry27Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree27) / 12) - entry27Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth27 : Q) > (bridgeHeight27 : Q) := by decide +kernel

theorem entry27Radius :
    (entryWidth27 : Q) < ((3 * bridgeHeight27) : Q) ∧
    (((8 * bridgeHeight27) * b) : Q) > ((2 * entry27Point) : Q) := by decide +kernel

def cleanup27Point : Q := ((((bridgeDegree27 * cleanWidth27) / 3) + bridgeLoss27) / 1)
def cleanup27Joint : Q := (cleanup27Point + (bridgeLoss27 / bridgeParent26))
def cleanup27Raw : Q := (pad + cleanup27Joint)
theorem cleanup27RawPrice :
    (cleanup27Raw : Q) < (cap : Q) ∧
    ((cap - cleanup27Raw) : Q) = ((11532875052088330491635028538285656585278324716431911029639005547588357804978231647775344205428674227 / 4080476220469755834974149295733088917016642765073414934694943326032616286022681000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup27Guards :
    ((((((2 * cleanWidth27) - bridgeHeight27) * b) - cleanup27Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth27) - bridgeHeight27) * b) - (bridgeLoss27 / bridgeParent26)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth27 * b) * (bridgeDegree27 ^ 2)))) - 33) / (32 * (bridgeDegree27 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth27 * b) / bridgeDegree27) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree27) / 25) - cleanup27Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree27) / 12) - cleanup27Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth27 : Q) > (1 : Q) := by decide +kernel

theorem cleanup27Radius :
    (cleanWidth27 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup27Point) : Q) := by decide +kernel

def bridgeDegree28 : Q := ((((11 / 5) + (1 / bridgeParent27)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss28 : Q := (1 / ((3 * bridgeDegree28) * b))
def cleanWidth28 : Q := (((3 * (j - (bridgeLoss28 * (1 + (1 / bridgeParent27))))) / bridgeDegree28) - xi)
def bridgeHeight28 : Q := (cleanWidth28 - (1 / (10 ^ 22)))
def entryWidth28 : Q := (((3 * (((j - (bridgeLoss28 / bridgeParent27)) * bridgeHeight28) - bridgeLoss28)) / bridgeDegree28) - xi)
def bridgeParent28 : Q := (364757104062352786613896542523 / 62500000000000000000000000000)
theorem bridgeStep28 :
    (bridgeParent28 : Q) = ((min v ((down ((entryWidth28 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder28 :
    (1 : Q) < (bridgeHeight28 : Q) ∧
    (bridgeHeight28 : Q) < (bridgeParent27 : Q) ∧
    (bridgeParent27 : Q) < (bridgeParent28 : Q) ∧
    (bridgeParent28 : Q) < (entryWidth28 : Q) ∧
    (cleanWidth28 : Q) > (bridgeHeight28 : Q) ∧
    (b : Q) > ((bridgeLoss28 / bridgeParent27) : Q) ∧
    (((15 * (bridgeDegree28 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry28Point : Q := ((((bridgeDegree28 * entryWidth28) / 3) + bridgeLoss28) / bridgeHeight28)
def entry28Joint : Q := (entry28Point + (bridgeLoss28 / bridgeParent27))
def entry28Raw : Q := (pad + entry28Joint)
theorem entry28RawPrice :
    (entry28Raw : Q) < (cap : Q) ∧
    ((cap - entry28Raw) : Q) = ((1533955499100737890292009218624682721842152892147909376312787812471410110181518979912708223038362751936609838813023031559965819722654852969145466315697868974053101592767056520109846213201736609860319891814128335124921980197479282021956622807741079555363297348620129360471216329482636080502935090824601 / 1099511338067984849266879717355552996368996121988958979731019550542370990477978770334092524791181687865690805707785493299966842454016087639063073531748194016877629308221422419023387427582639208088997770942284154143324571359253138639413060863343757912931377362014965852152777469655750093434031420027881670000000000000000000000) : Q) := by decide +kernel

theorem entry28Guards :
    ((((((2 * entryWidth28) - (bridgeParent28 + bridgeHeight28)) * b) - entry28Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth28) - (bridgeParent28 + bridgeHeight28)) * b) - (bridgeLoss28 / bridgeParent27)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth28 * b) * (bridgeDegree28 ^ 2)))) - 33) / (32 * (bridgeDegree28 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth28 * b) / bridgeDegree28) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree28) / 25) - entry28Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree28) / 12) - entry28Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth28 : Q) > (bridgeHeight28 : Q) := by decide +kernel

theorem entry28Radius :
    (entryWidth28 : Q) < ((3 * bridgeHeight28) : Q) ∧
    (((8 * bridgeHeight28) * b) : Q) > ((2 * entry28Point) : Q) := by decide +kernel

def cleanup28Point : Q := ((((bridgeDegree28 * cleanWidth28) / 3) + bridgeLoss28) / 1)
def cleanup28Joint : Q := (cleanup28Point + (bridgeLoss28 / bridgeParent27))
def cleanup28Raw : Q := (pad + cleanup28Joint)
theorem cleanup28RawPrice :
    (cleanup28Raw : Q) < (cap : Q) ∧
    ((cap - cleanup28Raw) : Q) = ((11532875052394417914163118846456695496055435273625055160035234944378827213712430053940793715536368201 / 4080476220586488166305820875165480105704833136481641137290161822381146609104603000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup28Guards :
    ((((((2 * cleanWidth28) - bridgeHeight28) * b) - cleanup28Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth28) - bridgeHeight28) * b) - (bridgeLoss28 / bridgeParent27)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth28 * b) * (bridgeDegree28 ^ 2)))) - 33) / (32 * (bridgeDegree28 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth28 * b) / bridgeDegree28) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree28) / 25) - cleanup28Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree28) / 12) - cleanup28Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth28 : Q) > (1 : Q) := by decide +kernel

theorem cleanup28Radius :
    (cleanWidth28 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup28Point) : Q) := by decide +kernel

def bridgeDegree29 : Q := ((((11 / 5) + (1 / bridgeParent28)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss29 : Q := (1 / ((3 * bridgeDegree29) * b))
def cleanWidth29 : Q := (((3 * (j - (bridgeLoss29 * (1 + (1 / bridgeParent28))))) / bridgeDegree29) - xi)
def bridgeHeight29 : Q := (cleanWidth29 - (1 / (10 ^ 22)))
def entryWidth29 : Q := (((3 * (((j - (bridgeLoss29 / bridgeParent28)) * bridgeHeight29) - bridgeLoss29)) / bridgeDegree29) - xi)
def bridgeParent29 : Q := (5836113665015918086323281522889 / 1000000000000000000000000000000)
theorem bridgeStep29 :
    (bridgeParent29 : Q) = ((min v ((down ((entryWidth29 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder29 :
    (1 : Q) < (bridgeHeight29 : Q) ∧
    (bridgeHeight29 : Q) < (bridgeParent28 : Q) ∧
    (bridgeParent28 : Q) < (bridgeParent29 : Q) ∧
    (bridgeParent29 : Q) < (entryWidth29 : Q) ∧
    (cleanWidth29 : Q) > (bridgeHeight29 : Q) ∧
    (b : Q) > ((bridgeLoss29 / bridgeParent28) : Q) ∧
    (((15 * (bridgeDegree29 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry29Point : Q := ((((bridgeDegree29 * entryWidth29) / 3) + bridgeLoss29) / bridgeHeight29)
def entry29Joint : Q := (entry29Point + (bridgeLoss29 / bridgeParent28))
def entry29Raw : Q := (pad + entry29Joint)
theorem entry29RawPrice :
    (entry29Raw : Q) < (cap : Q) ∧
    ((cap - entry29Raw) : Q) = ((10111523065627660487104866105664012334842614026870842066707749499511463481475616827055548578191126482467678654943464863523683133941710650809383216122251373179672593884467018815634125344563853491397156524169260830806614694669857126853571599090192537518917870389082592892151755638420116427605519650521 / 7247755402509396173898544894683623012084615857923478119080163534529039123445052475722466456643501572825091592867776363550380506611995889498650528724393227922056159447628509958729749312865743436419872684278279804147592276008895048943596317426176509245558272999667741874205846102741361578890178515328070000000000000000000000) : Q) := by decide +kernel

theorem entry29Guards :
    ((((((2 * entryWidth29) - (bridgeParent29 + bridgeHeight29)) * b) - entry29Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth29) - (bridgeParent29 + bridgeHeight29)) * b) - (bridgeLoss29 / bridgeParent28)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth29 * b) * (bridgeDegree29 ^ 2)))) - 33) / (32 * (bridgeDegree29 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth29 * b) / bridgeDegree29) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree29) / 25) - entry29Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree29) / 12) - entry29Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth29 : Q) > (bridgeHeight29 : Q) := by decide +kernel

theorem entry29Radius :
    (entryWidth29 : Q) < ((3 * bridgeHeight29) : Q) ∧
    (((8 * bridgeHeight29) * b) : Q) > ((2 * entry29Point) : Q) := by decide +kernel

def cleanup29Point : Q := ((((bridgeDegree29 * cleanWidth29) / 3) + bridgeLoss29) / 1)
def cleanup29Joint : Q := (cleanup29Point + (bridgeLoss29 / bridgeParent28))
def cleanup29Raw : Q := (pad + cleanup29Joint)
theorem cleanup29RawPrice :
    (cleanup29Raw : Q) < (cap : Q) ∧
    ((cap - cleanup29Raw) : Q) = ((2162414072342940326376686013640289069192253928278665238206377426251482611350382692110537872779871241 / 765089291367207576761784835995714619132278754447834051148076331613618339613723000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup29Guards :
    ((((((2 * cleanWidth29) - bridgeHeight29) * b) - cleanup29Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth29) - bridgeHeight29) * b) - (bridgeLoss29 / bridgeParent28)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth29 * b) * (bridgeDegree29 ^ 2)))) - 33) / (32 * (bridgeDegree29 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth29 * b) / bridgeDegree29) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree29) / 25) - cleanup29Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree29) / 12) - cleanup29Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth29 : Q) > (1 : Q) := by decide +kernel

theorem cleanup29Radius :
    (cleanWidth29 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup29Point) : Q) := by decide +kernel

def bridgeDegree30 : Q := ((((11 / 5) + (1 / bridgeParent29)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss30 : Q := (1 / ((3 * bridgeDegree30) * b))
def cleanWidth30 : Q := (((3 * (j - (bridgeLoss30 * (1 + (1 / bridgeParent29))))) / bridgeDegree30) - xi)
def bridgeHeight30 : Q := (cleanWidth30 - (1 / (10 ^ 22)))
def entryWidth30 : Q := (((3 * (((j - (bridgeLoss30 / bridgeParent29)) * bridgeHeight30) - bridgeLoss30)) / bridgeDegree30) - xi)
def bridgeParent30 : Q := (2918056832510981781843851552951 / 500000000000000000000000000000)
theorem bridgeStep30 :
    (bridgeParent30 : Q) = ((min v ((down ((entryWidth30 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder30 :
    (1 : Q) < (bridgeHeight30 : Q) ∧
    (bridgeHeight30 : Q) < (bridgeParent29 : Q) ∧
    (bridgeParent29 : Q) < (bridgeParent30 : Q) ∧
    (bridgeParent30 : Q) < (entryWidth30 : Q) ∧
    (cleanWidth30 : Q) > (bridgeHeight30 : Q) ∧
    (b : Q) > ((bridgeLoss30 / bridgeParent29) : Q) ∧
    (((15 * (bridgeDegree30 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry30Point : Q := ((((bridgeDegree30 * entryWidth30) / 3) + bridgeLoss30) / bridgeHeight30)
def entry30Joint : Q := (entry30Point + (bridgeLoss30 / bridgeParent29))
def entry30Raw : Q := (pad + entry30Joint)
theorem entry30RawPrice :
    (entry30Raw : Q) < (cap : Q) ∧
    ((cap - entry30Raw) : Q) = ((41416798477171827683784540884077100403871885824948663259711674765272294142743235641058400201869225442044538780122567736754006572567488342565402555209557391302255697661933007089467715689381441824658811646673957072509692634715158725773278723035884567938747245577225815771442597628429270871543997817466747 / 29686806128957344491076138488833606844905275218005274830272614729286879695715996821203913027093700281125822609402722459440814684714016760116567399256763928540246575386887133786631630192555194358821895957543221602018186185985896263983516572348213215886368237036045668512359367177424280612390480720235973490000000000000000000000) : Q) := by decide +kernel

theorem entry30Guards :
    ((((((2 * entryWidth30) - (bridgeParent30 + bridgeHeight30)) * b) - entry30Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth30) - (bridgeParent30 + bridgeHeight30)) * b) - (bridgeLoss30 / bridgeParent29)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth30 * b) * (bridgeDegree30 ^ 2)))) - 33) / (32 * (bridgeDegree30 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth30 * b) / bridgeDegree30) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree30) / 25) - entry30Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree30) / 12) - entry30Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth30 : Q) > (bridgeHeight30 : Q) := by decide +kernel

theorem entry30Radius :
    (entryWidth30 : Q) < ((3 * bridgeHeight30) : Q) ∧
    (((8 * bridgeHeight30) * b) : Q) > ((2 * entry30Point) : Q) := by decide +kernel

def cleanup30Point : Q := ((((bridgeDegree30 * cleanWidth30) / 3) + bridgeLoss30) / 1)
def cleanup30Joint : Q := (cleanup30Point + (bridgeLoss30 / bridgeParent29))
def cleanup30Raw : Q := (pad + cleanup30Joint)
theorem cleanup30RawPrice :
    (cleanup30Raw : Q) < (cap : Q) ∧
    ((cap - cleanup30Raw) : Q) = ((34598625157587549474782128852110137883486623335238726020814014170552231526754741708702498808201648163 / 12241428661913650459870005716178062442042511656694580264225126107496424604944489000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup30Guards :
    ((((((2 * cleanWidth30) - bridgeHeight30) * b) - cleanup30Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth30) - bridgeHeight30) * b) - (bridgeLoss30 / bridgeParent29)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth30 * b) * (bridgeDegree30 ^ 2)))) - 33) / (32 * (bridgeDegree30 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth30 * b) / bridgeDegree30) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree30) / 25) - cleanup30Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree30) / 12) - cleanup30Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth30 : Q) > (1 : Q) := by decide +kernel

theorem cleanup30Radius :
    (cleanWidth30 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup30Point) : Q) := by decide +kernel

def bridgeDegree31 : Q := ((((11 / 5) + (1 / bridgeParent30)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss31 : Q := (1 / ((3 * bridgeDegree31) * b))
def cleanWidth31 : Q := (((3 * (j - (bridgeLoss31 * (1 + (1 / bridgeParent30))))) / bridgeDegree31) - xi)
def bridgeHeight31 : Q := (cleanWidth31 - (1 / (10 ^ 22)))
def entryWidth31 : Q := (((3 * (((j - (bridgeLoss31 / bridgeParent30)) * bridgeHeight31) - bridgeLoss31)) / bridgeDegree31) - xi)
def bridgeParent31 : Q := (5836113665023963607224065315823 / 1000000000000000000000000000000)
theorem bridgeStep31 :
    (bridgeParent31 : Q) = ((min v ((down ((entryWidth31 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder31 :
    (1 : Q) < (bridgeHeight31 : Q) ∧
    (bridgeHeight31 : Q) < (bridgeParent30 : Q) ∧
    (bridgeParent30 : Q) < (bridgeParent31 : Q) ∧
    (bridgeParent31 : Q) < (entryWidth31 : Q) ∧
    (cleanWidth31 : Q) > (bridgeHeight31 : Q) ∧
    (b : Q) > ((bridgeLoss31 / bridgeParent30) : Q) ∧
    (((15 * (bridgeDegree31 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry31Point : Q := ((((bridgeDegree31 * entryWidth31) / 3) + bridgeLoss31) / bridgeHeight31)
def entry31Joint : Q := (entry31Point + (bridgeLoss31 / bridgeParent30))
def entry31Raw : Q := (pad + entry31Joint)
theorem entry31RawPrice :
    (entry31Raw : Q) < (cap : Q) ∧
    ((cap - entry31Raw) : Q) = ((5177099809661404419319863998950390023534865029681482013282163687472807106251299770273089703626772624418034625526535060623045804853026717391289520039815664749838086837693927530321519338134612875376768430306420940745921652851113869340978817222687327339429247562120570740207966143922027602558402588804613 / 3710850766131199980875988520986731412411766987995937928870087977130188494445664786681521565999926261539862149042014446504156139660448426241016971843648563649545364891861514578338368329467932831596000403603551221014908452912889997035154264901896309463117270547764607126185575579606990891155727145694477710000000000000000000000) : Q) := by decide +kernel

theorem entry31Guards :
    ((((((2 * entryWidth31) - (bridgeParent31 + bridgeHeight31)) * b) - entry31Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth31) - (bridgeParent31 + bridgeHeight31)) * b) - (bridgeLoss31 / bridgeParent30)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth31 * b) * (bridgeDegree31 ^ 2)))) - 33) / (32 * (bridgeDegree31 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth31 * b) / bridgeDegree31) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree31) / 25) - entry31Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree31) / 12) - entry31Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth31 : Q) > (bridgeHeight31 : Q) := by decide +kernel

theorem entry31Radius :
    (entryWidth31 : Q) < ((3 * bridgeHeight31) : Q) ∧
    (((8 * bridgeHeight31) * b) : Q) > ((2 * entry31Point) : Q) := by decide +kernel

def cleanup31Point : Q := ((((bridgeDegree31 * cleanWidth31) / 3) + bridgeLoss31) / 1)
def cleanup31Joint : Q := (cleanup31Point + (bridgeLoss31 / bridgeParent30))
def cleanup31Raw : Q := (pad + cleanup31Joint)
theorem cleanup31RawPrice :
    (cleanup31Raw : Q) < (cap : Q) ∧
    ((cap - cleanup31Raw) : Q) = ((17299312578810399800143223779340821055172559610442819003560462642455840109041396688973551869799809117 / 6120714330963165517678831328457010681387927367520327124190066920655609399427351000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup31Guards :
    ((((((2 * cleanWidth31) - bridgeHeight31) * b) - cleanup31Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth31) - bridgeHeight31) * b) - (bridgeLoss31 / bridgeParent30)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth31 * b) * (bridgeDegree31 ^ 2)))) - 33) / (32 * (bridgeDegree31 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth31 * b) / bridgeDegree31) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree31) / 25) - cleanup31Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree31) / 12) - cleanup31Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth31 : Q) > (1 : Q) := by decide +kernel

theorem cleanup31Radius :
    (cleanWidth31 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup31Point) : Q) := by decide +kernel

def bridgeDegree32 : Q := ((((11 / 5) + (1 / bridgeParent31)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss32 : Q := (1 / ((3 * bridgeDegree32) * b))
def cleanWidth32 : Q := (((3 * (j - (bridgeLoss32 * (1 + (1 / bridgeParent31))))) / bridgeDegree32) - xi)
def bridgeHeight32 : Q := (cleanWidth32 - (1 / (10 ^ 22)))
def entryWidth32 : Q := (((3 * (((j - (bridgeLoss32 / bridgeParent31)) * bridgeHeight32) - bridgeLoss32)) / bridgeDegree32) - xi)
def bridgeParent32 : Q := (1167222733004925057533634810451 / 200000000000000000000000000000)
theorem bridgeStep32 :
    (bridgeParent32 : Q) = ((min v ((down ((entryWidth32 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder32 :
    (1 : Q) < (bridgeHeight32 : Q) ∧
    (bridgeHeight32 : Q) < (bridgeParent31 : Q) ∧
    (bridgeParent31 : Q) < (bridgeParent32 : Q) ∧
    (bridgeParent32 : Q) < (entryWidth32 : Q) ∧
    (cleanWidth32 : Q) > (bridgeHeight32 : Q) ∧
    (b : Q) > ((bridgeLoss32 / bridgeParent31) : Q) ∧
    (((15 * (bridgeDegree32 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry32Point : Q := ((((bridgeDegree32 * entryWidth32) / 3) + bridgeLoss32) / bridgeHeight32)
def entry32Joint : Q := (entry32Point + (bridgeLoss32 / bridgeParent31))
def entry32Raw : Q := (pad + entry32Joint)
theorem entry32RawPrice :
    (entry32Raw : Q) < (cap : Q) ∧
    ((cap - entry32Raw) : Q) = ((41416798477330739354942759747289131518017684176303886848026496858866743960850370528691037560689914426458601101257100155363238604870894522595522761252932523374454299538895903426512790447708549467426088381975059859009692703600840946898214298356070207410616143154648766106736929394412234451675210139237821 / 29686806129080120965060930488552358876109085665747129615338922144647803905075621711431540418635775148392076852106137761439326679502720626200269425455355528142994601707026660820954366484030288498813715129953476286237324385007172238454245957196131548163878699591144263829638727435953382630947180654051519070000000000000000000000) : Q) := by decide +kernel

theorem entry32Guards :
    ((((((2 * entryWidth32) - (bridgeParent32 + bridgeHeight32)) * b) - entry32Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth32) - (bridgeParent32 + bridgeHeight32)) * b) - (bridgeLoss32 / bridgeParent31)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth32 * b) * (bridgeDegree32 ^ 2)))) - 33) / (32 * (bridgeDegree32 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth32 * b) / bridgeDegree32) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree32) / 25) - entry32Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree32) / 12) - entry32Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth32 : Q) > (bridgeHeight32 : Q) := by decide +kernel

theorem entry32Radius :
    (entryWidth32 : Q) < ((3 * bridgeHeight32) : Q) ∧
    (((8 * bridgeHeight32) * b) : Q) > ((2 * entry32Point) : Q) := by decide +kernel

def cleanup32Point : Q := ((((bridgeDegree32 * cleanWidth32) / 3) + bridgeLoss32) / 1)
def cleanup32Joint : Q := (cleanup32Point + (bridgeLoss32 / bridgeParent31))
def cleanup32Raw : Q := (pad + cleanup32Joint)
theorem cleanup32RawPrice :
    (cleanup32Raw : Q) < (cap : Q) ∧
    ((cap - cleanup32Raw) : Q) = ((34598625157631799839736439713247143508729482309577816632980091799563019231711935588855884381299302341 / 12241428661930526188446928733449898940275398689057695135806766567653143897907023000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup32Guards :
    ((((((2 * cleanWidth32) - bridgeHeight32) * b) - cleanup32Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth32) - bridgeHeight32) * b) - (bridgeLoss32 / bridgeParent31)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth32 * b) * (bridgeDegree32 ^ 2)))) - 33) / (32 * (bridgeDegree32 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth32 * b) / bridgeDegree32) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree32) / 25) - cleanup32Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree32) / 12) - cleanup32Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth32 : Q) > (1 : Q) := by decide +kernel

theorem cleanup32Radius :
    (cleanWidth32 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup32Point) : Q) := by decide +kernel

def bridgeDegree33 : Q := ((((11 / 5) + (1 / bridgeParent32)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss33 : Q := (1 / ((3 * bridgeDegree33) * b))
def cleanWidth33 : Q := (((3 * (j - (bridgeLoss33 * (1 + (1 / bridgeParent32))))) / bridgeDegree33) - xi)
def bridgeHeight33 : Q := (cleanWidth33 - (1 / (10 ^ 22)))
def entryWidth33 : Q := (((3 * (((j - (bridgeLoss33 / bridgeParent32)) * bridgeHeight33) - bridgeLoss33)) / bridgeDegree33) - xi)
def bridgeParent33 : Q := (2918056832512422096704026074059 / 500000000000000000000000000000)
theorem bridgeStep33 :
    (bridgeParent33 : Q) = ((min v ((down ((entryWidth33 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder33 :
    (1 : Q) < (bridgeHeight33 : Q) ∧
    (bridgeHeight33 : Q) < (bridgeParent32 : Q) ∧
    (bridgeParent32 : Q) < (bridgeParent33 : Q) ∧
    (bridgeParent33 : Q) < (entryWidth33 : Q) ∧
    (cleanWidth33 : Q) > (bridgeHeight33 : Q) ∧
    (b : Q) > ((bridgeLoss33 / bridgeParent32) : Q) ∧
    (((15 * (bridgeDegree33 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry33Point : Q := ((((bridgeDegree33 * entryWidth33) / 3) + bridgeLoss33) / bridgeHeight33)
def entry33Joint : Q := (entry33Point + (bridgeLoss33 / bridgeParent32))
def entry33Raw : Q := (pad + entry33Joint)
theorem entry33RawPrice :
    (entry33Raw : Q) < (cap : Q) ∧
    ((cap - entry33Raw) : Q) = ((12271643993287054394876585602943948988613138819076347130901527773025717785534775606662465653797762270679511534646075164181384747633099246912315424238527504666740943977923220255131793083667227182444515403781201399756369088551668093153812247538286496971732424882185068724624209780609619303117721350819 / 8796090704915620254439422353226821374674707826864372680153622314218040264031643165824258425112464418185180159200591030811195501995570267640042858608020852885978941371327400314240925225825683133083393412488574876825930430439011647782325978625764239804032462901968917457154389955778825629971151954229730000000000000000000000) : Q) := by decide +kernel

theorem entry33Guards :
    ((((((2 * entryWidth33) - (bridgeParent33 + bridgeHeight33)) * b) - entry33Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth33) - (bridgeParent33 + bridgeHeight33)) * b) - (bridgeLoss33 / bridgeParent32)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth33 * b) * (bridgeDegree33 ^ 2)))) - 33) / (32 * (bridgeDegree33 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth33 * b) / bridgeDegree33) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree33) / 25) - entry33Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree33) / 12) - entry33Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth33 : Q) > (bridgeHeight33 : Q) := by decide +kernel

theorem entry33Radius :
    (entryWidth33 : Q) < ((3 * bridgeHeight33) : Q) ∧
    (((8 * bridgeHeight33) * b) : Q) > ((2 * entry33Point) : Q) := by decide +kernel

def cleanup33Point : Q := ((((bridgeDegree33 * cleanWidth33) / 3) + bridgeLoss33) / 1)
def cleanup33Joint : Q := (cleanup33Point + (bridgeLoss33 / bridgeParent32))
def cleanup33Raw : Q := (pad + cleanup33Joint)
theorem cleanup33RawPrice :
    (cleanup33Raw : Q) < (cap : Q) ∧
    ((cap - cleanup33Raw) : Q) = ((2306575010509029272145269184241542931424080324005041781851095230234497653213438653871390755104520539 / 816095244128794272240972015125345553285690703492959640315961614172265313561617000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup33Guards :
    ((((((2 * cleanWidth33) - bridgeHeight33) * b) - cleanup33Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth33) - bridgeHeight33) * b) - (bridgeLoss33 / bridgeParent32)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth33 * b) * (bridgeDegree33 ^ 2)))) - 33) / (32 * (bridgeDegree33 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth33 * b) / bridgeDegree33) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree33) / 25) - cleanup33Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree33) / 12) - cleanup33Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth33 : Q) > (1 : Q) := by decide +kernel

theorem cleanup33Radius :
    (cleanWidth33 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup33Point) : Q) := by decide +kernel

def bridgeDegree34 : Q := ((((11 / 5) + (1 / bridgeParent33)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss34 : Q := (1 / ((3 * bridgeDegree34) * b))
def cleanWidth34 : Q := (((3 * (j - (bridgeLoss34 * (1 + (1 / bridgeParent33))))) / bridgeDegree34) - xi)
def bridgeHeight34 : Q := (cleanWidth34 - (1 / (10 ^ 22)))
def entryWidth34 : Q := (((3 * (((j - (bridgeLoss34 / bridgeParent33)) * bridgeHeight34) - bridgeLoss34)) / bridgeDegree34) - xi)
def bridgeParent34 : Q := (5836113665024916614655163534537 / 1000000000000000000000000000000)
theorem bridgeStep34 :
    (bridgeParent34 : Q) = ((min v ((down ((entryWidth34 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder34 :
    (1 : Q) < (bridgeHeight34 : Q) ∧
    (bridgeHeight34 : Q) < (bridgeParent33 : Q) ∧
    (bridgeParent33 : Q) < (bridgeParent34 : Q) ∧
    (bridgeParent34 : Q) < (entryWidth34 : Q) ∧
    (cleanWidth34 : Q) > (bridgeHeight34 : Q) ∧
    (b : Q) > ((bridgeLoss34 / bridgeParent33) : Q) ∧
    (((15 * (bridgeDegree34 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry34Point : Q := ((((bridgeDegree34 * entryWidth34) / 3) + bridgeLoss34) / bridgeHeight34)
def entry34Joint : Q := (entry34Point + (bridgeLoss34 / bridgeParent33))
def entry34Raw : Q := (pad + entry34Joint)
theorem entry34RawPrice :
    (entry34Raw : Q) < (cap : Q) ∧
    ((cap - entry34Raw) : Q) = ((5177099809668516539350597613873556655685150174878735460234690314810621768469717267192124010337051874341247314520931515883826565183428112546160429577863275439667023837498182482330897794262281370065704680661321351220310500444868196177436606392591808879646380091101264978727271142045422181593567895190377 / 3710850766136694863747497464514049833219896048320685762411427172836648007479355569363666429781545733061401635611289100772032138523271571667408373469767553707884426521804498921559865199254445511806927835307364262262015486968956240147493417316127818025888824288044355227697827789993550680074122594587175590000000000000000000000) : Q) := by decide +kernel

theorem entry34Guards :
    ((((((2 * entryWidth34) - (bridgeParent34 + bridgeHeight34)) * b) - entry34Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth34) - (bridgeParent34 + bridgeHeight34)) * b) - (bridgeLoss34 / bridgeParent33)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth34 * b) * (bridgeDegree34 ^ 2)))) - 33) / (32 * (bridgeDegree34 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth34 * b) / bridgeDegree34) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree34) / 25) - entry34Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree34) / 12) - entry34Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth34 : Q) > (bridgeHeight34 : Q) := by decide +kernel

theorem entry34Radius :
    (entryWidth34 : Q) < ((3 * bridgeHeight34) : Q) ∧
    (((8 * bridgeHeight34) * b) : Q) > ((2 * entry34Point) : Q) := by decide +kernel

def cleanup34Point : Q := ((((bridgeDegree34 * cleanWidth34) / 3) + bridgeLoss34) / 1)
def cleanup34Joint : Q := (cleanup34Point + (bridgeLoss34 / bridgeParent33))
def cleanup34Raw : Q := (pad + cleanup34Joint)
theorem cleanup34RawPrice :
    (cleanup34Raw : Q) < (cap : Q) ∧
    ((cap - cleanup34Raw) : Q) = ((17299312578818321531874183645434822062207527487046268668613216689845414526777390395710333915070314553 / 6120714330966186622582461138806005839650069536243580332171187131001745210943659000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup34Guards :
    ((((((2 * cleanWidth34) - bridgeHeight34) * b) - cleanup34Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth34) - bridgeHeight34) * b) - (bridgeLoss34 / bridgeParent33)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth34 * b) * (bridgeDegree34 ^ 2)))) - 33) / (32 * (bridgeDegree34 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth34 * b) / bridgeDegree34) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree34) / 25) - cleanup34Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree34) / 12) - cleanup34Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth34 : Q) > (1 : Q) := by decide +kernel

theorem cleanup34Radius :
    (cleanWidth34 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup34Point) : Q) := by decide +kernel

def bridgeDegree35 : Q := ((((11 / 5) + (1 / bridgeParent34)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss35 : Q := (1 / ((3 * bridgeDegree35) * b))
def cleanWidth35 : Q := (((3 * (j - (bridgeLoss35 * (1 + (1 / bridgeParent34))))) / bridgeDegree35) - xi)
def bridgeHeight35 : Q := (cleanWidth35 - (1 / (10 ^ 22)))
def entryWidth35 : Q := (((3 * (((j - (bridgeLoss35 / bridgeParent34)) * bridgeHeight35) - bridgeLoss35)) / bridgeDegree35) - xi)
def bridgeParent35 : Q := (5836113665024940573995088056509 / 1000000000000000000000000000000)
theorem bridgeStep35 :
    (bridgeParent35 : Q) = ((min v ((down ((entryWidth35 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder35 :
    (1 : Q) < (bridgeHeight35 : Q) ∧
    (bridgeHeight35 : Q) < (bridgeParent34 : Q) ∧
    (bridgeParent34 : Q) < (bridgeParent35 : Q) ∧
    (bridgeParent35 : Q) < (entryWidth35 : Q) ∧
    (cleanWidth35 : Q) > (bridgeHeight35 : Q) ∧
    (b : Q) > ((bridgeLoss35 / bridgeParent34) : Q) ∧
    (((15 * (bridgeDegree35 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry35Point : Q := ((((bridgeDegree35 * entryWidth35) / 3) + bridgeLoss35) / bridgeHeight35)
def entry35Joint : Q := (entry35Point + (bridgeLoss35 / bridgeParent34))
def entry35Raw : Q := (pad + entry35Joint)
theorem entry35RawPrice :
    (entry35Raw : Q) < (cap : Q) ∧
    ((cap - entry35Raw) : Q) = ((41416798477349562748153693056175610442283070521677224640672819865959153729641021989697408456395903114164247454336882177919255818720647273644860676233258447616551177341472097285550582456201507149723264702868583126893127427684134160703860651559211362778459636827838646546474129800729377494899608057654139 / 29686806129094664074638872859815324930553980071039741497858787391194907763862571304386877027040095920491448841214930424830893734840780335275064515260990953830376234293113005487030533425449143025336651922560055930553170684029299754704349227782051079413862379744778731617882787759769085426683129340974134130000000000000000000000) : Q) := by decide +kernel

theorem entry35Guards :
    ((((((2 * entryWidth35) - (bridgeParent35 + bridgeHeight35)) * b) - entry35Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth35) - (bridgeParent35 + bridgeHeight35)) * b) - (bridgeLoss35 / bridgeParent34)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth35 * b) * (bridgeDegree35 ^ 2)))) - 33) / (32 * (bridgeDegree35 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth35 * b) / bridgeDegree35) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree35) / 25) - entry35Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree35) / 12) - entry35Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth35 : Q) > (bridgeHeight35 : Q) := by decide +kernel

theorem entry35Radius :
    (entryWidth35 : Q) < ((3 * bridgeHeight35) : Q) ∧
    (((8 * bridgeHeight35) * b) : Q) > ((2 * entry35Point) : Q) := by decide +kernel

def cleanup35Point : Q := ((((bridgeDegree35 * cleanWidth35) / 3) + bridgeLoss35) / 1)
def cleanup35Joint : Q := (cleanup35Point + (bridgeLoss35 / bridgeParent34))
def cleanup35Raw : Q := (pad + cleanup35Joint)
theorem cleanup35RawPrice :
    (cleanup35Raw : Q) < (cap : Q) ∧
    ((cap - cleanup35Raw) : Q) = ((34598625157637041380607479916174144175050322494391300232223428910702057026871040756278563109650975779 / 12241428661932525150967483173900696670286732106171080613122268835689328952927337000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup35Guards :
    ((((((2 * cleanWidth35) - bridgeHeight35) * b) - cleanup35Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth35) - bridgeHeight35) * b) - (bridgeLoss35 / bridgeParent34)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth35 * b) * (bridgeDegree35 ^ 2)))) - 33) / (32 * (bridgeDegree35 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth35 * b) / bridgeDegree35) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree35) / 25) - cleanup35Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree35) / 12) - cleanup35Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth35 : Q) > (1 : Q) := by decide +kernel

theorem cleanup35Radius :
    (cleanWidth35 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup35Point) : Q) := by decide +kernel

def bridgeDegree36 : Q := ((((11 / 5) + (1 / bridgeParent35)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss36 : Q := (1 / ((3 * bridgeDegree36) * b))
def cleanWidth36 : Q := (((3 * (j - (bridgeLoss36 * (1 + (1 / bridgeParent35))))) / bridgeDegree36) - xi)
def bridgeHeight36 : Q := (cleanWidth36 - (1 / (10 ^ 22)))
def entryWidth36 : Q := (((3 * (((j - (bridgeLoss36 / bridgeParent35)) * bridgeHeight36) - bridgeLoss36)) / bridgeDegree36) - xi)
def bridgeParent36 : Q := (1459028416256237125133970645393 / 250000000000000000000000000000)
theorem bridgeStep36 :
    (bridgeParent36 : Q) = ((min v ((down ((entryWidth36 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder36 :
    (1 : Q) < (bridgeHeight36 : Q) ∧
    (bridgeHeight36 : Q) < (bridgeParent35 : Q) ∧
    (bridgeParent35 : Q) < (bridgeParent36 : Q) ∧
    (bridgeParent36 : Q) < (entryWidth36 : Q) ∧
    (cleanWidth36 : Q) > (bridgeHeight36 : Q) ∧
    (b : Q) > ((bridgeLoss36 / bridgeParent35) : Q) ∧
    (((15 * (bridgeDegree36 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry36Point : Q := ((((bridgeDegree36 * entryWidth36) / 3) + bridgeLoss36) / bridgeHeight36)
def entry36Joint : Q := (entry36Point + (bridgeLoss36 / bridgeParent35))
def entry36Raw : Q := (pad + entry36Joint)
theorem entry36RawPrice :
    (entry36Raw : Q) < (cap : Q) ∧
    ((cap - entry36Raw) : Q) = ((41416798477350035982739024720619232707797379820215800039470559185900060618733502720162713962098748691439795337353300216960956700560641034796475326161324891024958459838908801863500008153011444506312343232043598379925715060228525988009413422329588977191420064177431731787255137645833819486233017941064927 / 29686806129095029699601037126147749976216823814041473854372511943230995597757872154645549909606650278502635341787708241437587113846270903669014993778381245651262487815241269636936639045611370994832940993411735661723900789508150916775650392663434790482643603992513186738178769794384379569543104079448574090000000000000000000000) : Q) := by decide +kernel

theorem entry36Guards :
    ((((((2 * entryWidth36) - (bridgeParent36 + bridgeHeight36)) * b) - entry36Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth36) - (bridgeParent36 + bridgeHeight36)) * b) - (bridgeLoss36 / bridgeParent35)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth36 * b) * (bridgeDegree36 ^ 2)))) - 33) / (32 * (bridgeDegree36 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth36 * b) / bridgeDegree36) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree36) / 25) - entry36Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree36) / 12) - entry36Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth36 : Q) > (bridgeHeight36 : Q) := by decide +kernel

theorem entry36Radius :
    (entryWidth36 : Q) < ((3 * bridgeHeight36) : Q) ∧
    (((8 * bridgeHeight36) * b) : Q) > ((2 * entry36Point) : Q) := by decide +kernel

def cleanup36Point : Q := ((((bridgeDegree36 * cleanWidth36) / 3) + bridgeLoss36) / 1)
def cleanup36Joint : Q := (cleanup36Point + (bridgeLoss36 / bridgeParent35))
def cleanup36Raw : Q := (pad + cleanup36Joint)
theorem cleanup36RawPrice :
    (cleanup36Raw : Q) < (cap : Q) ∧
    ((cap - cleanup36Raw) : Q) = ((34598625157637173156977064787020144191802140987961560743745011485447517319911261510743473516317068703 / 12241428661932575406422963884682231235034456342551959733784532230420548951206109000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup36Guards :
    ((((((2 * cleanWidth36) - bridgeHeight36) * b) - cleanup36Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth36) - bridgeHeight36) * b) - (bridgeLoss36 / bridgeParent35)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth36 * b) * (bridgeDegree36 ^ 2)))) - 33) / (32 * (bridgeDegree36 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth36 * b) / bridgeDegree36) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree36) / 25) - cleanup36Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree36) / 12) - cleanup36Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth36 : Q) > (1 : Q) := by decide +kernel

theorem cleanup36Radius :
    (cleanWidth36 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup36Point) : Q) := by decide +kernel

def bridgeDegree37 : Q := ((((11 / 5) + (1 / bridgeParent36)) / ((3 * b) * j)) + (1 / (10 ^ 22)))
def bridgeLoss37 : Q := (1 / ((3 * bridgeDegree37) * b))
def cleanWidth37 : Q := (((3 * (j - (bridgeLoss37 * (1 + (1 / bridgeParent36))))) / bridgeDegree37) - xi)
def bridgeHeight37 : Q := (cleanWidth37 - (1 / (10 ^ 22)))
def entryWidth37 : Q := (((3 * (((j - (bridgeLoss37 / bridgeParent36)) * bridgeHeight37) - bridgeLoss37)) / bridgeDegree37) - xi)
def bridgeParent37 : Q := (291805683251247488158017 / 50000000000000000000000)
theorem bridgeStep37 :
    (bridgeParent37 : Q) = ((min v ((down ((entryWidth37 - (1 / (10 ^ 22))) * grid)) / grid)) : Q) := by decide +kernel

theorem bridgeOrder37 :
    (1 : Q) < (bridgeHeight37 : Q) ∧
    (bridgeHeight37 : Q) < (bridgeParent36 : Q) ∧
    (bridgeParent36 : Q) < (bridgeParent37 : Q) ∧
    (bridgeParent37 : Q) < (entryWidth37 : Q) ∧
    (cleanWidth37 : Q) > (bridgeHeight37 : Q) ∧
    (b : Q) > ((bridgeLoss37 / bridgeParent36) : Q) ∧
    (((15 * (bridgeDegree37 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry37Point : Q := ((((bridgeDegree37 * entryWidth37) / 3) + bridgeLoss37) / bridgeHeight37)
def entry37Joint : Q := (entry37Point + (bridgeLoss37 / bridgeParent36))
def entry37Raw : Q := (pad + entry37Joint)
theorem entry37RawPrice :
    (entry37Raw : Q) < (cap : Q) ∧
    ((cap - entry37Raw) : Q) = ((647137476208596758505722776797210209809369467162444644715231798932592384798434695626228290408652458392696591409867304122609275145273095485794441854038804717893734284252560443910259564737791933008494618393433594642043615036777359455886281481834619576224432641239737545444807770759697019755774588644291 / 463856345767111729068931426179356709929972219708136375515669642699494288527979842487535717258031742073398712796947885138316269517197198487090998082721111645469815408874543638770390493587537253794908612828752140212130404032481101636509689871874954011655464801432839169934653741598119983480594385747383970000000000000000000000) : Q) := by decide +kernel

theorem entry37Guards :
    ((((((2 * entryWidth37) - (bridgeParent37 + bridgeHeight37)) * b) - entry37Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth37) - (bridgeParent37 + bridgeHeight37)) * b) - (bridgeLoss37 / bridgeParent36)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth37 * b) * (bridgeDegree37 ^ 2)))) - 33) / (32 * (bridgeDegree37 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth37 * b) / bridgeDegree37) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree37) / 25) - entry37Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree37) / 12) - entry37Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth37 : Q) > (bridgeHeight37 : Q) := by decide +kernel

theorem entry37Radius :
    (entryWidth37 : Q) < ((3 * bridgeHeight37) : Q) ∧
    (((8 * bridgeHeight37) * b) : Q) > ((2 * entry37Point) : Q) := by decide +kernel

def cleanup37Point : Q := ((((bridgeDegree37 * cleanWidth37) / 3) + bridgeLoss37) / 1)
def cleanup37Joint : Q := (cleanup37Point + (bridgeLoss37 / bridgeParent36))
def cleanup37Raw : Q := (pad + cleanup37Joint)
theorem cleanup37RawPrice :
    (cleanup37Raw : Q) < (cap : Q) ∧
    ((cap - cleanup37Raw) : Q) = ((8649656289409304188237858668716661049336048924433794483438788050899245794360385722805879367421881531 / 3060357165483148008146773301383450316364152697737383081157168417638102265644593000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem cleanup37Guards :
    ((((((2 * cleanWidth37) - bridgeHeight37) * b) - cleanup37Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth37) - bridgeHeight37) * b) - (bridgeLoss37 / bridgeParent36)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth37 * b) * (bridgeDegree37 ^ 2)))) - 33) / (32 * (bridgeDegree37 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth37 * b) / bridgeDegree37) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree37) / 25) - cleanup37Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree37) / 12) - cleanup37Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth37 : Q) > (1 : Q) := by decide +kernel

theorem cleanup37Radius :
    (cleanWidth37 : Q) < ((3 * 1) : Q) ∧
    (((8 * 1) * b) : Q) > ((2 * cleanup37Point) : Q) := by decide +kernel

theorem bridgeEnds :
    (bridgeParent37 : Q) = (v : Q) := by decide +kernel

def charges : List Q := [
  tierRaw1,
  tierRaw2,
  tierRaw3,
  tierRaw4,
  tierRaw5,
  tierRaw6,
  tierRaw7,
  tierRaw8,
  tierRaw9,
  tierRaw10,
  tierRaw11,
  tierRaw12,
  tierRaw13,
  tierRaw14,
  tierRaw15,
  tierRaw16,
  tierRaw17,
  tierRaw18,
  tierRaw19,
  tierRaw20,
  tierRaw21,
  tierRaw22,
  tierRaw23,
  tierRaw24,
  tierRaw25,
  tierRaw26,
  tierRaw27,
  tierRaw28,
  tierRaw29,
  tierRaw30,
  tierRaw31,
  tierRaw32,
  tierRaw33,
  tierRaw34,
  tierRaw35,
  tierRaw36,
  tierRaw37,
  tierRaw38,
  tierRaw39,
  tierRaw40,
  tierRaw41,
  tierRaw42,
  tierRaw43,
  tierRaw44,
  tierRaw45,
  tierRaw46,
  tierRaw47,
  tierRaw48,
  tierRaw49,
  tierRaw50,
  tierRaw51,
  tierRaw52,
  tierRaw53,
  tierRaw54,
  tierRaw55,
  tierRaw56,
  tierRaw57,
  tierRaw58,
  tierRaw59,
  tierRaw60,
  tierRaw61,
  tierRaw62,
  tierRaw63,
  tierRaw64,
  tierRaw65,
  tierRaw66,
  tierRaw67,
  tierRaw68,
  tierRaw69,
  tierRaw70,
  tierRaw71,
  tierRaw72,
  tierRaw73,
  tierRaw74,
  tierRaw75,
  tierRaw76,
  tierRaw77,
  tierRaw78,
  tierRaw79,
  tierRaw80,
  tierRaw81,
  tierRaw82,
  tierRaw83,
  tierRaw84,
  tierRaw85,
  tierRaw86,
  tierRaw87,
  tierRaw88,
  tierRaw89,
  tierRaw90,
  tierRaw91,
  tierRaw92,
  tierRaw93,
  tierRaw94,
  tierRaw95,
  tierRaw96,
  tierRaw97,
  tierRaw98,
  tierRaw99,
  tierRaw100,
  tierRaw101,
  tierRaw102,
  tierRaw103,
  tierRaw104,
  tierRaw105,
  tierRaw106,
  tierRaw107,
  tierRaw108,
  tierRaw109,
  tierRaw110,
  tierRaw111,
  tierRaw112,
  tierRaw113,
  tierRaw114,
  tierRaw115,
  tierRaw116,
  tierRaw117,
  tierRaw118,
  tierRaw119,
  tierRaw120,
  tierRaw121,
  tierRaw122,
  tierRaw123,
  tierRaw124,
  tierRaw125,
  tierRaw126,
  tierRaw127,
  tierRaw128,
  tierRaw129,
  tierRaw130,
  tierRaw131,
  tierRaw132,
  tierRaw133,
  tierRaw134,
  tierRaw135,
  tierRaw136,
  tierRaw137,
  tierRaw138,
  tierRaw139,
  tierRaw140,
  tierRaw141,
  tierRaw142,
  tierRaw143,
  tierRaw144,
  tierRaw145,
  tierRaw146,
  tierRaw147,
  tierRaw148,
  tierRaw149,
  tierRaw150,
  tierRaw151,
  tierRaw152,
  tierRaw153,
  tierRaw154,
  tierRaw155,
  tierRaw156,
  tierRaw157,
  tierRaw158,
  tierRaw159,
  tierRaw160,
  tierRaw161,
  tierRaw162,
  tierRaw163,
  tierRaw164,
  tierRaw165,
  tierRaw166,
  tierRaw167,
  tierRaw168,
  tierRaw169,
  tierRaw170,
  tierRaw171,
  tierRaw172,
  tierRaw173,
  tierRaw174,
  tierRaw175,
  tierRaw176,
  tierRaw177,
  tierRaw178,
  tierRaw179,
  tierRaw180,
  tierRaw181,
  tierRaw182,
  tierRaw183,
  tierRaw184,
  tierRaw185,
  tierRaw186,
  tierRaw187,
  tierRaw188,
  tierRaw189,
  tierRaw190,
  tierRaw191,
  tierRaw192,
  tierRaw193,
  tierRaw194,
  tierRaw195,
  tierRaw196,
  tierRaw197,
  tierRaw198,
  tierRaw199,
  tierRaw200,
  tierRaw201,
  tierRaw202,
  tierRaw203,
  tierRaw204,
  tierRaw205,
  tierRaw206,
  tierRaw207,
  tierRaw208,
  tierRaw209,
  tierRaw210,
  tierRaw211,
  tierRaw212,
  tierRaw213,
  tierRaw214,
  tierRaw215,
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
  entry1Raw,
  cleanup1Raw,
  entry2Raw,
  cleanup2Raw,
  entry3Raw,
  cleanup3Raw,
  entry4Raw,
  cleanup4Raw,
  entry5Raw,
  cleanup5Raw,
  entry6Raw,
  cleanup6Raw,
  entry7Raw,
  cleanup7Raw,
  entry8Raw,
  cleanup8Raw,
  entry9Raw,
  cleanup9Raw,
  entry10Raw,
  cleanup10Raw,
  entry11Raw,
  cleanup11Raw,
  entry12Raw,
  cleanup12Raw,
  entry13Raw,
  cleanup13Raw,
  entry14Raw,
  cleanup14Raw,
  entry15Raw,
  cleanup15Raw,
  entry16Raw,
  cleanup16Raw,
  entry17Raw,
  cleanup17Raw,
  entry18Raw,
  cleanup18Raw,
  entry19Raw,
  cleanup19Raw,
  entry20Raw,
  cleanup20Raw,
  entry21Raw,
  cleanup21Raw,
  entry22Raw,
  cleanup22Raw,
  entry23Raw,
  cleanup23Raw,
  entry24Raw,
  cleanup24Raw,
  entry25Raw,
  cleanup25Raw,
  entry26Raw,
  cleanup26Raw,
  entry27Raw,
  cleanup27Raw,
  entry28Raw,
  cleanup28Raw,
  entry29Raw,
  cleanup29Raw,
  entry30Raw,
  cleanup30Raw,
  entry31Raw,
  cleanup31Raw,
  entry32Raw,
  cleanup32Raw,
  entry33Raw,
  cleanup33Raw,
  entry34Raw,
  cleanup34Raw,
  entry35Raw,
  cleanup35Raw,
  entry36Raw,
  cleanup36Raw,
  entry37Raw,
  cleanup37Raw]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 215 ∧
    (charges.filter (fun p => decide (p < cap))).max? = some entry37Raw := by decide +kernel

#print axioms tierStep1
#print axioms tierRaw1Price
#print axioms tierGuards1
#print axioms tierStep2
#print axioms tierRaw2Price
#print axioms tierGuards2
#print axioms tierStep3
#print axioms tierRaw3Price
#print axioms tierGuards3
#print axioms tierStep4
#print axioms tierRaw4Price
#print axioms tierGuards4
#print axioms tierStep5
#print axioms tierRaw5Price
#print axioms tierGuards5
#print axioms tierStep6
#print axioms tierRaw6Price
#print axioms tierGuards6
#print axioms tierStep7
#print axioms tierRaw7Price
#print axioms tierGuards7
#print axioms tierStep8
#print axioms tierRaw8Price
#print axioms tierGuards8
#print axioms tierStep9
#print axioms tierRaw9Price
#print axioms tierGuards9
#print axioms tierStep10
#print axioms tierRaw10Price
#print axioms tierGuards10
#print axioms tierStep11
#print axioms tierRaw11Price
#print axioms tierGuards11
#print axioms tierStep12
#print axioms tierRaw12Price
#print axioms tierGuards12
#print axioms tierStep13
#print axioms tierRaw13Price
#print axioms tierGuards13
#print axioms tierStep14
#print axioms tierRaw14Price
#print axioms tierGuards14
#print axioms tierStep15
#print axioms tierRaw15Price
#print axioms tierGuards15
#print axioms tierStep16
#print axioms tierRaw16Price
#print axioms tierGuards16
#print axioms tierStep17
#print axioms tierRaw17Price
#print axioms tierGuards17
#print axioms tierStep18
#print axioms tierRaw18Price
#print axioms tierGuards18
#print axioms tierStep19
#print axioms tierRaw19Price
#print axioms tierGuards19
#print axioms tierStep20
#print axioms tierRaw20Price
#print axioms tierGuards20
#print axioms tierStep21
#print axioms tierRaw21Price
#print axioms tierGuards21
#print axioms tierStep22
#print axioms tierRaw22Price
#print axioms tierGuards22
#print axioms tierStep23
#print axioms tierRaw23Price
#print axioms tierGuards23
#print axioms tierStep24
#print axioms tierRaw24Price
#print axioms tierGuards24
#print axioms tierStep25
#print axioms tierRaw25Price
#print axioms tierGuards25
#print axioms tierStep26
#print axioms tierRaw26Price
#print axioms tierGuards26
#print axioms tierStep27
#print axioms tierRaw27Price
#print axioms tierGuards27
#print axioms tierStep28
#print axioms tierRaw28Price
#print axioms tierGuards28
#print axioms tierStep29
#print axioms tierRaw29Price
#print axioms tierGuards29
#print axioms tierStep30
#print axioms tierRaw30Price
#print axioms tierGuards30
#print axioms tierStep31
#print axioms tierRaw31Price
#print axioms tierGuards31
#print axioms tierStep32
#print axioms tierRaw32Price
#print axioms tierGuards32
#print axioms tierStep33
#print axioms tierRaw33Price
#print axioms tierGuards33
#print axioms tierStep34
#print axioms tierRaw34Price
#print axioms tierGuards34
#print axioms tierStep35
#print axioms tierRaw35Price
#print axioms tierGuards35
#print axioms tierStep36
#print axioms tierRaw36Price
#print axioms tierGuards36
#print axioms tierStep37
#print axioms tierRaw37Price
#print axioms tierGuards37
#print axioms tierStep38
#print axioms tierRaw38Price
#print axioms tierGuards38
#print axioms tierStep39
#print axioms tierRaw39Price
#print axioms tierGuards39
#print axioms tierStep40
#print axioms tierRaw40Price
#print axioms tierGuards40
#print axioms tierStep41
#print axioms tierRaw41Price
#print axioms tierGuards41
#print axioms tierStep42
#print axioms tierRaw42Price
#print axioms tierGuards42
#print axioms tierStep43
#print axioms tierRaw43Price
#print axioms tierGuards43
#print axioms tierStep44
#print axioms tierRaw44Price
#print axioms tierGuards44
#print axioms tierStep45
#print axioms tierRaw45Price
#print axioms tierGuards45
#print axioms tierStep46
#print axioms tierRaw46Price
#print axioms tierGuards46
#print axioms tierStep47
#print axioms tierRaw47Price
#print axioms tierGuards47
#print axioms tierStep48
#print axioms tierRaw48Price
#print axioms tierGuards48
#print axioms tierStep49
#print axioms tierRaw49Price
#print axioms tierGuards49
#print axioms tierStep50
#print axioms tierRaw50Price
#print axioms tierGuards50
#print axioms tierStep51
#print axioms tierRaw51Price
#print axioms tierGuards51
#print axioms tierStep52
#print axioms tierRaw52Price
#print axioms tierGuards52
#print axioms tierStep53
#print axioms tierRaw53Price
#print axioms tierGuards53
#print axioms tierStep54
#print axioms tierRaw54Price
#print axioms tierGuards54
#print axioms tierStep55
#print axioms tierRaw55Price
#print axioms tierGuards55
#print axioms tierStep56
#print axioms tierRaw56Price
#print axioms tierGuards56
#print axioms tierStep57
#print axioms tierRaw57Price
#print axioms tierGuards57
#print axioms tierStep58
#print axioms tierRaw58Price
#print axioms tierGuards58
#print axioms tierStep59
#print axioms tierRaw59Price
#print axioms tierGuards59
#print axioms tierStep60
#print axioms tierRaw60Price
#print axioms tierGuards60
#print axioms tierStep61
#print axioms tierRaw61Price
#print axioms tierGuards61
#print axioms tierStep62
#print axioms tierRaw62Price
#print axioms tierGuards62
#print axioms tierStep63
#print axioms tierRaw63Price
#print axioms tierGuards63
#print axioms tierStep64
#print axioms tierRaw64Price
#print axioms tierGuards64
#print axioms tierStep65
#print axioms tierRaw65Price
#print axioms tierGuards65
#print axioms tierStep66
#print axioms tierRaw66Price
#print axioms tierGuards66
#print axioms tierStep67
#print axioms tierRaw67Price
#print axioms tierGuards67
#print axioms tierStep68
#print axioms tierRaw68Price
#print axioms tierGuards68
#print axioms tierStep69
#print axioms tierRaw69Price
#print axioms tierGuards69
#print axioms tierStep70
#print axioms tierRaw70Price
#print axioms tierGuards70
#print axioms tierStep71
#print axioms tierRaw71Price
#print axioms tierGuards71
#print axioms tierStep72
#print axioms tierRaw72Price
#print axioms tierGuards72
#print axioms tierStep73
#print axioms tierRaw73Price
#print axioms tierGuards73
#print axioms tierStep74
#print axioms tierRaw74Price
#print axioms tierGuards74
#print axioms tierStep75
#print axioms tierRaw75Price
#print axioms tierGuards75
#print axioms tierStep76
#print axioms tierRaw76Price
#print axioms tierGuards76
#print axioms tierStep77
#print axioms tierRaw77Price
#print axioms tierGuards77
#print axioms tierStep78
#print axioms tierRaw78Price
#print axioms tierGuards78
#print axioms tierStep79
#print axioms tierRaw79Price
#print axioms tierGuards79
#print axioms tierStep80
#print axioms tierRaw80Price
#print axioms tierGuards80
#print axioms tierStep81
#print axioms tierRaw81Price
#print axioms tierGuards81
#print axioms tierStep82
#print axioms tierRaw82Price
#print axioms tierGuards82
#print axioms tierStep83
#print axioms tierRaw83Price
#print axioms tierGuards83
#print axioms tierStep84
#print axioms tierRaw84Price
#print axioms tierGuards84
#print axioms tierStep85
#print axioms tierRaw85Price
#print axioms tierGuards85
#print axioms tierStep86
#print axioms tierRaw86Price
#print axioms tierGuards86
#print axioms tierStep87
#print axioms tierRaw87Price
#print axioms tierGuards87
#print axioms tierStep88
#print axioms tierRaw88Price
#print axioms tierGuards88
#print axioms tierStep89
#print axioms tierRaw89Price
#print axioms tierGuards89
#print axioms tierStep90
#print axioms tierRaw90Price
#print axioms tierGuards90
#print axioms tierStep91
#print axioms tierRaw91Price
#print axioms tierGuards91
#print axioms tierStep92
#print axioms tierRaw92Price
#print axioms tierGuards92
#print axioms tierStep93
#print axioms tierRaw93Price
#print axioms tierGuards93
#print axioms tierStep94
#print axioms tierRaw94Price
#print axioms tierGuards94
#print axioms tierStep95
#print axioms tierRaw95Price
#print axioms tierGuards95
#print axioms tierStep96
#print axioms tierRaw96Price
#print axioms tierGuards96
#print axioms tierStep97
#print axioms tierRaw97Price
#print axioms tierGuards97
#print axioms tierStep98
#print axioms tierRaw98Price
#print axioms tierGuards98
#print axioms tierStep99
#print axioms tierRaw99Price
#print axioms tierGuards99
#print axioms tierStep100
#print axioms tierRaw100Price
#print axioms tierGuards100
#print axioms tierStep101
#print axioms tierRaw101Price
#print axioms tierGuards101
#print axioms tierStep102
#print axioms tierRaw102Price
#print axioms tierGuards102
#print axioms tierStep103
#print axioms tierRaw103Price
#print axioms tierGuards103
#print axioms tierStep104
#print axioms tierRaw104Price
#print axioms tierGuards104
#print axioms tierStep105
#print axioms tierRaw105Price
#print axioms tierGuards105
#print axioms tierStep106
#print axioms tierRaw106Price
#print axioms tierGuards106
#print axioms tierStep107
#print axioms tierRaw107Price
#print axioms tierGuards107
#print axioms tierStep108
#print axioms tierRaw108Price
#print axioms tierGuards108
#print axioms tierStep109
#print axioms tierRaw109Price
#print axioms tierGuards109
#print axioms tierStep110
#print axioms tierRaw110Price
#print axioms tierGuards110
#print axioms tierStep111
#print axioms tierRaw111Price
#print axioms tierGuards111
#print axioms tierStep112
#print axioms tierRaw112Price
#print axioms tierGuards112
#print axioms tierStep113
#print axioms tierRaw113Price
#print axioms tierGuards113
#print axioms tierStep114
#print axioms tierRaw114Price
#print axioms tierGuards114
#print axioms tierStep115
#print axioms tierRaw115Price
#print axioms tierGuards115
#print axioms tierStep116
#print axioms tierRaw116Price
#print axioms tierGuards116
#print axioms tierStep117
#print axioms tierRaw117Price
#print axioms tierGuards117
#print axioms tierStep118
#print axioms tierRaw118Price
#print axioms tierGuards118
#print axioms tierStep119
#print axioms tierRaw119Price
#print axioms tierGuards119
#print axioms tierStep120
#print axioms tierRaw120Price
#print axioms tierGuards120
#print axioms tierStep121
#print axioms tierRaw121Price
#print axioms tierGuards121
#print axioms tierStep122
#print axioms tierRaw122Price
#print axioms tierGuards122
#print axioms tierStep123
#print axioms tierRaw123Price
#print axioms tierGuards123
#print axioms tierStep124
#print axioms tierRaw124Price
#print axioms tierGuards124
#print axioms tierStep125
#print axioms tierRaw125Price
#print axioms tierGuards125
#print axioms tierStep126
#print axioms tierRaw126Price
#print axioms tierGuards126
#print axioms tierStep127
#print axioms tierRaw127Price
#print axioms tierGuards127
#print axioms tierStep128
#print axioms tierRaw128Price
#print axioms tierGuards128
#print axioms tierStep129
#print axioms tierRaw129Price
#print axioms tierGuards129
#print axioms tierStep130
#print axioms tierRaw130Price
#print axioms tierGuards130
#print axioms tierStep131
#print axioms tierRaw131Price
#print axioms tierGuards131
#print axioms tierStep132
#print axioms tierRaw132Price
#print axioms tierGuards132
#print axioms tierStep133
#print axioms tierRaw133Price
#print axioms tierGuards133
#print axioms tierStep134
#print axioms tierRaw134Price
#print axioms tierGuards134
#print axioms tierStep135
#print axioms tierRaw135Price
#print axioms tierGuards135
#print axioms tierStep136
#print axioms tierRaw136Price
#print axioms tierGuards136
#print axioms tierStep137
#print axioms tierRaw137Price
#print axioms tierGuards137
#print axioms tierStep138
#print axioms tierRaw138Price
#print axioms tierGuards138
#print axioms tierStep139
#print axioms tierRaw139Price
#print axioms tierGuards139
#print axioms tierStep140
#print axioms tierRaw140Price
#print axioms tierGuards140
#print axioms tierStep141
#print axioms tierRaw141Price
#print axioms tierGuards141
#print axioms tierStep142
#print axioms tierRaw142Price
#print axioms tierGuards142
#print axioms tierStep143
#print axioms tierRaw143Price
#print axioms tierGuards143
#print axioms tierStep144
#print axioms tierRaw144Price
#print axioms tierGuards144
#print axioms tierStep145
#print axioms tierRaw145Price
#print axioms tierGuards145
#print axioms tierStep146
#print axioms tierRaw146Price
#print axioms tierGuards146
#print axioms tierStep147
#print axioms tierRaw147Price
#print axioms tierGuards147
#print axioms tierStep148
#print axioms tierRaw148Price
#print axioms tierGuards148
#print axioms tierStep149
#print axioms tierRaw149Price
#print axioms tierGuards149
#print axioms tierStep150
#print axioms tierRaw150Price
#print axioms tierGuards150
#print axioms tierStep151
#print axioms tierRaw151Price
#print axioms tierGuards151
#print axioms tierStep152
#print axioms tierRaw152Price
#print axioms tierGuards152
#print axioms tierStep153
#print axioms tierRaw153Price
#print axioms tierGuards153
#print axioms tierStep154
#print axioms tierRaw154Price
#print axioms tierGuards154
#print axioms tierStep155
#print axioms tierRaw155Price
#print axioms tierGuards155
#print axioms tierStep156
#print axioms tierRaw156Price
#print axioms tierGuards156
#print axioms tierStep157
#print axioms tierRaw157Price
#print axioms tierGuards157
#print axioms tierStep158
#print axioms tierRaw158Price
#print axioms tierGuards158
#print axioms tierStep159
#print axioms tierRaw159Price
#print axioms tierGuards159
#print axioms tierStep160
#print axioms tierRaw160Price
#print axioms tierGuards160
#print axioms tierStep161
#print axioms tierRaw161Price
#print axioms tierGuards161
#print axioms tierStep162
#print axioms tierRaw162Price
#print axioms tierGuards162
#print axioms tierStep163
#print axioms tierRaw163Price
#print axioms tierGuards163
#print axioms tierStep164
#print axioms tierRaw164Price
#print axioms tierGuards164
#print axioms tierStep165
#print axioms tierRaw165Price
#print axioms tierGuards165
#print axioms tierStep166
#print axioms tierRaw166Price
#print axioms tierGuards166
#print axioms tierStep167
#print axioms tierRaw167Price
#print axioms tierGuards167
#print axioms tierStep168
#print axioms tierRaw168Price
#print axioms tierGuards168
#print axioms tierStep169
#print axioms tierRaw169Price
#print axioms tierGuards169
#print axioms tierStep170
#print axioms tierRaw170Price
#print axioms tierGuards170
#print axioms tierStep171
#print axioms tierRaw171Price
#print axioms tierGuards171
#print axioms tierStep172
#print axioms tierRaw172Price
#print axioms tierGuards172
#print axioms tierStep173
#print axioms tierRaw173Price
#print axioms tierGuards173
#print axioms tierStep174
#print axioms tierRaw174Price
#print axioms tierGuards174
#print axioms tierStep175
#print axioms tierRaw175Price
#print axioms tierGuards175
#print axioms tierStep176
#print axioms tierRaw176Price
#print axioms tierGuards176
#print axioms tierStep177
#print axioms tierRaw177Price
#print axioms tierGuards177
#print axioms tierStep178
#print axioms tierRaw178Price
#print axioms tierGuards178
#print axioms tierStep179
#print axioms tierRaw179Price
#print axioms tierGuards179
#print axioms tierStep180
#print axioms tierRaw180Price
#print axioms tierGuards180
#print axioms tierStep181
#print axioms tierRaw181Price
#print axioms tierGuards181
#print axioms tierStep182
#print axioms tierRaw182Price
#print axioms tierGuards182
#print axioms tierStep183
#print axioms tierRaw183Price
#print axioms tierGuards183
#print axioms tierStep184
#print axioms tierRaw184Price
#print axioms tierGuards184
#print axioms tierStep185
#print axioms tierRaw185Price
#print axioms tierGuards185
#print axioms tierStep186
#print axioms tierRaw186Price
#print axioms tierGuards186
#print axioms tierStep187
#print axioms tierRaw187Price
#print axioms tierGuards187
#print axioms tierStep188
#print axioms tierRaw188Price
#print axioms tierGuards188
#print axioms tierStep189
#print axioms tierRaw189Price
#print axioms tierGuards189
#print axioms tierStep190
#print axioms tierRaw190Price
#print axioms tierGuards190
#print axioms tierStep191
#print axioms tierRaw191Price
#print axioms tierGuards191
#print axioms tierStep192
#print axioms tierRaw192Price
#print axioms tierGuards192
#print axioms tierStep193
#print axioms tierRaw193Price
#print axioms tierGuards193
#print axioms tierStep194
#print axioms tierRaw194Price
#print axioms tierGuards194
#print axioms tierStep195
#print axioms tierRaw195Price
#print axioms tierGuards195
#print axioms tierStep196
#print axioms tierRaw196Price
#print axioms tierGuards196
#print axioms tierStep197
#print axioms tierRaw197Price
#print axioms tierGuards197
#print axioms tierStep198
#print axioms tierRaw198Price
#print axioms tierGuards198
#print axioms tierStep199
#print axioms tierRaw199Price
#print axioms tierGuards199
#print axioms tierStep200
#print axioms tierRaw200Price
#print axioms tierGuards200
#print axioms tierStep201
#print axioms tierRaw201Price
#print axioms tierGuards201
#print axioms tierStep202
#print axioms tierRaw202Price
#print axioms tierGuards202
#print axioms tierStep203
#print axioms tierRaw203Price
#print axioms tierGuards203
#print axioms tierStep204
#print axioms tierRaw204Price
#print axioms tierGuards204
#print axioms tierStep205
#print axioms tierRaw205Price
#print axioms tierGuards205
#print axioms tierStep206
#print axioms tierRaw206Price
#print axioms tierGuards206
#print axioms tierStep207
#print axioms tierRaw207Price
#print axioms tierGuards207
#print axioms tierStep208
#print axioms tierRaw208Price
#print axioms tierGuards208
#print axioms tierStep209
#print axioms tierRaw209Price
#print axioms tierGuards209
#print axioms tierStep210
#print axioms tierRaw210Price
#print axioms tierGuards210
#print axioms tierStep211
#print axioms tierRaw211Price
#print axioms tierGuards211
#print axioms tierStep212
#print axioms tierRaw212Price
#print axioms tierGuards212
#print axioms tierStep213
#print axioms tierRaw213Price
#print axioms tierGuards213
#print axioms tierStep214
#print axioms tierRaw214Price
#print axioms tierGuards214
#print axioms tierStep215
#print axioms tierRaw215Price
#print axioms tierGuards215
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
#print axioms bridgeOrder1
#print axioms entry1RawPrice
#print axioms entry1Guards
#print axioms entry1Radius
#print axioms cleanup1RawPrice
#print axioms cleanup1Guards
#print axioms cleanup1Radius
#print axioms bridgeOrder2
#print axioms entry2RawPrice
#print axioms entry2Guards
#print axioms entry2Radius
#print axioms cleanup2RawPrice
#print axioms cleanup2Guards
#print axioms cleanup2Radius
#print axioms bridgeOrder3
#print axioms entry3RawPrice
#print axioms entry3Guards
#print axioms entry3Radius
#print axioms cleanup3RawPrice
#print axioms cleanup3Guards
#print axioms cleanup3Radius
#print axioms bridgeOrder4
#print axioms entry4RawPrice
#print axioms entry4Guards
#print axioms entry4Radius
#print axioms cleanup4RawPrice
#print axioms cleanup4Guards
#print axioms cleanup4Radius
#print axioms bridgeOrder5
#print axioms entry5RawPrice
#print axioms entry5Guards
#print axioms entry5Radius
#print axioms cleanup5RawPrice
#print axioms cleanup5Guards
#print axioms cleanup5Radius
#print axioms bridgeOrder6
#print axioms entry6RawPrice
#print axioms entry6Guards
#print axioms entry6Radius
#print axioms cleanup6RawPrice
#print axioms cleanup6Guards
#print axioms cleanup6Radius
#print axioms bridgeStep7
#print axioms bridgeOrder7
#print axioms entry7RawPrice
#print axioms entry7Guards
#print axioms entry7Radius
#print axioms cleanup7RawPrice
#print axioms cleanup7Guards
#print axioms cleanup7Radius
#print axioms bridgeStep8
#print axioms bridgeOrder8
#print axioms entry8RawPrice
#print axioms entry8Guards
#print axioms entry8Radius
#print axioms cleanup8RawPrice
#print axioms cleanup8Guards
#print axioms cleanup8Radius
#print axioms bridgeStep9
#print axioms bridgeOrder9
#print axioms entry9RawPrice
#print axioms entry9Guards
#print axioms entry9Radius
#print axioms cleanup9RawPrice
#print axioms cleanup9Guards
#print axioms cleanup9Radius
#print axioms bridgeStep10
#print axioms bridgeOrder10
#print axioms entry10RawPrice
#print axioms entry10Guards
#print axioms entry10Radius
#print axioms cleanup10RawPrice
#print axioms cleanup10Guards
#print axioms cleanup10Radius
#print axioms bridgeStep11
#print axioms bridgeOrder11
#print axioms entry11RawPrice
#print axioms entry11Guards
#print axioms entry11Radius
#print axioms cleanup11RawPrice
#print axioms cleanup11Guards
#print axioms cleanup11Radius
#print axioms bridgeStep12
#print axioms bridgeOrder12
#print axioms entry12RawPrice
#print axioms entry12Guards
#print axioms entry12Radius
#print axioms cleanup12RawPrice
#print axioms cleanup12Guards
#print axioms cleanup12Radius
#print axioms bridgeStep13
#print axioms bridgeOrder13
#print axioms entry13RawPrice
#print axioms entry13Guards
#print axioms entry13Radius
#print axioms cleanup13RawPrice
#print axioms cleanup13Guards
#print axioms cleanup13Radius
#print axioms bridgeStep14
#print axioms bridgeOrder14
#print axioms entry14RawPrice
#print axioms entry14Guards
#print axioms entry14Radius
#print axioms cleanup14RawPrice
#print axioms cleanup14Guards
#print axioms cleanup14Radius
#print axioms bridgeStep15
#print axioms bridgeOrder15
#print axioms entry15RawPrice
#print axioms entry15Guards
#print axioms entry15Radius
#print axioms cleanup15RawPrice
#print axioms cleanup15Guards
#print axioms cleanup15Radius
#print axioms bridgeStep16
#print axioms bridgeOrder16
#print axioms entry16RawPrice
#print axioms entry16Guards
#print axioms entry16Radius
#print axioms cleanup16RawPrice
#print axioms cleanup16Guards
#print axioms cleanup16Radius
#print axioms bridgeStep17
#print axioms bridgeOrder17
#print axioms entry17RawPrice
#print axioms entry17Guards
#print axioms entry17Radius
#print axioms cleanup17RawPrice
#print axioms cleanup17Guards
#print axioms cleanup17Radius
#print axioms bridgeStep18
#print axioms bridgeOrder18
#print axioms entry18RawPrice
#print axioms entry18Guards
#print axioms entry18Radius
#print axioms cleanup18RawPrice
#print axioms cleanup18Guards
#print axioms cleanup18Radius
#print axioms bridgeStep19
#print axioms bridgeOrder19
#print axioms entry19RawPrice
#print axioms entry19Guards
#print axioms entry19Radius
#print axioms cleanup19RawPrice
#print axioms cleanup19Guards
#print axioms cleanup19Radius
#print axioms bridgeStep20
#print axioms bridgeOrder20
#print axioms entry20RawPrice
#print axioms entry20Guards
#print axioms entry20Radius
#print axioms cleanup20RawPrice
#print axioms cleanup20Guards
#print axioms cleanup20Radius
#print axioms bridgeStep21
#print axioms bridgeOrder21
#print axioms entry21RawPrice
#print axioms entry21Guards
#print axioms entry21Radius
#print axioms cleanup21RawPrice
#print axioms cleanup21Guards
#print axioms cleanup21Radius
#print axioms bridgeStep22
#print axioms bridgeOrder22
#print axioms entry22RawPrice
#print axioms entry22Guards
#print axioms entry22Radius
#print axioms cleanup22RawPrice
#print axioms cleanup22Guards
#print axioms cleanup22Radius
#print axioms bridgeStep23
#print axioms bridgeOrder23
#print axioms entry23RawPrice
#print axioms entry23Guards
#print axioms entry23Radius
#print axioms cleanup23RawPrice
#print axioms cleanup23Guards
#print axioms cleanup23Radius
#print axioms bridgeStep24
#print axioms bridgeOrder24
#print axioms entry24RawPrice
#print axioms entry24Guards
#print axioms entry24Radius
#print axioms cleanup24RawPrice
#print axioms cleanup24Guards
#print axioms cleanup24Radius
#print axioms bridgeStep25
#print axioms bridgeOrder25
#print axioms entry25RawPrice
#print axioms entry25Guards
#print axioms entry25Radius
#print axioms cleanup25RawPrice
#print axioms cleanup25Guards
#print axioms cleanup25Radius
#print axioms bridgeStep26
#print axioms bridgeOrder26
#print axioms entry26RawPrice
#print axioms entry26Guards
#print axioms entry26Radius
#print axioms cleanup26RawPrice
#print axioms cleanup26Guards
#print axioms cleanup26Radius
#print axioms bridgeStep27
#print axioms bridgeOrder27
#print axioms entry27RawPrice
#print axioms entry27Guards
#print axioms entry27Radius
#print axioms cleanup27RawPrice
#print axioms cleanup27Guards
#print axioms cleanup27Radius
#print axioms bridgeStep28
#print axioms bridgeOrder28
#print axioms entry28RawPrice
#print axioms entry28Guards
#print axioms entry28Radius
#print axioms cleanup28RawPrice
#print axioms cleanup28Guards
#print axioms cleanup28Radius
#print axioms bridgeStep29
#print axioms bridgeOrder29
#print axioms entry29RawPrice
#print axioms entry29Guards
#print axioms entry29Radius
#print axioms cleanup29RawPrice
#print axioms cleanup29Guards
#print axioms cleanup29Radius
#print axioms bridgeStep30
#print axioms bridgeOrder30
#print axioms entry30RawPrice
#print axioms entry30Guards
#print axioms entry30Radius
#print axioms cleanup30RawPrice
#print axioms cleanup30Guards
#print axioms cleanup30Radius
#print axioms bridgeStep31
#print axioms bridgeOrder31
#print axioms entry31RawPrice
#print axioms entry31Guards
#print axioms entry31Radius
#print axioms cleanup31RawPrice
#print axioms cleanup31Guards
#print axioms cleanup31Radius
#print axioms bridgeStep32
#print axioms bridgeOrder32
#print axioms entry32RawPrice
#print axioms entry32Guards
#print axioms entry32Radius
#print axioms cleanup32RawPrice
#print axioms cleanup32Guards
#print axioms cleanup32Radius
#print axioms bridgeStep33
#print axioms bridgeOrder33
#print axioms entry33RawPrice
#print axioms entry33Guards
#print axioms entry33Radius
#print axioms cleanup33RawPrice
#print axioms cleanup33Guards
#print axioms cleanup33Radius
#print axioms bridgeStep34
#print axioms bridgeOrder34
#print axioms entry34RawPrice
#print axioms entry34Guards
#print axioms entry34Radius
#print axioms cleanup34RawPrice
#print axioms cleanup34Guards
#print axioms cleanup34Radius
#print axioms bridgeStep35
#print axioms bridgeOrder35
#print axioms entry35RawPrice
#print axioms entry35Guards
#print axioms entry35Radius
#print axioms cleanup35RawPrice
#print axioms cleanup35Guards
#print axioms cleanup35Radius
#print axioms bridgeStep36
#print axioms bridgeOrder36
#print axioms entry36RawPrice
#print axioms entry36Guards
#print axioms entry36Radius
#print axioms cleanup36RawPrice
#print axioms cleanup36Guards
#print axioms cleanup36Radius
#print axioms bridgeStep37
#print axioms bridgeOrder37
#print axioms entry37RawPrice
#print axioms entry37Guards
#print axioms entry37Radius
#print axioms cleanup37RawPrice
#print axioms cleanup37Guards
#print axioms cleanup37Radius
#print axioms bridgeEnds
#print axioms roundMaximum
end Round17
