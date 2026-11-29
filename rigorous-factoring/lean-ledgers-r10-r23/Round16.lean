import Ledger

open Ledger
namespace Round16
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (49 / 25)
def b : Q := (41 / 50)
def k : Q := (221 / 200)
def t : Q := (651 / 1000)
def xi : Q := (1 / 10000)
def scalar : Q := (70711 / 100000)
def trials : Q := (70711 / 100000)
def m : Q := 4096
def grid : Q := 100000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def degree1 : Q := ((2 * (1 + (1 / baseCeiling))) / ((3 * b) * j))
def tierWidth1 : Q := ((3 * j) / (2 * degree1))
def ceiling1 : Q := (10065549 / 10000000)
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
def ceiling2 : Q := (50719251 / 50000000)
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
def ceiling3 : Q := (51183583 / 50000000)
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
def ceiling4 : Q := (103459259 / 100000000)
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
def ceiling5 : Q := (104730787 / 100000000)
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
def ceiling6 : Q := (106194139 / 100000000)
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
def ceiling7 : Q := (107855917 / 100000000)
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
def ceiling8 : Q := (21942931 / 20000000)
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
def ceiling9 : Q := (22351759 / 20000000)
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
def ceiling10 : Q := (113965397 / 100000000)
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
def ceiling11 : Q := (29075013 / 25000000)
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
def ceiling12 : Q := (11871833 / 10000000)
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
def ceiling13 : Q := (15146099 / 12500000)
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
def ceiling14 : Q := (61798603 / 50000000)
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
def ceiling15 : Q := (125951259 / 100000000)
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
def ceiling16 : Q := (128184927 / 100000000)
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
def ceiling17 : Q := (32565439 / 25000000)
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
def ceiling18 : Q := (132156609 / 100000000)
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
def ceiling19 : Q := (26771171 / 20000000)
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
def ceiling20 : Q := (33839067 / 25000000)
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
def ceiling21 : Q := (68331551 / 50000000)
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
def ceiling22 : Q := (137787831 / 100000000)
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
def ceiling23 : Q := (34686483 / 25000000)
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
def ceiling24 : Q := (139554971 / 100000000)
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
def ceiling25 : Q := (140233099 / 100000000)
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
def ceiling26 : Q := (7039899 / 5000000)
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
def ceiling27 : Q := (70633049 / 50000000)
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
def ceiling28 : Q := (141652367 / 100000000)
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
def ceiling29 : Q := (141969971 / 100000000)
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
def ceiling30 : Q := (142230357 / 100000000)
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

def v : Q := (51 / 10)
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
    ((cap - nearRaw) : Q) = ((13038327168787 / 8806167552000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((9931542211994387 / 69588480000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((427104047 / 2174640000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((4690289073044753 / 63715212288000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((57 / 50) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((8 / 25) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((8 / 25) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((231 / 850) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((49 / 25) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((57 / 50) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((8 / 25) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((11399 / 10000) : Q) := by decide +kernel

def farHi : Q := (20832050859313 / 100000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((1340445277278087 / 10000000000000000) : Q) := by decide +kernel

def topHi : Q := (368262110716081 / 1000000000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((6521328667465589227 / 150000000000000000000) : Q) := by decide +kernel

def s : Q := 4095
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
    ((cap - privateScreens) : Q) = ((10629224444527945567 / 6399180826214400000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((482702689009046071 / 255967233048576000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def splitBatch : Q := 0
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((49 / 25) : Q) := by decide +kernel

def bridgeParent1 : Q := (33 / 20)
def bridgeDegree1 : Q := (23 / 20)
def bridgeHeight1 : Q := (34 / 25)
def entryWidth1 : Q := (11 / 5)
def cleanWidth1 : Q := (11 / 8)
def bridgeLoss1 : Q := (1 / ((3 * bridgeDegree1) * b))
theorem bridgeOrder1 :
    (1 : Q) < (bridgeHeight1 : Q) ∧
    (bridgeHeight1 : Q) < (ceiling30 : Q) ∧
    (ceiling30 : Q) < (bridgeParent1 : Q) ∧
    (bridgeParent1 : Q) < (entryWidth1 : Q) ∧
    (cleanWidth1 : Q) > (bridgeHeight1 : Q) ∧
    (b : Q) > ((bridgeLoss1 / ceiling30) : Q) ∧
    (((15 * (bridgeDegree1 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry1Point : Q := ((((bridgeDegree1 * entryWidth1) / 3) + bridgeLoss1) / bridgeHeight1)
def entry1Joint : Q := (entry1Point + (bridgeLoss1 / ceiling30))
def entry1Raw : Q := (pad + entry1Joint)
theorem entry1RawPrice :
    (entry1Raw : Q) < (cap : Q) ∧
    ((cap - entry1Raw) : Q) = ((96287294049281 / 8550355699001250) : Q) := by decide +kernel

theorem entry1Guards :
    ((((((2 * entryWidth1) - (bridgeParent1 + bridgeHeight1)) * b) - entry1Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth1) - (bridgeParent1 + bridgeHeight1)) * b) - (bridgeLoss1 / ceiling30)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth1 * b) * (bridgeDegree1 ^ 2)))) - 33) / (32 * (bridgeDegree1 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth1 * b) / bridgeDegree1) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree1) / 25) - entry1Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree1) / 12) - entry1Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth1 : Q) > (bridgeHeight1 : Q) := by decide +kernel

def cleanup1Point : Q := ((((bridgeDegree1 * cleanWidth1) / 3) + bridgeLoss1) / 1)
def cleanup1Joint : Q := (cleanup1Point + (bridgeLoss1 / ceiling30))
def cleanup1Raw : Q := (pad + cleanup1Joint)
theorem cleanup1RawPrice :
    (cleanup1Raw : Q) < (cap : Q) ∧
    ((cap - cleanup1Raw) : Q) = ((86165041370713 / 8047393599060000) : Q) := by decide +kernel

theorem cleanup1Guards :
    ((((((2 * cleanWidth1) - bridgeHeight1) * b) - cleanup1Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth1) - bridgeHeight1) * b) - (bridgeLoss1 / ceiling30)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth1 * b) * (bridgeDegree1 ^ 2)))) - 33) / (32 * (bridgeDegree1 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth1 * b) / bridgeDegree1) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree1) / 25) - cleanup1Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree1) / 12) - cleanup1Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth1 : Q) > (1 : Q) := by decide +kernel

def bridgeParent2 : Q := (12 / 5)
def bridgeDegree2 : Q := (26 / 25)
def bridgeHeight2 : Q := (29 / 20)
def entryWidth2 : Q := (131 / 50)
def cleanWidth2 : Q := (1457 / 1000)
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
    ((cap - entry2Raw) : Q) = ((53204137 / 7651215000) : Q) := by decide +kernel

theorem entry2Guards :
    ((((((2 * entryWidth2) - (bridgeParent2 + bridgeHeight2)) * b) - entry2Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth2) - (bridgeParent2 + bridgeHeight2)) * b) - (bridgeLoss2 / bridgeParent1)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth2 * b) * (bridgeDegree2 ^ 2)))) - 33) / (32 * (bridgeDegree2 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth2 * b) / bridgeDegree2) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree2) / 25) - entry2Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree2) / 12) - entry2Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth2 : Q) > (bridgeHeight2 : Q) := by decide +kernel

def cleanup2Point : Q := ((((bridgeDegree2 * cleanWidth2) / 3) + bridgeLoss2) / 1)
def cleanup2Joint : Q := (cleanup2Point + (bridgeLoss2 / bridgeParent1))
def cleanup2Raw : Q := (pad + cleanup2Joint)
theorem cleanup2RawPrice :
    (cleanup2Raw : Q) < (cap : Q) ∧
    ((cap - cleanup2Raw) : Q) = ((9164167 / 1319175000) : Q) := by decide +kernel

theorem cleanup2Guards :
    ((((((2 * cleanWidth2) - bridgeHeight2) * b) - cleanup2Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth2) - bridgeHeight2) * b) - (bridgeLoss2 / bridgeParent1)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth2 * b) * (bridgeDegree2 ^ 2)))) - 33) / (32 * (bridgeDegree2 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth2 * b) / bridgeDegree2) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree2) / 25) - cleanup2Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree2) / 12) - cleanup2Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth2 : Q) > (1 : Q) := by decide +kernel

def bridgeParent3 : Q := (73 / 20)
def bridgeDegree3 : Q := (19 / 20)
def bridgeHeight3 : Q := (83 / 50)
def entryWidth3 : Q := (457 / 125)
def cleanWidth3 : Q := (833 / 500)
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
    ((cap - entry3Raw) : Q) = ((18355087 / 2909565000) : Q) := by decide +kernel

theorem entry3Guards :
    ((((((2 * entryWidth3) - (bridgeParent3 + bridgeHeight3)) * b) - entry3Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth3) - (bridgeParent3 + bridgeHeight3)) * b) - (bridgeLoss3 / bridgeParent2)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth3 * b) * (bridgeDegree3 ^ 2)))) - 33) / (32 * (bridgeDegree3 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth3 * b) / bridgeDegree3) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree3) / 25) - entry3Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree3) / 12) - entry3Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth3 : Q) > (bridgeHeight3 : Q) := by decide +kernel

def cleanup3Point : Q := ((((bridgeDegree3 * cleanWidth3) / 3) + bridgeLoss3) / 1)
def cleanup3Joint : Q := (cleanup3Point + (bridgeLoss3 / bridgeParent2))
def cleanup3Raw : Q := (pad + cleanup3Joint)
theorem cleanup3RawPrice :
    (cleanup3Raw : Q) < (cap : Q) ∧
    ((cap - cleanup3Raw) : Q) = ((423679 / 70110000) : Q) := by decide +kernel

theorem cleanup3Guards :
    ((((((2 * cleanWidth3) - bridgeHeight3) * b) - cleanup3Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth3) - bridgeHeight3) * b) - (bridgeLoss3 / bridgeParent2)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth3 * b) * (bridgeDegree3 ^ 2)))) - 33) / (32 * (bridgeDegree3 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth3 * b) / bridgeDegree3) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree3) / 25) - cleanup3Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree3) / 12) - cleanup3Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth3 : Q) > (1 : Q) := by decide +kernel

def bridgeParent4 : Q := (93 / 20)
def bridgeDegree4 : Q := (9 / 10)
def bridgeHeight4 : Q := (46 / 25)
def entryWidth4 : Q := (4661 / 1000)
def cleanWidth4 : Q := (37 / 20)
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
    ((cap - entry4Raw) : Q) = ((43927607 / 4130340000) : Q) := by decide +kernel

theorem entry4Guards :
    ((((((2 * entryWidth4) - (bridgeParent4 + bridgeHeight4)) * b) - entry4Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth4) - (bridgeParent4 + bridgeHeight4)) * b) - (bridgeLoss4 / bridgeParent3)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth4 * b) * (bridgeDegree4 ^ 2)))) - 33) / (32 * (bridgeDegree4 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth4 * b) / bridgeDegree4) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree4) / 25) - entry4Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree4) / 12) - entry4Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth4 : Q) > (bridgeHeight4 : Q) := by decide +kernel

def cleanup4Point : Q := ((((bridgeDegree4 * cleanWidth4) / 3) + bridgeLoss4) / 1)
def cleanup4Joint : Q := (cleanup4Point + (bridgeLoss4 / bridgeParent3))
def cleanup4Raw : Q := (pad + cleanup4Joint)
theorem cleanup4RawPrice :
    (cleanup4Raw : Q) < (cap : Q) ∧
    ((cap - cleanup4Raw) : Q) = ((315947 / 33671250) : Q) := by decide +kernel

theorem cleanup4Guards :
    ((((((2 * cleanWidth4) - bridgeHeight4) * b) - cleanup4Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth4) - bridgeHeight4) * b) - (bridgeLoss4 / bridgeParent3)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth4 * b) * (bridgeDegree4 ^ 2)))) - 33) / (32 * (bridgeDegree4 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth4 * b) / bridgeDegree4) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree4) / 25) - cleanup4Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree4) / 12) - cleanup4Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth4 : Q) > (1 : Q) := by decide +kernel

def bridgeParent5 : Q := (51 / 10)
def bridgeDegree5 : Q := (22 / 25)
def bridgeHeight5 : Q := (191 / 100)
def entryWidth5 : Q := (5113 / 1000)
def cleanWidth5 : Q := (481 / 250)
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
    ((cap - entry5Raw) : Q) = ((39170561 / 2930895000) : Q) := by decide +kernel

theorem entry5Guards :
    ((((((2 * entryWidth5) - (bridgeParent5 + bridgeHeight5)) * b) - entry5Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth5) - (bridgeParent5 + bridgeHeight5)) * b) - (bridgeLoss5 / bridgeParent4)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth5 * b) * (bridgeDegree5 ^ 2)))) - 33) / (32 * (bridgeDegree5 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth5 * b) / bridgeDegree5) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree5) / 25) - entry5Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree5) / 12) - entry5Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth5 : Q) > (bridgeHeight5 : Q) := by decide +kernel

def cleanup5Point : Q := ((((bridgeDegree5 * cleanWidth5) / 3) + bridgeLoss5) / 1)
def cleanup5Joint : Q := (cleanup5Point + (bridgeLoss5 / bridgeParent4))
def cleanup5Raw : Q := (pad + cleanup5Joint)
theorem cleanup5RawPrice :
    (cleanup5Raw : Q) < (cap : Q) ∧
    ((cap - cleanup5Raw) : Q) = ((44509051 / 3145725000) : Q) := by decide +kernel

theorem cleanup5Guards :
    ((((((2 * cleanWidth5) - bridgeHeight5) * b) - cleanup5Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth5) - bridgeHeight5) * b) - (bridgeLoss5 / bridgeParent4)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth5 * b) * (bridgeDegree5 ^ 2)))) - 33) / (32 * (bridgeDegree5 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth5 * b) / bridgeDegree5) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree5) / 25) - cleanup5Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree5) / 12) - cleanup5Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth5 : Q) > (1 : Q) := by decide +kernel

theorem bridgeEnds :
    (bridgeParent5 : Q) = (v : Q) := by decide +kernel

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
  cleanup5Raw]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 30 ∧
    (charges.filter (fun p => decide (p < cap))).max? = some nearRaw := by decide +kernel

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
#print axioms cleanup1RawPrice
#print axioms cleanup1Guards
#print axioms bridgeOrder2
#print axioms entry2RawPrice
#print axioms entry2Guards
#print axioms cleanup2RawPrice
#print axioms cleanup2Guards
#print axioms bridgeOrder3
#print axioms entry3RawPrice
#print axioms entry3Guards
#print axioms cleanup3RawPrice
#print axioms cleanup3Guards
#print axioms bridgeOrder4
#print axioms entry4RawPrice
#print axioms entry4Guards
#print axioms cleanup4RawPrice
#print axioms cleanup4Guards
#print axioms bridgeOrder5
#print axioms entry5RawPrice
#print axioms entry5Guards
#print axioms cleanup5RawPrice
#print axioms cleanup5Guards
#print axioms bridgeEnds
#print axioms roundMaximum
end Round16
