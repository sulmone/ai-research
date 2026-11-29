import Ledger

open Ledger
namespace Round13
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (504473933870451 / 250000000000000)
def b : Q := (414445348250881601 / 500000000000000000)
def k : Q := (30057728906003901 / 25000000000000000)
def t : Q := (594716249206336031 / 1000000000000000000)
def xi : Q := (1 / 10000000000000000000)
def scalar : Q := (70710678118654752441 / 100000000000000000000)
def trials : Q := (70710678118654752441 / 100000000000000000000)
def m : Q := 288230376151711744
def grid : Q := 1000000000000000000000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def degree1 : Q := ((2 * (1 + (1 / baseCeiling))) / ((3 * b) * j))
def tierWidth1 : Q := ((3 * j) / (2 * degree1))
def ceiling1 : Q := (300541102367802682802203 / 250000000000000000000000)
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
def ceiling2 : Q := (722106382287078039905983 / 500000000000000000000000)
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
def ceiling3 : Q := (1681344979357912839761211 / 1000000000000000000000000)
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
def ceiling4 : Q := (468035987291970477884707 / 250000000000000000000000)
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
def ceiling5 : Q := (2002789402028598608582477 / 1000000000000000000000000)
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
def ceiling6 : Q := (1041334915724343931100637 / 500000000000000000000000)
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
def ceiling7 : Q := (2128175518255725312652463 / 1000000000000000000000000)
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
def ceiling8 : Q := (4306119555051795705077 / 2000000000000000000000)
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
def ceiling9 : Q := (54159091630108169489723 / 25000000000000000000000)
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
def ceiling10 : Q := (2173390548506229695186169 / 1000000000000000000000000)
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
def ceiling11 : Q := (1088539124294881018346849 / 500000000000000000000000)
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
def ceiling12 : Q := (435801404503826788686407 / 200000000000000000000000)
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
def ceiling13 : Q := (1090007022421135929626707 / 500000000000000000000000)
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
def ceiling14 : Q := (436107866148044228030481 / 200000000000000000000000)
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
def ceiling15 : Q := (87232527995318062426439 / 40000000000000000000000)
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
def ceiling16 : Q := (2180955951598489420515879 / 1000000000000000000000000)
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
def ceiling17 : Q := (87241213993699537266609 / 40000000000000000000000)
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
def ceiling18 : Q := (1090534560750833456942683 / 500000000000000000000000)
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
def ceiling19 : Q := (2181089326119346625434937 / 1000000000000000000000000)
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
def ceiling20 : Q := (1090549927459183880861641 / 500000000000000000000000)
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
def ceiling21 : Q := (1090552670756275181334441 / 500000000000000000000000)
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
def ceiling22 : Q := (2181108200581672194898591 / 1000000000000000000000000)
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
def ceiling23 : Q := (54527742261030820117493 / 25000000000000000000000)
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
def ceiling24 : Q := (54527761670132010087127 / 25000000000000000000000)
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
def ceiling25 : Q := (2181110871367375346437651 / 1000000000000000000000000)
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
def ceiling26 : Q := (545277770545993523644079 / 250000000000000000000000)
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
def ceiling27 : Q := (272638899005014128797591 / 125000000000000000000000)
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
def ceiling28 : Q := (6815972654018555252407 / 3125000000000000000000)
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
def ceiling29 : Q := (68159727472394570240743 / 31250000000000000000000)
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
def ceiling30 : Q := (1090555647330669985278691 / 500000000000000000000000)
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
def ceiling31 : Q := (1090555651380829952866459 / 500000000000000000000000)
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
def ceiling32 : Q := (2181111306982720758595169 / 1000000000000000000000000)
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
def ceiling33 : Q := (2181111309182307293095207 / 1000000000000000000000000)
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
def ceiling34 : Q := (1090555655164253760670331 / 500000000000000000000000)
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
def ceiling35 : Q := (2181111310925790211174353 / 1000000000000000000000000)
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
def ceiling36 : Q := (436222262247406609734379 / 200000000000000000000000)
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
def ceiling37 : Q := (1090555655699610540213779 / 500000000000000000000000)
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
def ceiling38 : Q := (436222262296747389088533 / 200000000000000000000000)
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
def ceiling39 : Q := (54527782788194449920401 / 25000000000000000000000)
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
def ceiling40 : Q := (2181111311550727702242911 / 1000000000000000000000000)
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
def ceiling41 : Q := (218111131156268674869491 / 100000000000000000000000)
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
def ceiling42 : Q := (1090555655784459292163813 / 500000000000000000000000)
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
def ceiling43 : Q := (1090555655786082990821931 / 500000000000000000000000)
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
def ceiling44 : Q := (218111131157385819401129 / 100000000000000000000000)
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
def ceiling45 : Q := (436222262314948000510889 / 200000000000000000000000)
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
def ceiling46 : Q := (2181111311575199511255449 / 1000000000000000000000000)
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
def ceiling47 : Q := (272638913946929870042201 / 125000000000000000000000)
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
def ceiling48 : Q := (87244452463022549471373 / 40000000000000000000000)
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
def ceiling49 : Q := (436222262315125751509159 / 200000000000000000000000)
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
def ceiling50 : Q := (545277827893915659934243 / 250000000000000000000000)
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
def ceiling51 : Q := (218111131157568029568029 / 100000000000000000000000)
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
def ceiling52 : Q := (1090555655787844748078849 / 500000000000000000000000)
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
def ceiling53 : Q := (17039932121685111644597 / 7812500000000000000000)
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
def ceiling54 : Q := (436222262315139357767033 / 200000000000000000000000)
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
def ceiling55 : Q := (218111131157569809070833 / 100000000000000000000000)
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
def ceiling56 : Q := (2181111311575698769111881 / 1000000000000000000000000)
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
def ceiling57 : Q := (27263891394696239032833 / 12500000000000000000000)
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
def ceiling58 : Q := (2181111311575699306842487 / 1000000000000000000000000)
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
def ceiling59 : Q := (2181111311575699402837003 / 1000000000000000000000000)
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
def ceiling60 : Q := (2181111311575699452859557 / 1000000000000000000000000)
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
def ceiling61 : Q := (2181111311575699478926211 / 1000000000000000000000000)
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
def ceiling62 : Q := (1090555655787849746254747 / 500000000000000000000000)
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
def ceiling63 : Q := (545277827893924874896929 / 250000000000000000000000)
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
def ceiling64 : Q := (2181111311575699503276163 / 1000000000000000000000000)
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

def v : Q := ceiling64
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
    ((cap - nearRaw) : Q) = ((1714919054972184285090606421622377116998099769157191564686820257456593981820168731 / 3562905568705312471488458142366759216874943614043657211299486774583287296819200000000000000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((121843680870823513161267056003370836522176227681108543244726945729141710667 / 673231538948779296425932173492772473329296135421952000000000000000000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((85329695065767769610726417852708511833815073522815309 / 373718577722381315689943555853765030000000000000000000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((226443092311333613351527727320128611336193850892577959017162705319508773180373027372217480107989304022213323418331 / 1476629639207078589983378402848916299048401960113793270805724133579578591199993861950563103539200000000000000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((594502519490020399 / 500000000000000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((90028585619569399 / 250000000000000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((90028585619569399 / 250000000000000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((529305312562895593 / 1700000000000000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((504473933870451 / 250000000000000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((594502519490020399 / 500000000000000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((90028585619569399 / 250000000000000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((11890050389800407979 / 10000000000000000000) : Q) := by decide +kernel

def farHi : Q := (47577299936507 / 250000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((3355136164758832431 / 20000000000000000000) : Q) := by decide +kernel

def topHi : Q := (42052789269563 / 125000000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((543933462957642582927461018746717 / 6250000000000000000000000000000000) : Q) := by decide +kernel

def s : Q := 288230376151711743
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
    ((cap - privateScreens) : Q) = ((52349189513524019588527015469221487215695536800330840883315448910895549992966460711910983897 / 211559047436866455643713709881709281473569038723925404777503563973866291200000000000000000000000000000000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((6620814810252367921484238134459050863204448396619771454626718577490940134646404325760568037877 / 26444880929608306955464213735213660184196129840490675597187945496733286400000000000000000000000000000000000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def sweep : Q := (v * b)
theorem sweepPrice :
    (sweep : Q) < (cap : Q) ∧
    ((cap - sweep) : Q) = ((104996430640974093213962161283447481423037 / 500000000000000000000000000000000000000000) : Q) := by decide +kernel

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
  sweep]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 64 ∧
    (charges.filter (fun p => decide (p < cap))).max? = some privateScreens := by decide +kernel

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
#print axioms sweepPrice
#print axioms roundMaximum
end Round13
