import Ledger

open Ledger
namespace Round15
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (998195229059003 / 500000000000000)
def b : Q := (764880344994701403204607 / 1000000000000000000000000)
def k : Q := (1177128874171770157207357 / 1000000000000000000000000)
def t : Q := (112648691449590365382037 / 200000000000000000000000)
def xi : Q := (1 / 1000000000000000000000)
def scalar : Q := (707106781186547524401 / 1000000000000000000000)
def trials : Q := (707106781186547524401 / 1000000000000000000000)
def m : Q := 36893488147419103232
def grid : Q := 100000000000000000000000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def degree1 : Q := ((2 * (1 + (1 / baseCeiling))) / ((3 * b) * j))
def tierWidth1 : Q := ((3 * j) / (2 * degree1))
def ceiling1 : Q := (25000000000000002962843059 / 25000000000000000000000000)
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
def ceiling2 : Q := (100000000000000027317821729 / 100000000000000000000000000)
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
def ceiling3 : Q := (100000000000000047502071717 / 100000000000000000000000000)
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
def ceiling4 : Q := (100000000000000073843214057 / 100000000000000000000000000)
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
def ceiling5 : Q := (25000000000000027054828313 / 25000000000000000000000000)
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
def ceiling6 : Q := (12500000000000019135163531 / 12500000000000000000000000)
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
def ceiling7 : Q := (50000000000000105813879449 / 50000000000000000000000000)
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
def ceiling8 : Q := (100000000000000288032896119 / 100000000000000000000000000)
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
def ceiling9 : Q := (50000000000000193872117609 / 50000000000000000000000000)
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
def ceiling10 : Q := (5000000000000025893548577 / 5000000000000000000000000)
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
def ceiling11 : Q := (6250000000000042980678137 / 6250000000000000000000000)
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
def ceiling12 : Q := (50000000000000454655824251 / 50000000000000000000000000)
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
def ceiling13 : Q := (100000000000001198534433453 / 100000000000000000000000000)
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
def ceiling14 : Q := (25000000000000393995035599 / 25000000000000000000000000)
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
def ceiling15 : Q := (5000000000000103427990487 / 5000000000000000000000000)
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
def ceiling16 : Q := (20000000000000542278652697 / 20000000000000000000000000)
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
def ceiling17 : Q := (50000000000001775156545183 / 50000000000000000000000000)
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
def ceiling18 : Q := (50000000000002322566198363 / 50000000000000000000000000)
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
def ceiling19 : Q := (2000000000000121478186983 / 2000000000000000000000000)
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
def ceiling20 : Q := (12500000000000992314068383 / 12500000000000000000000000)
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
def ceiling21 : Q := (50000000000005185942012959 / 50000000000000000000000000)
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
def ceiling22 : Q := (3125000000000423359928963 / 3125000000000000000000000)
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
def ceiling23 : Q := (100000000000017691829226279 / 100000000000000000000000000)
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
def ceiling24 : Q := (100000000000023100298660183 / 100000000000000000000000000)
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
def ceiling25 : Q := (25000000000007539634449057 / 25000000000000000000000000)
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
def ceiling26 : Q := (6250000000002460611455629 / 6250000000000000000000000)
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
def ceiling27 : Q := (50000000000025695388166353 / 50000000000000000000000000)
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
def ceiling28 : Q := (12500000000008384823353477 / 12500000000000000000000000)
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
def ceiling29 : Q := (100000000000087551720557903 / 100000000000000000000000000)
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
def ceiling30 : Q := (100000000000114269866143649 / 100000000000000000000000000)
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
def ceiling31 : Q := (100000000000149137967576107 / 100000000000000000000000000)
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
def ceiling32 : Q := (100000000000194642042460421 / 100000000000000000000000000)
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
def ceiling33 : Q := (100000000000254026429507917 / 100000000000000000000000000)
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
def ceiling34 : Q := (20000000000066305020525221 / 20000000000000000000000000)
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
def ceiling35 : Q := (4000000000017306541751343 / 4000000000000000000000000)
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
def ceiling36 : Q := (12500000000070581587188691 / 12500000000000000000000000)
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
def ceiling37 : Q := (100000000000736903095102157 / 100000000000000000000000000)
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
def ceiling38 : Q := (50000000000480847902225711 / 50000000000000000000000000)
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
def ceiling39 : Q := (25000000000313764510674277 / 25000000000000000000000000)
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
def ceiling40 : Q := (10000000000163790588094519 / 10000000000000000000000000)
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
def ceiling41 : Q := (100000000002137535513331557 / 100000000000000000000000000)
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
def ceiling42 : Q := (50000000001394784707290007 / 50000000000000000000000000)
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
def ceiling43 : Q := (100000000003640496142733047 / 100000000000000000000000000)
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
def ceiling44 : Q := (50000000002375492434652993 / 50000000000000000000000000)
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
def ceiling45 : Q := (12500000000775026369430801 / 12500000000000000000000000)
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
def ceiling46 : Q := (100000000008091500977997623 / 100000000000000000000000000)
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
def ceiling47 : Q := (50000000005279849841594733 / 50000000000000000000000000)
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
def ceiling48 : Q := (12500000001722598014408019 / 12500000000000000000000000)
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
def ceiling49 : Q := (100000000017984410385885797 / 100000000000000000000000000)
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
def ceiling50 : Q := (50000000011735143820450867 / 50000000000000000000000000)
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
def ceiling51 : Q := (100000000030629546651620747 / 100000000000000000000000000)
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
def ceiling52 : Q := (2500000000999315664082697 / 2500000000000000000000000)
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
def ceiling53 : Q := (5000000002608283403179523 / 5000000000000000000000000)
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
def ceiling54 : Q := (25000000017019501930531459 / 25000000000000000000000000)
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
def ceiling55 : Q := (25000000022211039935367001 / 25000000000000000000000000)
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
def ceiling56 : Q := (100000000115944704278928941 / 100000000000000000000000000)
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
def ceiling57 : Q := (100000000151311849495194843 / 100000000000000000000000000)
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
def ceiling58 : Q := (4000000007898687746662159 / 4000000000000000000000000)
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
def ceiling59 : Q := (100000000257701509489378903 / 100000000000000000000000000)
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
def ceiling60 : Q := (50000000168154684396298619 / 50000000000000000000000000)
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
def ceiling61 : Q := (12500000054861916983780519 / 12500000000000000000000000)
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
def ceiling62 : Q := (100000000572773560325224069 / 100000000000000000000000000)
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
def ceiling63 : Q := (25000000186872314871430239 / 25000000000000000000000000)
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
def ceiling64 : Q := (20000000195099854179907131 / 20000000000000000000000000)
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
def ceiling65 : Q := (50000000636530098367655499 / 50000000000000000000000000)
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
def ceiling66 : Q := (50000000830693731364610683 / 50000000000000000000000000)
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
def ceiling67 : Q := (20000000433633585973499493 / 20000000000000000000000000)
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
def ceiling68 : Q := (20000000565906780886101977 / 20000000000000000000000000)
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
def ceiling69 : Q := (25000000923159822138132229 / 25000000000000000000000000)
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
def ceiling70 : Q := (100000004819021544480272397 / 100000000000000000000000000)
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
def ceiling71 : Q := (50000003144494586029453337 / 50000000000000000000000000)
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
def ceiling72 : Q := (50000004103673757534773297 / 50000000000000000000000000)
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
def ceiling73 : Q := (100000010710871130697467797 / 100000000000000000000000000)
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
def ceiling74 : Q := (125000017472569350517887 / 125000000000000000000000)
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
def ceiling75 : Q := (100000018241843207601550753 / 100000000000000000000000000)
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
def ceiling76 : Q := (4000000952249293708287151 / 4000000000000000000000000)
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
def ceiling77 : Q := (1250000388349381742528169 / 1250000000000000000000000)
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
def ceiling78 : Q := (100000040544740624724902899 / 100000000000000000000000000)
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
def ceiling79 : Q := (100000052912274088878807447 / 100000000000000000000000000)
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
def ceiling80 : Q := (2500001726308106084750107 / 2500000000000000000000000)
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
def ceiling81 : Q := (100000090115633480748100509 / 100000000000000000000000000)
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
def ceiling82 : Q := (100000117603956580898901731 / 100000000000000000000000000)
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
def ceiling83 : Q := (25000038369282243351160429 / 25000000000000000000000000)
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
def ceiling84 : Q := (5000010014639633441982597 / 5000000000000000000000000)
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
def ceiling85 : Q := (20000052277748055766298501 / 20000000000000000000000000)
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
def ceiling86 : Q := (12500042640109363048357391 / 12500000000000000000000000)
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
def ceiling87 : Q := (100000445173746891347560333 / 100000000000000000000000000)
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
def ceiling88 : Q := (20000116193159899703796803 / 20000000000000000000000000)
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
def ceiling89 : Q := (10000075817820206020378159 / 10000000000000000000000000)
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
def ceiling90 : Q := (50000494722475261474722329 / 50000000000000000000000000)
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
def ceiling91 : Q := (25000322813348961275780583 / 25000000000000000000000000)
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
def ceiling92 : Q := (1000016851193341615656121 / 1000000000000000000000000)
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
def ceiling93 : Q := (12500274890039726379988661 / 12500000000000000000000000)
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
def ceiling94 : Q := (100002869896300767204123191 / 100000000000000000000000000)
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
def ceiling95 : Q := (6250234078744102288696941 / 6250000000000000000000000)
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
def ceiling96 : Q := (100004887601814970066029707 / 100000000000000000000000000)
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
def ceiling97 : Q := (50003189166528073049840777 / 50000000000000000000000000)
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
def ceiling98 : Q := (50004161839577652297349761 / 50000000000000000000000000)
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
def ceiling99 : Q := (100010862236292046880335169 / 100000000000000000000000000)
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
def ceiling100 : Q := (625088592644509642178567 / 625000000000000000000000)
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
def ceiling101 : Q := (100018497322047052675010359 / 100000000000000000000000000)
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
def ceiling102 : Q := (25006034352702807469932041 / 25000000000000000000000000)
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
def ceiling103 : Q := (50015748176173295654361469 / 50000000000000000000000000)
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
def ceiling104 : Q := (25010274338490074247402923 / 25000000000000000000000000)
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
def ceiling105 : Q := (10005362244556167977749781 / 10000000000000000000000000)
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
def ceiling106 : Q := (25017490095882478322312107 / 25000000000000000000000000)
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
def ceiling107 : Q := (50045634393635606220897261 / 50000000000000000000000000)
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
def ceiling108 : Q := (50059527292593390907480647 / 50000000000000000000000000)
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
def ceiling109 : Q := (100155277906834507091538077 / 100000000000000000000000000)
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
def ceiling110 : Q := (25050621453925954754910329 / 25000000000000000000000000)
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
def ceiling111 : Q := (100263983707948829162495769 / 100000000000000000000000000)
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
def ceiling112 : Q := (100344053720137844648455447 / 100000000000000000000000000)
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
def ceiling113 : Q := (25112057723203826650550163 / 25000000000000000000000000)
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
def ceiling114 : Q := (6286478045409720153165613 / 6250000000000000000000000)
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
def ceiling115 : Q := (50379732705830718378491213 / 50000000000000000000000000)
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
def ceiling116 : Q := (50493689576368939377846391 / 50000000000000000000000000)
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
def ceiling117 : Q := (101282233593006850235561413 / 100000000000000000000000000)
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
def ceiling118 : Q := (101662699216006168572904547 / 100000000000000000000000000)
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
def ceiling119 : Q := (12768998658121737737177423 / 12500000000000000000000000)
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
def ceiling120 : Q := (51389261722240095861526013 / 50000000000000000000000000)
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
def ceiling121 : Q := (51788191795604924960311079 / 50000000000000000000000000)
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
def ceiling122 : Q := (104585309793664946800604097 / 100000000000000000000000000)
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
def ceiling123 : Q := (21169974016769709486282983 / 20000000000000000000000000)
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
def ceiling124 : Q := (107417330119214371947568363 / 100000000000000000000000000)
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
def ceiling125 : Q := (27333428842583886633945693 / 25000000000000000000000000)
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
def ceiling126 : Q := (55818852655251344066642509 / 50000000000000000000000000)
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
def ceiling127 : Q := (114352458380459459101098321 / 100000000000000000000000000)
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
def ceiling128 : Q := (58738156449890656045892587 / 50000000000000000000000000)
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
def ceiling129 : Q := (120974413944337745642733711 / 100000000000000000000000000)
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
def ceiling130 : Q := (124774210791824807188767469 / 100000000000000000000000000)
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
def ceiling131 : Q := (128767712604576348299631767 / 100000000000000000000000000)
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
def ceiling132 : Q := (16602726806282566456402419 / 12500000000000000000000000)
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
def ceiling133 : Q := (4274849293072656343764309 / 3125000000000000000000000)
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
def ceiling134 : Q := (70278696545039310752340711 / 50000000000000000000000000)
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
def ceiling135 : Q := (144005129942041716486480403 / 100000000000000000000000000)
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
def ceiling136 : Q := (1176570523524001575655897 / 800000000000000000000000)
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
def ceiling137 : Q := (7486314120041384634328359 / 5000000000000000000000000)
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
def ceiling138 : Q := (75986256971557352844475131 / 50000000000000000000000000)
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
def ceiling139 : Q := (153835969676590590182810187 / 100000000000000000000000000)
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
def ceiling140 : Q := (38839212225828852747426207 / 25000000000000000000000000)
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
def ceiling141 : Q := (156581679520707654537805541 / 100000000000000000000000000)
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
def ceiling142 : Q := (31511506710120706287964211 / 20000000000000000000000000)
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
def ceiling143 : Q := (31665675667215819957898173 / 20000000000000000000000000)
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
def ceiling144 : Q := (39733291367584348066299641 / 25000000000000000000000000)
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
def ceiling145 : Q := (79702573348974105437323003 / 50000000000000000000000000)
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
def ceiling146 : Q := (159771956081057879857847781 / 100000000000000000000000000)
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
def ceiling147 : Q := (160056108634853328865326203 / 100000000000000000000000000)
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

def v : Q := (522013795015699001305869 / 200000000000000000000000)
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
    ((cap - nearRaw) : Q) = ((893529594399422210983715403998523796189990456720037323128626367224901487306829433290564109106925963 / 22101216971511899872841306623024181094956732105300299951820245713056870591078146729637314560000000000000000000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((25174066358231861839871190906886382971771694036205140161689719933277072530045844291329917198451 / 124565707701314214817389325223222034583473625079573413321780368506880000000000000000000000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((10726604869419034960265849434794468857105697624773949317201436223022085361 / 43217411490226944759600784675975677426124641297552000000000000000000000000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((312760828537376759149985996121890739490103911039499072361862290139319082244370380475475890279249334472227189169548592524963706773942110201 / 2204972147213839788120623009064667636667815849580163120154515280621705272533716410233969101503630454160247352197120000000000000000000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((1231510113123304596795393 / 1000000000000000000000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((233314884064301596795393 / 500000000000000000000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((233314884064301596795393 / 500000000000000000000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((1433565142638310577567751 / 3400000000000000000000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((998195229059003 / 500000000000000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((1231510113123304596795393 / 1000000000000000000000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((233314884064301596795393 / 500000000000000000000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((1231510113123304596794393 / 1000000000000000000000000) : Q) := by decide +kernel

def farHi : Q := (36047581263869 / 200000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((7804230624565384024863507 / 32000000000000000000000000) : Q) := by decide +kernel

def topHi : Q := (159309307231593 / 500000000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((125870544020359216105245919098197621 / 750000000000000000000000000000000000) : Q) := by decide +kernel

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
    ((cap - privateScreens) : Q) = ((1256675798347103188705335322084046048055208131379231600990207770300859705850275958144016416959151089589505099475031 / 31090252120831812528413877220849333293042799417711530575360357609035468917196970577100800000000000000000000000000000000000000000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((1257347050480709287082303818399664960380523912735468117967412698133929553861115458310918837522275647233761900931159 / 31090252120831812528413877220849333293042799417711530575360357609035468917196970577100800000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def sweep : Q := (v * b)
theorem sweepPrice :
    (sweep : Q) < (cap : Q) ∧
    ((cap - sweep) : Q) = ((8086432589879640148005603061517 / 200000000000000000000000000000000000000000000000) : Q) := by decide +kernel

def bridgeParent1 : Q := (522013795015699001305869 / 200000000000000000000000)
def bridgeDegree1 : Q := (21 / 20)
def bridgeHeight1 : Q := (3 / 2)
def entryWidth1 : Q := (29 / 10)
def cleanWidth1 : Q := (31 / 20)
def bridgeLoss1 : Q := (1 / ((3 * bridgeDegree1) * b))
theorem bridgeOrder1 :
    (1 : Q) < (bridgeHeight1 : Q) ∧
    (bridgeHeight1 : Q) < (ceiling147 : Q) ∧
    (ceiling147 : Q) < (bridgeParent1 : Q) ∧
    (bridgeParent1 : Q) < (entryWidth1 : Q) ∧
    (cleanWidth1 : Q) > (bridgeHeight1 : Q) ∧
    (b : Q) > ((bridgeLoss1 / ceiling147) : Q) ∧
    (((15 * (bridgeDegree1 ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def entry1Point : Q := ((((bridgeDegree1 * entryWidth1) / 3) + bridgeLoss1) / bridgeHeight1)
def entry1Joint : Q := (entry1Point + (bridgeLoss1 / ceiling147))
def entry1Raw : Q := (pad + entry1Joint)
theorem entry1RawPrice :
    (entry1Raw : Q) < (cap : Q) ∧
    ((cap - entry1Raw) : Q) = ((435774825238789249004872404646535884113039179569029411027359182276284741217 / 23138092830724707859873943366170605815587104801854769000000000000000000000000) : Q) := by decide +kernel

theorem entry1Guards :
    ((((((2 * entryWidth1) - (bridgeParent1 + bridgeHeight1)) * b) - entry1Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * entryWidth1) - (bridgeParent1 + bridgeHeight1)) * b) - (bridgeLoss1 / ceiling147)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((entryWidth1 * b) * (bridgeDegree1 ^ 2)))) - 33) / (32 * (bridgeDegree1 ^ 3))) : Q) > (0 : Q) ∧
    (((entryWidth1 * b) / bridgeDegree1) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree1) / 25) - entry1Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree1) / 12) - entry1Joint) - xi) : Q) > (0 : Q) ∧
    (entryWidth1 : Q) > (bridgeHeight1 : Q) := by decide +kernel

def cleanup1Point : Q := ((((bridgeDegree1 * cleanWidth1) / 3) + bridgeLoss1) / 1)
def cleanup1Joint : Q := (cleanup1Point + (bridgeLoss1 / ceiling147))
def cleanup1Raw : Q := (pad + cleanup1Joint)
theorem cleanup1RawPrice :
    (cleanup1Raw : Q) < (cap : Q) ∧
    ((cap - cleanup1Raw) : Q) = ((5381165724824671580393159993773949699010196938908109817894590194861662559 / 367271314773408061267840370891596917707731822251663000000000000000000000000) : Q) := by decide +kernel

theorem cleanup1Guards :
    ((((((2 * cleanWidth1) - bridgeHeight1) * b) - cleanup1Joint) - (2 * xi)) : Q) > (0 : Q) ∧
    (((((2 * cleanWidth1) - bridgeHeight1) * b) - (bridgeLoss1 / ceiling147)) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((cleanWidth1 * b) * (bridgeDegree1 ^ 2)))) - 33) / (32 * (bridgeDegree1 ^ 3))) : Q) > (0 : Q) ∧
    (((cleanWidth1 * b) / bridgeDegree1) : Q) > (0 : Q) ∧
    (((((36 * bridgeDegree1) / 25) - cleanup1Point) - xi) : Q) > (0 : Q) ∧
    (((((25 * bridgeDegree1) / 12) - cleanup1Joint) - xi) : Q) > (0 : Q) ∧
    (cleanWidth1 : Q) > (1 : Q) := by decide +kernel

theorem bridgeEnds :
    (bridgeParent1 : Q) = (v : Q) := by decide +kernel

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
  entry1Raw,
  cleanup1Raw]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 147 ∧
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
#print axioms bridgeOrder1
#print axioms entry1RawPrice
#print axioms entry1Guards
#print axioms cleanup1RawPrice
#print axioms cleanup1Guards
#print axioms bridgeEnds
#print axioms roundMaximum
end Round15
