import Ledger

open Ledger
namespace Round20
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def cap : Q := (1946427657089792817269 / 1000000000000000000000)
def b : Q := (842642213371009990601261 / 1000000000000000000000000)
def k : Q := (101366829804479499677337 / 100000000000000000000000)
def t : Q := (738131251976306480604599 / 1000000000000000000000000)
def xi : Q := (1 / 10000000000000000000000)
def scalar : Q := (707106781186547524401 / 1000000000000000000000)
def trials : Q := (707106781186547524401 / 1000000000000000000000)
def m : Q := 36893488147419103232
def grid : Q := 10000000000000000000000000
def j : Q := ((cap - b) - (2 * xi))
def baseCeiling : Q := 1
def v : Q := 36893488147419103232
def ratio : Q := (7 / 10)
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
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) > (0 : Q) ∧
    (((15 - (33 * x)) / 32) : Q) > (0 : Q) ∧
    (((2 * h) - ((2 + shrink) * x)) : Q) > (0 : Q) ∧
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
    ((cap - nearRaw) : Q) = ((237590730718118739692426135166656102912666149812741863253533021482077463 / 251947768614449055439921700032144879381337746466768330328746911334400000000000000000000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((221825032053844567281167034744405276164803587346236380059552471457102166499580380424115552617273 / 1890775842288570523835409808061365579580339701551780659148131559014400000000000000000000000000000) : Q) := by decide +kernel

def topRaw : Q := ((pad + topPoint) + rho)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((414064379699783111687996958370981060985783889040973970735909037154079383 / 1793735366405830459379955562459264993094631761097000000000000000000000000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((7337586907928361811069278593950823912195236929219713180375310603253203797398490445268572242442529 / 636905476197499305351932205242927344053241026732118147954473249689022841127097981935498035200000000000000000000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((1103785443718782826667739 / 1000000000000000000000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((130571615173886418033239 / 500000000000000000000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((130571615173886418033239 / 500000000000000000000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((719358540508225644505773 / 3400000000000000000000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((1946427657089792817269 / 1000000000000000000000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((1103785443718782826667739 / 1000000000000000000000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((130571615173886418033239 / 500000000000000000000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((1103785443718782826667639 / 1000000000000000000000000) : Q) := by decide +kernel

def farHi : Q := (247025965145651 / 1000000000000000)
theorem farBracket :
    ((farHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((farHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ ((((2 * shrink) * x) / (3 * k)) : Q) ∧
    ((((2 * shrink) * x) / (3 * k)) : Q) < ((farHi ^ 2) : Q) := by decide +kernel

def farTest : Q := ((pad + farPoint) + ((201 / 100) * farHi))
theorem farTestPrice :
    (farTest : Q) < (cap : Q) ∧
    ((cap - farTest) : Q) = ((1100031527035631594106979 / 16000000000000000000000000) : Q) := by decide +kernel

def topHi : Q := (27292771106819 / 62500000000000)
theorem topBracket :
    ((topHi - (1 / (10 ^ 15))) : Q) ≥ (0 : Q) ∧
    (((topHi - (1 / (10 ^ 15))) ^ 2) : Q) ≤ (((2 * x) / (3 * k)) : Q) ∧
    (((2 * x) / (3 * k)) : Q) < ((topHi ^ 2) : Q) := by decide +kernel

def topTest : Q := ((pad + topPoint) + (price * topHi))
theorem topTestPrice :
    (topTest : Q) < (cap : Q) ∧
    ((cap - topTest) : Q) = ((770293411456340637350204990067067 / 218750000000000000000000000000000000) : Q) := by decide +kernel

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
    ((cap - privateScreens) : Q) = ((1783113258680634282210020002329361495591272059579636859948876742549934126603005153190499688253072924149414772773 / 6674352390198168423235023966264542895654886164432927546055699659442733381431976804745216000000000000000000000000000000000000000000000) : Q) := by decide +kernel

def shapeDraws : Q := (offset + (((s * mass) + lastMass) / 3))
theorem shapeDrawsPrice :
    (shapeDraws : Q) < (cap : Q) ∧
    ((cap - shapeDraws) : Q) = ((190629206936102047013663266827357718864259896116884410870395262501448197695637912031081086305305483889066165288997 / 6674352390198168423235023966264542895654886164432927546055699659442733381431976804745216000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem allOccupiedBands (i : Q) :
    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by
  unfold privateScreens mass
  ring
theorem lastBand :
    (((offset + (lastMass / 3)) + (price * t)) : Q) = (privateScreens : Q) := by decide +kernel

def splitBatch : Q := 0
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((1946427657089792817269 / 1000000000000000000000) : Q) := by decide +kernel

def ka : Q := (4 / ((3 * b) * j))
def ra : Q := (1 / ((3 * ka) * b))
theorem bankGuards :
    (b : Q) > (ra : Q) ∧
    (((15 * (ka ^ 3)) / 4) : Q) > (1 : Q) := by decide +kernel

def boxWidth1 : Q := ((3 * (((j - ra) * baseCeiling) - ra)) / ka)
def parent1 : Q := (2000000000000000000086053 / 2000000000000000000000000)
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
def parent2 : Q := (400000000000000000076843 / 400000000000000000000000)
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
def parent3 : Q := (10000000000000000007086531 / 10000000000000000000000000)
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
def parent4 : Q := (5000000000000000012492069 / 5000000000000000000000000)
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
def parent5 : Q := (1000000000000000008699693 / 1000000000000000000000000)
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
def parent6 : Q := (62500000000000001886643 / 62500000000000000000000)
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
def parent7 : Q := (10000000000000001046344383 / 10000000000000000000000000)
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
def parent8 : Q := (5000000000000001812936131 / 5000000000000000000000000)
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
def parent9 : Q := (2500000000000003140897011 / 2500000000000000000000000)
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
def parent10 : Q := (10000000000000043531566351 / 10000000000000000000000000)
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
def parent11 : Q := (2000000000000030166285903 / 2000000000000000000000000)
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
def parent12 : Q := (10000000000000522610966459 / 10000000000000000000000000)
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
def parent13 : Q := (5000000000000905388429911 / 5000000000000000000000000)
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
def parent14 : Q := (5000000000003137048868329 / 5000000000000000000000000)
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
def parent15 : Q := (5000000000010869450941789 / 5000000000000000000000000)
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
def parent16 : Q := (80000000000602578880069 / 80000000000000000000000)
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
def parent17 : Q := (10000000000260981806928329 / 10000000000000000000000000)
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
def parent18 : Q := (2000000000180853344106301 / 2000000000000000000000000)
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
def parent19 : Q := (5000000001566581041046621 / 5000000000000000000000000)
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
def parent20 : Q := (500000000542799176881011 / 500000000000000000000000)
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
def parent21 : Q := (156250000587726828948383 / 156250000000000000000000)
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
def parent22 : Q := (500000006516461121155303 / 500000000000000000000000)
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
def parent23 : Q := (5000000225786578537951573 / 5000000000000000000000000)
theorem idealStep23 :
    (parent22 : Q) < (parent23 : Q) ∧
    (parent23 : Q) = ((min v ((down (grid * (min (boxWidth23 - xi) ((2 * boxWidth23) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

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
    ((((((2 * boxWidth23) - parent23) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth24 : Q := ((3 * (((j - ra) * parent23) - ra)) / ka)
def parent24 : Q := (10000001564640012424469197 / 10000000000000000000000000)
theorem idealStep24 :
    (parent23 : Q) < (parent24 : Q) ∧
    (parent24 : Q) = ((min v ((down (grid * (min (boxWidth24 - xi) ((2 * boxWidth24) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint24 : Q := ((((ka * boxWidth24) / 3) + ra) / parent23)
def boxRaw24 : Q := ((pad + boxPoint24) + ra)
theorem boxRaw24Price :
    (boxRaw24 : Q) = (cap : Q) ∧
    ((cap - boxRaw24) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards24 :
    (parent24 : Q) < (boxWidth24 : Q) ∧
    ((boxPoint24 + ra) : Q) = (j : Q) ∧
    (boxWidth24 : Q) < ((2 * parent23) : Q) ∧
    (((8 * b) * parent23) : Q) > ((2 * boxPoint24) : Q) ∧
    ((boxPoint24 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth24 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth24) - parent24) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth25 : Q := ((3 * (((j - ra) * parent24) - ra)) / ka)
def parent25 : Q := (2500001355316591630175793 / 2500000000000000000000000)
theorem idealStep25 :
    (parent24 : Q) < (parent25 : Q) ∧
    (parent25 : Q) = ((min v ((down (grid * (min (boxWidth25 - xi) ((2 * boxWidth25) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint25 : Q := ((((ka * boxWidth25) / 3) + ra) / parent24)
def boxRaw25 : Q := ((pad + boxPoint25) + ra)
theorem boxRaw25Price :
    (boxRaw25 : Q) = (cap : Q) ∧
    ((cap - boxRaw25) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards25 :
    (parent25 : Q) < (boxWidth25 : Q) ∧
    ((boxPoint25 + ra) : Q) = (j : Q) ∧
    (boxWidth25 : Q) < ((2 * parent24) : Q) ∧
    (((8 * b) * parent24) : Q) > ((2 * boxPoint25) : Q) ∧
    ((boxPoint25 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth25 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth25) - parent25) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth26 : Q := ((3 * (((j - ra) * parent25) - ra)) / ka)
def parent26 : Q := (10000018783955915345540253 / 10000000000000000000000000)
theorem idealStep26 :
    (parent25 : Q) < (parent26 : Q) ∧
    (parent26 : Q) = ((min v ((down (grid * (min (boxWidth26 - xi) ((2 * boxWidth26) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint26 : Q := ((((ka * boxWidth26) / 3) + ra) / parent25)
def boxRaw26 : Q := ((pad + boxPoint26) + ra)
theorem boxRaw26Price :
    (boxRaw26 : Q) = (cap : Q) ∧
    ((cap - boxRaw26) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards26 :
    (parent26 : Q) < (boxWidth26 : Q) ∧
    ((boxPoint26 + ra) : Q) = (j : Q) ∧
    (boxWidth26 : Q) < ((2 * parent25) : Q) ∧
    (((8 * b) * parent25) : Q) > ((2 * boxPoint26) : Q) ∧
    ((boxPoint26 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth26 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth26) - parent26) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth27 : Q := ((3 * (((j - ra) * parent26) - ra)) / ka)
def parent27 : Q := (2500016270967702703246287 / 2500000000000000000000000)
theorem idealStep27 :
    (parent26 : Q) < (parent27 : Q) ∧
    (parent27 : Q) = ((min v ((down (grid * (min (boxWidth27 - xi) ((2 * boxWidth27) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint27 : Q := ((((ka * boxWidth27) / 3) + ra) / parent26)
def boxRaw27 : Q := ((pad + boxPoint27) + ra)
theorem boxRaw27Price :
    (boxRaw27 : Q) = (cap : Q) ∧
    ((cap - boxRaw27) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards27 :
    (parent27 : Q) < (boxWidth27 : Q) ∧
    ((boxPoint27 + ra) : Q) = (j : Q) ∧
    (boxWidth27 : Q) < ((2 * parent26) : Q) ∧
    (((8 * b) * parent26) : Q) > ((2 * boxPoint27) : Q) ∧
    ((boxPoint27 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth27 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth27) - parent27) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth28 : Q := ((3 * (((j - ra) * parent27) - ra)) / ka)
def parent28 : Q := (2000045101364790342704449 / 2000000000000000000000000)
theorem idealStep28 :
    (parent27 : Q) < (parent28 : Q) ∧
    (parent28 : Q) = ((min v ((down (grid * (min (boxWidth28 - xi) ((2 * boxWidth28) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint28 : Q := ((((ka * boxWidth28) / 3) + ra) / parent27)
def boxRaw28 : Q := ((pad + boxPoint28) + ra)
theorem boxRaw28Price :
    (boxRaw28 : Q) = (cap : Q) ∧
    ((cap - boxRaw28) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards28 :
    (parent28 : Q) < (boxWidth28 : Q) ∧
    ((boxPoint28 + ra) : Q) = (j : Q) ∧
    (boxWidth28 : Q) < ((2 * parent27) : Q) ∧
    (((8 * b) * parent27) : Q) > ((2 * boxPoint28) : Q) ∧
    ((boxPoint28 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth28 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth28) - parent28) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth29 : Q := ((3 * (((j - ra) * parent28) - ra)) / ka)
def parent29 : Q := (5000390675347173268565361 / 5000000000000000000000000)
theorem idealStep29 :
    (parent28 : Q) < (parent29 : Q) ∧
    (parent29 : Q) = ((min v ((down (grid * (min (boxWidth29 - xi) ((2 * boxWidth29) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint29 : Q := ((((ka * boxWidth29) / 3) + ra) / parent28)
def boxRaw29 : Q := ((pad + boxPoint29) + ra)
theorem boxRaw29Price :
    (boxRaw29 : Q) = (cap : Q) ∧
    ((cap - boxRaw29) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards29 :
    (parent29 : Q) < (boxWidth29 : Q) ∧
    ((boxPoint29 + ra) : Q) = (j : Q) ∧
    (boxWidth29 : Q) < ((2 * parent28) : Q) ∧
    (((8 * b) * parent28) : Q) > ((2 * boxPoint29) : Q) ∧
    ((boxPoint29 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth29 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth29) - parent29) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth30 : Q := ((3 * (((j - ra) * parent29) - ra)) / ka)
def parent30 : Q := (10002707274648533652397257 / 10000000000000000000000000)
theorem idealStep30 :
    (parent29 : Q) < (parent30 : Q) ∧
    (parent30 : Q) = ((min v ((down (grid * (min (boxWidth30 - xi) ((2 * boxWidth30) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint30 : Q := ((((ka * boxWidth30) / 3) + ra) / parent29)
def boxRaw30 : Q := ((pad + boxPoint30) + ra)
theorem boxRaw30Price :
    (boxRaw30 : Q) = (cap : Q) ∧
    ((cap - boxRaw30) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards30 :
    (parent30 : Q) < (boxWidth30 : Q) ∧
    ((boxPoint30 + ra) : Q) = (j : Q) ∧
    (boxWidth30 : Q) < ((2 * parent29) : Q) ∧
    (((8 * b) * parent29) : Q) > ((2 * boxPoint30) : Q) ∧
    ((boxPoint30 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth30 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth30) - parent30) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth31 : Q := ((3 * (((j - ra) * parent30) - ra)) / ka)
def parent31 : Q := (1251172542636044291688047 / 1250000000000000000000000)
theorem idealStep31 :
    (parent30 : Q) < (parent31 : Q) ∧
    (parent31 : Q) = ((min v ((down (grid * (min (boxWidth31 - xi) ((2 * boxWidth31) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint31 : Q := ((((ka * boxWidth31) / 3) + ra) / parent30)
def boxRaw31 : Q := ((pad + boxPoint31) + ra)
theorem boxRaw31Price :
    (boxRaw31 : Q) = (cap : Q) ∧
    ((cap - boxRaw31) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards31 :
    (parent31 : Q) < (boxWidth31 : Q) ∧
    ((boxPoint31 + ra) : Q) = (j : Q) ∧
    (boxWidth31 : Q) < ((2 * parent30) : Q) ∧
    (((8 * b) * parent30) : Q) > ((2 * boxPoint31) : Q) ∧
    ((boxPoint31 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth31 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth31) - parent31) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth32 : Q := ((3 * (((j - ra) * parent31) - ra)) / ka)
def parent32 : Q := (10032501615224568081669389 / 10000000000000000000000000)
theorem idealStep32 :
    (parent31 : Q) < (parent32 : Q) ∧
    (parent32 : Q) = ((min v ((down (grid * (min (boxWidth32 - xi) ((2 * boxWidth32) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint32 : Q := ((((ka * boxWidth32) / 3) + ra) / parent31)
def boxRaw32 : Q := ((pad + boxPoint32) + ra)
theorem boxRaw32Price :
    (boxRaw32 : Q) = (cap : Q) ∧
    ((cap - boxRaw32) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards32 :
    (parent32 : Q) < (boxWidth32 : Q) ∧
    ((boxPoint32 + ra) : Q) = (j : Q) ∧
    (boxWidth32 : Q) < ((2 * parent31) : Q) ∧
    (((8 * b) * parent31) : Q) > ((2 * boxPoint32) : Q) ∧
    ((boxPoint32 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth32 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth32) - parent32) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth33 : Q := ((3 * (((j - ra) * parent32) - ra)) / ka)
def parent33 : Q := (2022522741598753533387557 / 2000000000000000000000000)
theorem idealStep33 :
    (parent32 : Q) < (parent33 : Q) ∧
    (parent33 : Q) = ((min v ((down (grid * (min (boxWidth33 - xi) ((2 * boxWidth33) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint33 : Q := ((((ka * boxWidth33) / 3) + ra) / parent32)
def boxRaw33 : Q := ((pad + boxPoint33) + ra)
theorem boxRaw33Price :
    (boxRaw33 : Q) = (cap : Q) ∧
    ((cap - boxRaw33) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards33 :
    (parent33 : Q) < (boxWidth33 : Q) ∧
    ((boxPoint33 + ra) : Q) = (j : Q) ∧
    (boxWidth33 : Q) < ((2 * parent32) : Q) ∧
    (((8 * b) * parent32) : Q) > ((2 * boxPoint33) : Q) ∧
    ((boxPoint33 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth33 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth33) - parent33) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth34 : Q := ((3 * (((j - ra) * parent33) - ra)) / ka)
def parent34 : Q := (2597547822934960784442541 / 2500000000000000000000000)
theorem idealStep34 :
    (parent33 : Q) < (parent34 : Q) ∧
    (parent34 : Q) = ((min v ((down (grid * (min (boxWidth34 - xi) ((2 * boxWidth34) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint34 : Q := ((((ka * boxWidth34) / 3) + ra) / parent33)
def boxRaw34 : Q := ((pad + boxPoint34) + ra)
theorem boxRaw34Price :
    (boxRaw34 : Q) = (cap : Q) ∧
    ((cap - boxRaw34) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards34 :
    (parent34 : Q) < (boxWidth34 : Q) ∧
    ((boxPoint34 + ra) : Q) = (j : Q) ∧
    (boxWidth34 : Q) < ((2 * parent33) : Q) ∧
    (((8 * b) * parent33) : Q) > ((2 * boxPoint34) : Q) ∧
    ((boxPoint34 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth34 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth34) - parent34) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth35 : Q := ((3 * (((j - ra) * parent34) - ra)) / ka)
def parent35 : Q := (2270392027510599767161679 / 2000000000000000000000000)
theorem idealStep35 :
    (parent34 : Q) < (parent35 : Q) ∧
    (parent35 : Q) = ((min v ((down (grid * (min (boxWidth35 - xi) ((2 * boxWidth35) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint35 : Q := ((((ka * boxWidth35) / 3) + ra) / parent34)
def boxRaw35 : Q := ((pad + boxPoint35) + ra)
theorem boxRaw35Price :
    (boxRaw35 : Q) = (cap : Q) ∧
    ((cap - boxRaw35) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards35 :
    (parent35 : Q) < (boxWidth35 : Q) ∧
    ((boxPoint35 + ra) : Q) = (j : Q) ∧
    (boxWidth35 : Q) < ((2 * parent34) : Q) ∧
    (((8 * b) * parent34) : Q) > ((2 * boxPoint35) : Q) ∧
    ((boxPoint35 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth35 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth35) - parent35) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth36 : Q := ((3 * (((j - ra) * parent35) - ra)) / ka)
def parent36 : Q := (2778345910509719929259201 / 2000000000000000000000000)
theorem idealStep36 :
    (parent35 : Q) < (parent36 : Q) ∧
    (parent36 : Q) = ((min v ((down (grid * (min (boxWidth36 - xi) ((2 * boxWidth36) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint36 : Q := ((((ka * boxWidth36) / 3) + ra) / parent35)
def boxRaw36 : Q := ((pad + boxPoint36) + ra)
theorem boxRaw36Price :
    (boxRaw36 : Q) = (cap : Q) ∧
    ((cap - boxRaw36) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards36 :
    (parent36 : Q) < (boxWidth36 : Q) ∧
    ((boxPoint36 + ra) : Q) = (j : Q) ∧
    (boxWidth36 : Q) < ((2 * parent35) : Q) ∧
    (((8 * b) * parent35) : Q) > ((2 * boxPoint36) : Q) ∧
    ((boxPoint36 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth36 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth36) - parent36) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth37 : Q := ((3 * (((j - ra) * parent36) - ra)) / ka)
def parent37 : Q := (36583417177815340154429 / 20000000000000000000000)
theorem idealStep37 :
    (parent36 : Q) < (parent37 : Q) ∧
    (parent37 : Q) = ((min v ((down (grid * (min (boxWidth37 - xi) ((2 * boxWidth37) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint37 : Q := ((((ka * boxWidth37) / 3) + ra) / parent36)
def boxRaw37 : Q := ((pad + boxPoint37) + ra)
theorem boxRaw37Price :
    (boxRaw37 : Q) = (cap : Q) ∧
    ((cap - boxRaw37) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards37 :
    (parent37 : Q) < (boxWidth37 : Q) ∧
    ((boxPoint37 + ra) : Q) = (j : Q) ∧
    (boxWidth37 : Q) < ((2 * parent36) : Q) ∧
    (((8 * b) * parent36) : Q) > ((2 * boxPoint37) : Q) ∧
    ((boxPoint37 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth37 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth37) - parent37) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth38 : Q := ((3 * (((j - ra) * parent37) - ra)) / ka)
def parent38 : Q := (5182875040066055469775011 / 2000000000000000000000000)
theorem idealStep38 :
    (parent37 : Q) < (parent38 : Q) ∧
    (parent38 : Q) = ((min v ((down (grid * (min (boxWidth38 - xi) ((2 * boxWidth38) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint38 : Q := ((((ka * boxWidth38) / 3) + ra) / parent37)
def boxRaw38 : Q := ((pad + boxPoint38) + ra)
theorem boxRaw38Price :
    (boxRaw38 : Q) = (cap : Q) ∧
    ((cap - boxRaw38) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards38 :
    (parent38 : Q) < (boxWidth38 : Q) ∧
    ((boxPoint38 + ra) : Q) = (j : Q) ∧
    (boxWidth38 : Q) < ((2 * parent37) : Q) ∧
    (((8 * b) * parent37) : Q) > ((2 * boxPoint38) : Q) ∧
    ((boxPoint38 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth38 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth38) - parent38) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth39 : Q := ((3 * (((j - ra) * parent38) - ra)) / ka)
def parent39 : Q := (19560065226256993736934949 / 5000000000000000000000000)
theorem idealStep39 :
    (parent38 : Q) < (parent39 : Q) ∧
    (parent39 : Q) = ((min v ((down (grid * (min (boxWidth39 - xi) ((2 * boxWidth39) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint39 : Q := ((((ka * boxWidth39) / 3) + ra) / parent38)
def boxRaw39 : Q := ((pad + boxPoint39) + ra)
theorem boxRaw39Price :
    (boxRaw39 : Q) = (cap : Q) ∧
    ((cap - boxRaw39) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards39 :
    (parent39 : Q) < (boxWidth39 : Q) ∧
    ((boxPoint39 + ra) : Q) = (j : Q) ∧
    (boxWidth39 : Q) < ((2 * parent38) : Q) ∧
    (((8 * b) * parent38) : Q) > ((2 * boxPoint39) : Q) ∧
    ((boxPoint39 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth39 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth39) - parent39) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth40 : Q := ((3 * (((j - ra) * parent39) - ra)) / ka)
def parent40 : Q := (61998209826895956321436099 / 10000000000000000000000000)
theorem idealStep40 :
    (parent39 : Q) < (parent40 : Q) ∧
    (parent40 : Q) = ((min v ((down (grid * (min (boxWidth40 - xi) ((2 * boxWidth40) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint40 : Q := ((((ka * boxWidth40) / 3) + ra) / parent39)
def boxRaw40 : Q := ((pad + boxPoint40) + ra)
theorem boxRaw40Price :
    (boxRaw40 : Q) = (cap : Q) ∧
    ((cap - boxRaw40) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards40 :
    (parent40 : Q) < (boxWidth40 : Q) ∧
    ((boxPoint40 + ra) : Q) = (j : Q) ∧
    (boxWidth40 : Q) < ((2 * parent39) : Q) ∧
    (((8 * b) * parent39) : Q) > ((2 * boxPoint40) : Q) ∧
    ((boxPoint40 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth40 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth40) - parent40) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth41 : Q := ((3 * (((j - ra) * parent40) - ra)) / ka)
def parent41 : Q := (50816468853082210838580289 / 5000000000000000000000000)
theorem idealStep41 :
    (parent40 : Q) < (parent41 : Q) ∧
    (parent41 : Q) = ((min v ((down (grid * (min (boxWidth41 - xi) ((2 * boxWidth41) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint41 : Q := ((((ka * boxWidth41) / 3) + ra) / parent40)
def boxRaw41 : Q := ((pad + boxPoint41) + ra)
theorem boxRaw41Price :
    (boxRaw41 : Q) = (cap : Q) ∧
    ((cap - boxRaw41) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards41 :
    (parent41 : Q) < (boxWidth41 : Q) ∧
    ((boxPoint41 + ra) : Q) = (j : Q) ∧
    (boxWidth41 : Q) < ((2 * parent40) : Q) ∧
    (((8 * b) * parent40) : Q) > ((2 * boxPoint41) : Q) ∧
    ((boxPoint41 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth41 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth41) - parent41) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth42 : Q := ((3 * (((j - ra) * parent41) - ra)) / ka)
def parent42 : Q := (6811897111117803875773329 / 400000000000000000000000)
theorem idealStep42 :
    (parent41 : Q) < (parent42 : Q) ∧
    (parent42 : Q) = ((min v ((down (grid * (min (boxWidth42 - xi) ((2 * boxWidth42) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint42 : Q := ((((ka * boxWidth42) / 3) + ra) / parent41)
def boxRaw42 : Q := ((pad + boxPoint42) + ra)
theorem boxRaw42Price :
    (boxRaw42 : Q) = (cap : Q) ∧
    ((cap - boxRaw42) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards42 :
    (parent42 : Q) < (boxWidth42 : Q) ∧
    ((boxPoint42 + ra) : Q) = (j : Q) ∧
    (boxWidth42 : Q) < ((2 * parent41) : Q) ∧
    (((8 * b) * parent41) : Q) > ((2 * boxPoint42) : Q) ∧
    ((boxPoint42 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth42 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth42) - parent42) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth43 : Q := ((3 * (((j - ra) * parent42) - ra)) / ka)
def parent43 : Q := (289254020874269082188540087 / 10000000000000000000000000)
theorem idealStep43 :
    (parent42 : Q) < (parent43 : Q) ∧
    (parent43 : Q) = ((min v ((down (grid * (min (boxWidth43 - xi) ((2 * boxWidth43) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint43 : Q := ((((ka * boxWidth43) / 3) + ra) / parent42)
def boxRaw43 : Q := ((pad + boxPoint43) + ra)
theorem boxRaw43Price :
    (boxRaw43 : Q) = (cap : Q) ∧
    ((cap - boxRaw43) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards43 :
    (parent43 : Q) < (boxWidth43 : Q) ∧
    ((boxPoint43 + ra) : Q) = (j : Q) ∧
    (boxWidth43 : Q) < ((2 * parent42) : Q) ∧
    (((8 * b) * parent42) : Q) > ((2 * boxPoint43) : Q) ∧
    ((boxPoint43 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth43 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth43) - parent43) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth44 : Q := ((3 * (((j - ra) * parent43) - ra)) / ka)
def parent44 : Q := (495338286938016551501265777 / 10000000000000000000000000)
theorem idealStep44 :
    (parent43 : Q) < (parent44 : Q) ∧
    (parent44 : Q) = ((min v ((down (grid * (min (boxWidth44 - xi) ((2 * boxWidth44) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint44 : Q := ((((ka * boxWidth44) / 3) + ra) / parent43)
def boxRaw44 : Q := ((pad + boxPoint44) + ra)
theorem boxRaw44Price :
    (boxRaw44 : Q) = (cap : Q) ∧
    ((cap - boxRaw44) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards44 :
    (parent44 : Q) < (boxWidth44 : Q) ∧
    ((boxPoint44 + ra) : Q) = (j : Q) ∧
    (boxWidth44 : Q) < ((2 * parent43) : Q) ∧
    (((8 * b) * parent43) : Q) > ((2 * boxPoint44) : Q) ∧
    ((boxPoint44 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth44 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth44) - parent44) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth45 : Q := ((3 * (((j - ra) * parent44) - ra)) / ka)
def parent45 : Q := (426182681952088343192051903 / 5000000000000000000000000)
theorem idealStep45 :
    (parent44 : Q) < (parent45 : Q) ∧
    (parent45 : Q) = ((min v ((down (grid * (min (boxWidth45 - xi) ((2 * boxWidth45) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint45 : Q := ((((ka * boxWidth45) / 3) + ra) / parent44)
def boxRaw45 : Q := ((pad + boxPoint45) + ra)
theorem boxRaw45Price :
    (boxRaw45 : Q) = (cap : Q) ∧
    ((cap - boxRaw45) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards45 :
    (parent45 : Q) < (boxWidth45 : Q) ∧
    ((boxPoint45 + ra) : Q) = (j : Q) ∧
    (boxWidth45 : Q) < ((2 * parent44) : Q) ∧
    (((8 * b) * parent44) : Q) > ((2 * boxPoint45) : Q) ∧
    ((boxPoint45 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth45 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth45) - parent45) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth46 : Q := ((3 * (((j - ra) * parent45) - ra)) / ka)
def parent46 : Q := (294178133940206921513151021 / 2000000000000000000000000)
theorem idealStep46 :
    (parent45 : Q) < (parent46 : Q) ∧
    (parent46 : Q) = ((min v ((down (grid * (min (boxWidth46 - xi) ((2 * boxWidth46) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint46 : Q := ((((ka * boxWidth46) / 3) + ra) / parent45)
def boxRaw46 : Q := ((pad + boxPoint46) + ra)
theorem boxRaw46Price :
    (boxRaw46 : Q) = (cap : Q) ∧
    ((cap - boxRaw46) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards46 :
    (parent46 : Q) < (boxWidth46 : Q) ∧
    ((boxPoint46 + ra) : Q) = (j : Q) ∧
    (boxWidth46 : Q) < ((2 * parent45) : Q) ∧
    (((8 * b) * parent45) : Q) > ((2 * boxPoint46) : Q) ∧
    ((boxPoint46 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth46 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth46) - parent46) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth47 : Q := ((3 * (((j - ra) * parent46) - ra)) / ka)
def parent47 : Q := (254244400162761513225329073 / 1000000000000000000000000)
theorem idealStep47 :
    (parent46 : Q) < (parent47 : Q) ∧
    (parent47 : Q) = ((min v ((down (grid * (min (boxWidth47 - xi) ((2 * boxWidth47) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint47 : Q := ((((ka * boxWidth47) / 3) + ra) / parent46)
def boxRaw47 : Q := ((pad + boxPoint47) + ra)
theorem boxRaw47Price :
    (boxRaw47 : Q) = (cap : Q) ∧
    ((cap - boxRaw47) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards47 :
    (parent47 : Q) < (boxWidth47 : Q) ∧
    ((boxPoint47 + ra) : Q) = (j : Q) ∧
    (boxWidth47 : Q) < ((2 * parent46) : Q) ∧
    (((8 * b) * parent46) : Q) > ((2 * boxPoint47) : Q) ∧
    ((boxPoint47 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth47 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth47) - parent47) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth48 : Q := ((3 * (((j - ra) * parent47) - ra)) / ka)
def parent48 : Q := (2199418901087495117517269717 / 5000000000000000000000000)
theorem idealStep48 :
    (parent47 : Q) < (parent48 : Q) ∧
    (parent48 : Q) = ((min v ((down (grid * (min (boxWidth48 - xi) ((2 * boxWidth48) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint48 : Q := ((((ka * boxWidth48) / 3) + ra) / parent47)
def boxRaw48 : Q := ((pad + boxPoint48) + ra)
theorem boxRaw48Price :
    (boxRaw48 : Q) = (cap : Q) ∧
    ((cap - boxRaw48) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards48 :
    (parent48 : Q) < (boxWidth48 : Q) ∧
    ((boxPoint48 + ra) : Q) = (j : Q) ∧
    (boxWidth48 : Q) < ((2 * parent47) : Q) ∧
    (((8 * b) * parent47) : Q) > ((2 * boxPoint48) : Q) ∧
    ((boxPoint48 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth48 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth48) - parent48) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth49 : Q := ((3 * (((j - ra) * parent48) - ra)) / ka)
def parent49 : Q := (7614914725303675140019929441 / 10000000000000000000000000)
theorem idealStep49 :
    (parent48 : Q) < (parent49 : Q) ∧
    (parent49 : Q) = ((min v ((down (grid * (min (boxWidth49 - xi) ((2 * boxWidth49) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint49 : Q := ((((ka * boxWidth49) / 3) + ra) / parent48)
def boxRaw49 : Q := ((pad + boxPoint49) + ra)
theorem boxRaw49Price :
    (boxRaw49 : Q) = (cap : Q) ∧
    ((cap - boxRaw49) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards49 :
    (parent49 : Q) < (boxWidth49 : Q) ∧
    ((boxPoint49 + ra) : Q) = (j : Q) ∧
    (boxWidth49 : Q) < ((2 * parent48) : Q) ∧
    (((8 * b) * parent48) : Q) > ((2 * boxPoint49) : Q) ∧
    ((boxPoint49 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth49 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth49) - parent49) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth50 : Q := ((3 * (((j - ra) * parent49) - ra)) / ka)
def parent50 : Q := (2637310171582510109863662267 / 2000000000000000000000000)
theorem idealStep50 :
    (parent49 : Q) < (parent50 : Q) ∧
    (parent50 : Q) = ((min v ((down (grid * (min (boxWidth50 - xi) ((2 * boxWidth50) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint50 : Q := ((((ka * boxWidth50) / 3) + ra) / parent49)
def boxRaw50 : Q := ((pad + boxPoint50) + ra)
theorem boxRaw50Price :
    (boxRaw50 : Q) = (cap : Q) ∧
    ((cap - boxRaw50) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards50 :
    (parent50 : Q) < (boxWidth50 : Q) ∧
    ((boxPoint50 + ra) : Q) = (j : Q) ∧
    (boxWidth50 : Q) < ((2 * parent49) : Q) ∧
    (((8 * b) * parent49) : Q) > ((2 * boxPoint50) : Q) ∧
    ((boxPoint50 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth50 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth50) - parent50) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth51 : Q := ((3 * (((j - ra) * parent50) - ra)) / ka)
def parent51 : Q := (11419517141482418259052432041 / 5000000000000000000000000)
theorem idealStep51 :
    (parent50 : Q) < (parent51 : Q) ∧
    (parent51 : Q) = ((min v ((down (grid * (min (boxWidth51 - xi) ((2 * boxWidth51) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint51 : Q := ((((ka * boxWidth51) / 3) + ra) / parent50)
def boxRaw51 : Q := ((pad + boxPoint51) + ra)
theorem boxRaw51Price :
    (boxRaw51 : Q) = (cap : Q) ∧
    ((cap - boxRaw51) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards51 :
    (parent51 : Q) < (boxWidth51 : Q) ∧
    ((boxPoint51 + ra) : Q) = (j : Q) ∧
    (boxWidth51 : Q) < ((2 * parent50) : Q) ∧
    (((8 * b) * parent50) : Q) > ((2 * boxPoint51) : Q) ∧
    ((boxPoint51 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth51 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth51) - parent51) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth52 : Q := ((3 * (((j - ra) * parent51) - ra)) / ka)
def parent52 : Q := (1582452404784433056400856391 / 400000000000000000000000)
theorem idealStep52 :
    (parent51 : Q) < (parent52 : Q) ∧
    (parent52 : Q) = ((min v ((down (grid * (min (boxWidth52 - xi) ((2 * boxWidth52) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint52 : Q := ((((ka * boxWidth52) / 3) + ra) / parent51)
def boxRaw52 : Q := ((pad + boxPoint52) + ra)
theorem boxRaw52Price :
    (boxRaw52 : Q) = (cap : Q) ∧
    ((cap - boxRaw52) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards52 :
    (parent52 : Q) < (boxWidth52 : Q) ∧
    ((boxPoint52 + ra) : Q) = (j : Q) ∧
    (boxWidth52 : Q) < ((2 * parent51) : Q) ∧
    (((8 * b) * parent51) : Q) > ((2 * boxPoint52) : Q) ∧
    ((boxPoint52 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth52 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth52) - parent52) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth53 : Q := ((3 * (((j - ra) * parent52) - ra)) / ka)
def parent53 : Q := (6853152398510209043861507469 / 1000000000000000000000000)
theorem idealStep53 :
    (parent52 : Q) < (parent53 : Q) ∧
    (parent53 : Q) = ((min v ((down (grid * (min (boxWidth53 - xi) ((2 * boxWidth53) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint53 : Q := ((((ka * boxWidth53) / 3) + ra) / parent52)
def boxRaw53 : Q := ((pad + boxPoint53) + ra)
theorem boxRaw53Price :
    (boxRaw53 : Q) = (cap : Q) ∧
    ((cap - boxRaw53) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards53 :
    (parent53 : Q) < (boxWidth53 : Q) ∧
    ((boxPoint53 + ra) : Q) = (j : Q) ∧
    (boxWidth53 : Q) < ((2 * parent52) : Q) ∧
    (((8 * b) * parent52) : Q) > ((2 * boxPoint53) : Q) ∧
    ((boxPoint53 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth53 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth53) - parent53) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth54 : Q := ((3 * (((j - ra) * parent53) - ra)) / ka)
def parent54 : Q := (4748818542141904301160062691 / 400000000000000000000000)
theorem idealStep54 :
    (parent53 : Q) < (parent54 : Q) ∧
    (parent54 : Q) = ((min v ((down (grid * (min (boxWidth54 - xi) ((2 * boxWidth54) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint54 : Q := ((((ka * boxWidth54) / 3) + ra) / parent53)
def boxRaw54 : Q := ((pad + boxPoint54) + ra)
theorem boxRaw54Price :
    (boxRaw54 : Q) = (cap : Q) ∧
    ((cap - boxRaw54) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards54 :
    (parent54 : Q) < (boxWidth54 : Q) ∧
    ((boxPoint54 + ra) : Q) = (j : Q) ∧
    (boxWidth54 : Q) < ((2 * parent53) : Q) ∧
    (((8 * b) * parent53) : Q) > ((2 * boxPoint54) : Q) ∧
    ((boxPoint54 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth54 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth54) - parent54) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth55 : Q := ((3 * (((j - ra) * parent54) - ra)) / ka)
def parent55 : Q := (102834706399233778417297340621 / 5000000000000000000000000)
theorem idealStep55 :
    (parent54 : Q) < (parent55 : Q) ∧
    (parent55 : Q) = ((min v ((down (grid * (min (boxWidth55 - xi) ((2 * boxWidth55) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint55 : Q := ((((ka * boxWidth55) / 3) + ra) / parent54)
def boxRaw55 : Q := ((pad + boxPoint55) + ra)
theorem boxRaw55Price :
    (boxRaw55 : Q) = (cap : Q) ∧
    ((cap - boxRaw55) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards55 :
    (parent55 : Q) < (boxWidth55 : Q) ∧
    ((boxPoint55 + ra) : Q) = (j : Q) ∧
    (boxWidth55 : Q) < ((2 * parent54) : Q) ∧
    (((8 * b) * parent54) : Q) > ((2 * boxPoint55) : Q) ∧
    ((boxPoint55 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth55 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth55) - parent55) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth56 : Q := ((3 * (((j - ra) * parent55) - ra)) / ka)
def parent56 : Q := (356302596918357144149699152891 / 10000000000000000000000000)
theorem idealStep56 :
    (parent55 : Q) < (parent56 : Q) ∧
    (parent56 : Q) = ((min v ((down (grid * (min (boxWidth56 - xi) ((2 * boxWidth56) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint56 : Q := ((((ka * boxWidth56) / 3) + ra) / parent55)
def boxRaw56 : Q := ((pad + boxPoint56) + ra)
theorem boxRaw56Price :
    (boxRaw56 : Q) = (cap : Q) ∧
    ((cap - boxRaw56) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards56 :
    (parent56 : Q) < (boxWidth56 : Q) ∧
    ((boxPoint56 + ra) : Q) = (j : Q) ∧
    (boxWidth56 : Q) < ((2 * parent55) : Q) ∧
    (((8 * b) * parent55) : Q) > ((2 * boxPoint56) : Q) ∧
    ((boxPoint56 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth56 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth56) - parent56) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth57 : Q := ((3 * (((j - ra) * parent56) - ra)) / ka)
def parent57 : Q := (77158052281637689755558329521 / 1250000000000000000000000)
theorem idealStep57 :
    (parent56 : Q) < (parent57 : Q) ∧
    (parent57 : Q) = ((min v ((down (grid * (min (boxWidth57 - xi) ((2 * boxWidth57) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint57 : Q := ((((ka * boxWidth57) / 3) + ra) / parent56)
def boxRaw57 : Q := ((pad + boxPoint57) + ra)
theorem boxRaw57Price :
    (boxRaw57 : Q) = (cap : Q) ∧
    ((cap - boxRaw57) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards57 :
    (parent57 : Q) < (boxWidth57 : Q) ∧
    ((boxPoint57 + ra) : Q) = (j : Q) ∧
    (boxWidth57 : Q) < ((2 * parent56) : Q) ∧
    (((8 * b) * parent56) : Q) > ((2 * boxPoint57) : Q) ∧
    ((boxPoint57 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth57 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth57) - parent57) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth58 : Q := ((3 * (((j - ra) * parent57) - ra)) / ka)
def parent58 : Q := (1069363154612183677168514550201 / 10000000000000000000000000)
theorem idealStep58 :
    (parent57 : Q) < (parent58 : Q) ∧
    (parent58 : Q) = ((min v ((down (grid * (min (boxWidth58 - xi) ((2 * boxWidth58) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint58 : Q := ((((ka * boxWidth58) / 3) + ra) / parent57)
def boxRaw58 : Q := ((pad + boxPoint58) + ra)
theorem boxRaw58Price :
    (boxRaw58 : Q) = (cap : Q) ∧
    ((cap - boxRaw58) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards58 :
    (parent58 : Q) < (boxWidth58 : Q) ∧
    ((boxPoint58 + ra) : Q) = (j : Q) ∧
    (boxWidth58 : Q) < ((2 * parent57) : Q) ∧
    (((8 * b) * parent57) : Q) > ((2 * boxPoint58) : Q) ∧
    ((boxPoint58 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth58 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth58) - parent58) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth59 : Q := ((3 * (((j - ra) * parent58) - ra)) / ka)
def parent59 : Q := (1852593691447289763361389667347 / 10000000000000000000000000)
theorem idealStep59 :
    (parent58 : Q) < (parent59 : Q) ∧
    (parent59 : Q) = ((min v ((down (grid * (min (boxWidth59 - xi) ((2 * boxWidth59) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint59 : Q := ((((ka * boxWidth59) / 3) + ra) / parent58)
def boxRaw59 : Q := ((pad + boxPoint59) + ra)
theorem boxRaw59Price :
    (boxRaw59 : Q) = (cap : Q) ∧
    ((cap - boxRaw59) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards59 :
    (parent59 : Q) < (boxWidth59 : Q) ∧
    ((boxPoint59 + ra) : Q) = (j : Q) ∧
    (boxWidth59 : Q) < ((2 * parent58) : Q) ∧
    (((8 * b) * parent58) : Q) > ((2 * boxPoint59) : Q) ∧
    ((boxPoint59 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth59 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth59) - parent59) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth60 : Q := ((3 * (((j - ra) * parent59) - ra)) / ka)
def parent60 : Q := (3209487715906079747024685604551 / 10000000000000000000000000)
theorem idealStep60 :
    (parent59 : Q) < (parent60 : Q) ∧
    (parent60 : Q) = ((min v ((down (grid * (min (boxWidth60 - xi) ((2 * boxWidth60) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint60 : Q := ((((ka * boxWidth60) / 3) + ra) / parent59)
def boxRaw60 : Q := ((pad + boxPoint60) + ra)
theorem boxRaw60Price :
    (boxRaw60 : Q) = (cap : Q) ∧
    ((cap - boxRaw60) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards60 :
    (parent60 : Q) < (boxWidth60 : Q) ∧
    ((boxPoint60 + ra) : Q) = (j : Q) ∧
    (boxWidth60 : Q) < ((2 * parent59) : Q) ∧
    (((8 * b) * parent59) : Q) > ((2 * boxPoint60) : Q) ∧
    ((boxPoint60 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth60 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth60) - parent60) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth61 : Q := ((3 * (((j - ra) * parent60) - ra)) / ka)
def parent61 : Q := (5560215001197807299755442841667 / 10000000000000000000000000)
theorem idealStep61 :
    (parent60 : Q) < (parent61 : Q) ∧
    (parent61 : Q) = ((min v ((down (grid * (min (boxWidth61 - xi) ((2 * boxWidth61) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint61 : Q := ((((ka * boxWidth61) / 3) + ra) / parent60)
def boxRaw61 : Q := ((pad + boxPoint61) + ra)
theorem boxRaw61Price :
    (boxRaw61 : Q) = (cap : Q) ∧
    ((cap - boxRaw61) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards61 :
    (parent61 : Q) < (boxWidth61 : Q) ∧
    ((boxPoint61 + ra) : Q) = (j : Q) ∧
    (boxWidth61 : Q) < ((2 * parent60) : Q) ∧
    (((8 * b) * parent60) : Q) > ((2 * boxPoint61) : Q) ∧
    ((boxPoint61 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth61 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth61) - parent61) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth62 : Q := ((3 * (((j - ra) * parent61) - ra)) / ka)
def parent62 : Q := (4816345655608496249175357453199 / 5000000000000000000000000)
theorem idealStep62 :
    (parent61 : Q) < (parent62 : Q) ∧
    (parent62 : Q) = ((min v ((down (grid * (min (boxWidth62 - xi) ((2 * boxWidth62) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint62 : Q := ((((ka * boxWidth62) / 3) + ra) / parent61)
def boxRaw62 : Q := ((pad + boxPoint62) + ra)
theorem boxRaw62Price :
    (boxRaw62 : Q) = (cap : Q) ∧
    ((cap - boxRaw62) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards62 :
    (parent62 : Q) < (boxWidth62 : Q) ∧
    ((boxPoint62 + ra) : Q) = (j : Q) ∧
    (boxWidth62 : Q) < ((2 * parent61) : Q) ∧
    (((8 * b) * parent61) : Q) > ((2 * boxPoint62) : Q) ∧
    ((boxPoint62 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth62 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth62) - parent62) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth63 : Q := ((3 * (((j - ra) * parent62) - ra)) / ka)
def parent63 : Q := (16687981560936136790840777416211 / 10000000000000000000000000)
theorem idealStep63 :
    (parent62 : Q) < (parent63 : Q) ∧
    (parent63 : Q) = ((min v ((down (grid * (min (boxWidth63 - xi) ((2 * boxWidth63) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint63 : Q := ((((ka * boxWidth63) / 3) + ra) / parent62)
def boxRaw63 : Q := ((pad + boxPoint63) + ra)
theorem boxRaw63Price :
    (boxRaw63 : Q) = (cap : Q) ∧
    ((cap - boxRaw63) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards63 :
    (parent63 : Q) < (boxWidth63 : Q) ∧
    ((boxPoint63 + ra) : Q) = (j : Q) ∧
    (boxWidth63 : Q) < ((2 * parent62) : Q) ∧
    (((8 * b) * parent62) : Q) > ((2 * boxPoint63) : Q) ∧
    ((boxPoint63 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth63 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth63) - parent63) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth64 : Q := ((3 * (((j - ra) * parent63) - ra)) / ka)
def parent64 : Q := (28910795573461977196810399854807 / 10000000000000000000000000)
theorem idealStep64 :
    (parent63 : Q) < (parent64 : Q) ∧
    (parent64 : Q) = ((min v ((down (grid * (min (boxWidth64 - xi) ((2 * boxWidth64) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint64 : Q := ((((ka * boxWidth64) / 3) + ra) / parent63)
def boxRaw64 : Q := ((pad + boxPoint64) + ra)
theorem boxRaw64Price :
    (boxRaw64 : Q) = (cap : Q) ∧
    ((cap - boxRaw64) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards64 :
    (parent64 : Q) < (boxWidth64 : Q) ∧
    ((boxPoint64 + ra) : Q) = (j : Q) ∧
    (boxWidth64 : Q) < ((2 * parent63) : Q) ∧
    (((8 * b) * parent63) : Q) > ((2 * boxPoint64) : Q) ∧
    ((boxPoint64 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth64 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth64) - parent64) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth65 : Q := ((3 * (((j - ra) * parent64) - ra)) / ka)
def parent65 : Q := (50085995614416381715854212957923 / 10000000000000000000000000)
theorem idealStep65 :
    (parent64 : Q) < (parent65 : Q) ∧
    (parent65 : Q) = ((min v ((down (grid * (min (boxWidth65 - xi) ((2 * boxWidth65) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint65 : Q := ((((ka * boxWidth65) / 3) + ra) / parent64)
def boxRaw65 : Q := ((pad + boxPoint65) + ra)
theorem boxRaw65Price :
    (boxRaw65 : Q) = (cap : Q) ∧
    ((cap - boxRaw65) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards65 :
    (parent65 : Q) < (boxWidth65 : Q) ∧
    ((boxPoint65 + ra) : Q) = (j : Q) ∧
    (boxWidth65 : Q) < ((2 * parent64) : Q) ∧
    (((8 * b) * parent64) : Q) > ((2 * boxPoint65) : Q) ∧
    ((boxPoint65 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth65 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth65) - parent65) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth66 : Q := ((3 * (((j - ra) * parent65) - ra)) / ka)
def parent66 : Q := (43385300010077755701103069553177 / 5000000000000000000000000)
theorem idealStep66 :
    (parent65 : Q) < (parent66 : Q) ∧
    (parent66 : Q) = ((min v ((down (grid * (min (boxWidth66 - xi) ((2 * boxWidth66) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint66 : Q := ((((ka * boxWidth66) / 3) + ra) / parent65)
def boxRaw66 : Q := ((pad + boxPoint66) + ra)
theorem boxRaw66Price :
    (boxRaw66 : Q) = (cap : Q) ∧
    ((cap - boxRaw66) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards66 :
    (parent66 : Q) < (boxWidth66 : Q) ∧
    ((boxPoint66 + ra) : Q) = (j : Q) ∧
    (boxWidth66 : Q) < ((2 * parent65) : Q) ∧
    (((8 * b) * parent65) : Q) > ((2 * boxPoint66) : Q) ∧
    ((boxPoint66 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth66 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth66) - parent66) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth67 : Q := ((3 * (((j - ra) * parent66) - ra)) / ka)
def parent67 : Q := (150324200354639951104360388421839 / 10000000000000000000000000)
theorem idealStep67 :
    (parent66 : Q) < (parent67 : Q) ∧
    (parent67 : Q) = ((min v ((down (grid * (min (boxWidth67 - xi) ((2 * boxWidth67) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint67 : Q := ((((ka * boxWidth67) / 3) + ra) / parent66)
def boxRaw67 : Q := ((pad + boxPoint67) + ra)
theorem boxRaw67Price :
    (boxRaw67 : Q) = (cap : Q) ∧
    ((cap - boxRaw67) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards67 :
    (parent67 : Q) < (boxWidth67 : Q) ∧
    ((boxPoint67 + ra) : Q) = (j : Q) ∧
    (boxWidth67 : Q) < ((2 * parent66) : Q) ∧
    (((8 * b) * parent66) : Q) > ((2 * boxPoint67) : Q) ∧
    ((boxPoint67 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth67 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth67) - parent67) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth68 : Q := ((3 * (((j - ra) * parent67) - ra)) / ka)
def parent68 : Q := (260426522048028286594294316380839 / 10000000000000000000000000)
theorem idealStep68 :
    (parent67 : Q) < (parent68 : Q) ∧
    (parent68 : Q) = ((min v ((down (grid * (min (boxWidth68 - xi) ((2 * boxWidth68) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint68 : Q := ((((ka * boxWidth68) / 3) + ra) / parent67)
def boxRaw68 : Q := ((pad + boxPoint68) + ra)
theorem boxRaw68Price :
    (boxRaw68 : Q) = (cap : Q) ∧
    ((cap - boxRaw68) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards68 :
    (parent68 : Q) < (boxWidth68 : Q) ∧
    ((boxPoint68 + ra) : Q) = (j : Q) ∧
    (boxWidth68 : Q) < ((2 * parent67) : Q) ∧
    (((8 * b) * parent67) : Q) > ((2 * boxPoint68) : Q) ∧
    ((boxPoint68 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth68 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth68) - parent68) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth69 : Q := ((3 * (((j - ra) * parent68) - ra)) / ka)
def parent69 : Q := (451171360711348557640241190559297 / 10000000000000000000000000)
theorem idealStep69 :
    (parent68 : Q) < (parent69 : Q) ∧
    (parent69 : Q) = ((min v ((down (grid * (min (boxWidth69 - xi) ((2 * boxWidth69) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint69 : Q := ((((ka * boxWidth69) / 3) + ra) / parent68)
def boxRaw69 : Q := ((pad + boxPoint69) + ra)
theorem boxRaw69Price :
    (boxRaw69 : Q) = (cap : Q) ∧
    ((cap - boxRaw69) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards69 :
    (parent69 : Q) < (boxWidth69 : Q) ∧
    ((boxPoint69 + ra) : Q) = (j : Q) ∧
    (boxWidth69 : Q) < ((2 * parent68) : Q) ∧
    (((8 * b) * parent68) : Q) > ((2 * boxPoint69) : Q) ∧
    ((boxPoint69 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth69 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth69) - parent69) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth70 : Q := ((3 * (((j - ra) * parent69) - ra)) / ka)
def parent70 : Q := (4885149471020904961962210894467 / 62500000000000000000000)
theorem idealStep70 :
    (parent69 : Q) < (parent70 : Q) ∧
    (parent70 : Q) = ((min v ((down (grid * (min (boxWidth70 - xi) ((2 * boxWidth70) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint70 : Q := ((((ka * boxWidth70) / 3) + ra) / parent69)
def boxRaw70 : Q := ((pad + boxPoint70) + ra)
theorem boxRaw70Price :
    (boxRaw70 : Q) = (cap : Q) ∧
    ((cap - boxRaw70) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards70 :
    (parent70 : Q) < (boxWidth70 : Q) ∧
    ((boxPoint70 + ra) : Q) = (j : Q) ∧
    (boxWidth70 : Q) < ((2 * parent69) : Q) ∧
    (((8 * b) * parent69) : Q) > ((2 * boxPoint70) : Q) ∧
    ((boxPoint70 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth70 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth70) - parent70) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth71 : Q := ((3 * (((j - ra) * parent70) - ra)) / ka)
def parent71 : Q := (1354110655456874872909431936138423 / 10000000000000000000000000)
theorem idealStep71 :
    (parent70 : Q) < (parent71 : Q) ∧
    (parent71 : Q) = ((min v ((down (grid * (min (boxWidth71 - xi) ((2 * boxWidth71) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint71 : Q := ((((ka * boxWidth71) / 3) + ra) / parent70)
def boxRaw71 : Q := ((pad + boxPoint71) + ra)
theorem boxRaw71Price :
    (boxRaw71 : Q) = (cap : Q) ∧
    ((cap - boxRaw71) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards71 :
    (parent71 : Q) < (boxWidth71 : Q) ∧
    ((boxPoint71 + ra) : Q) = (j : Q) ∧
    (boxWidth71 : Q) < ((2 * parent70) : Q) ∧
    (((8 * b) * parent70) : Q) > ((2 * boxPoint71) : Q) ∧
    ((boxPoint71 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth71 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth71) - parent71) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth72 : Q := ((3 * (((j - ra) * parent71) - ra)) / ka)
def parent72 : Q := (293238160080391236692592989361217 / 1250000000000000000000000)
theorem idealStep72 :
    (parent71 : Q) < (parent72 : Q) ∧
    (parent72 : Q) = ((min v ((down (grid * (min (boxWidth72 - xi) ((2 * boxWidth72) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint72 : Q := ((((ka * boxWidth72) / 3) + ra) / parent71)
def boxRaw72 : Q := ((pad + boxPoint72) + ra)
theorem boxRaw72Price :
    (boxRaw72 : Q) = (cap : Q) ∧
    ((cap - boxRaw72) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards72 :
    (parent72 : Q) < (boxWidth72 : Q) ∧
    ((boxPoint72 + ra) : Q) = (j : Q) ∧
    (boxWidth72 : Q) < ((2 * parent71) : Q) ∧
    (((8 * b) * parent71) : Q) > ((2 * boxPoint72) : Q) ∧
    ((boxPoint72 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth72 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth72) - parent72) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth73 : Q := ((3 * (((j - ra) * parent72) - ra)) / ka)
def parent73 : Q := (812824501350654733060788085723423 / 2000000000000000000000000)
theorem idealStep73 :
    (parent72 : Q) < (parent73 : Q) ∧
    (parent73 : Q) = ((min v ((down (grid * (min (boxWidth73 - xi) ((2 * boxWidth73) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint73 : Q := ((((ka * boxWidth73) / 3) + ra) / parent72)
def boxRaw73 : Q := ((pad + boxPoint73) + ra)
theorem boxRaw73Price :
    (boxRaw73 : Q) = (cap : Q) ∧
    ((cap - boxRaw73) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards73 :
    (parent73 : Q) < (boxWidth73 : Q) ∧
    ((boxPoint73 + ra) : Q) = (j : Q) ∧
    (boxWidth73 : Q) < ((2 * parent72) : Q) ∧
    (((8 * b) * parent72) : Q) > ((2 * boxPoint73) : Q) ∧
    ((boxPoint73 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth73 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth73) - parent73) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth74 : Q := ((3 * (((j - ra) * parent73) - ra)) / ka)
def parent74 : Q := (7040817843801720037512618603779399 / 10000000000000000000000000)
theorem idealStep74 :
    (parent73 : Q) < (parent74 : Q) ∧
    (parent74 : Q) = ((min v ((down (grid * (min (boxWidth74 - xi) ((2 * boxWidth74) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint74 : Q := ((((ka * boxWidth74) / 3) + ra) / parent73)
def boxRaw74 : Q := ((pad + boxPoint74) + ra)
theorem boxRaw74Price :
    (boxRaw74 : Q) = (cap : Q) ∧
    ((cap - boxRaw74) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards74 :
    (parent74 : Q) < (boxWidth74 : Q) ∧
    ((boxPoint74 + ra) : Q) = (j : Q) ∧
    (boxWidth74 : Q) < ((2 * parent73) : Q) ∧
    (((8 * b) * parent73) : Q) > ((2 * boxPoint74) : Q) ∧
    ((boxPoint74 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth74 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth74) - parent74) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth75 : Q := ((3 * (((j - ra) * parent74) - ra)) / ka)
def parent75 : Q := (1524717692577295623891604771435349 / 1250000000000000000000000)
theorem idealStep75 :
    (parent74 : Q) < (parent75 : Q) ∧
    (parent75 : Q) = ((min v ((down (grid * (min (boxWidth75 - xi) ((2 * boxWidth75) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint75 : Q := ((((ka * boxWidth75) / 3) + ra) / parent74)
def boxRaw75 : Q := ((pad + boxPoint75) + ra)
theorem boxRaw75Price :
    (boxRaw75 : Q) = (cap : Q) ∧
    ((cap - boxRaw75) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards75 :
    (parent75 : Q) < (boxWidth75 : Q) ∧
    ((boxPoint75 + ra) : Q) = (j : Q) ∧
    (boxWidth75 : Q) < ((2 * parent74) : Q) ∧
    (((8 * b) * parent74) : Q) > ((2 * boxPoint75) : Q) ∧
    ((boxPoint75 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth75 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth75) - parent75) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth76 : Q := ((3 * (((j - ra) * parent75) - ra)) / ka)
def parent76 : Q := (21131763670393425300011576890772517 / 10000000000000000000000000)
theorem idealStep76 :
    (parent75 : Q) < (parent76 : Q) ∧
    (parent76 : Q) = ((min v ((down (grid * (min (boxWidth76 - xi) ((2 * boxWidth76) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint76 : Q := ((((ka * boxWidth76) / 3) + ra) / parent75)
def boxRaw76 : Q := ((pad + boxPoint76) + ra)
theorem boxRaw76Price :
    (boxRaw76 : Q) = (cap : Q) ∧
    ((cap - boxRaw76) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards76 :
    (parent76 : Q) < (boxWidth76 : Q) ∧
    ((boxPoint76 + ra) : Q) = (j : Q) ∧
    (boxWidth76 : Q) < ((2 * parent75) : Q) ∧
    (((8 * b) * parent75) : Q) > ((2 * boxPoint76) : Q) ∧
    ((boxPoint76 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth76 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth76) - parent76) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth77 : Q := ((3 * (((j - ra) * parent76) - ra)) / ka)
def parent77 : Q := (9152338455154572701336980850401629 / 2500000000000000000000000)
theorem idealStep77 :
    (parent76 : Q) < (parent77 : Q) ∧
    (parent77 : Q) = ((min v ((down (grid * (min (boxWidth77 - xi) ((2 * boxWidth77) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint77 : Q := ((((ka * boxWidth77) / 3) + ra) / parent76)
def boxRaw77 : Q := ((pad + boxPoint77) + ra)
theorem boxRaw77Price :
    (boxRaw77 : Q) = (cap : Q) ∧
    ((cap - boxRaw77) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards77 :
    (parent77 : Q) < (boxWidth77 : Q) ∧
    ((boxPoint77 + ra) : Q) = (j : Q) ∧
    (boxWidth77 : Q) < ((2 * parent76) : Q) ∧
    (((8 * b) * parent76) : Q) > ((2 * boxPoint77) : Q) ∧
    ((boxPoint77 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth77 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth77) - parent77) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth78 : Q := ((3 * (((j - ra) * parent77) - ra)) / ka)
def parent78 : Q := (63423233770607767788510600737735303 / 10000000000000000000000000)
theorem idealStep78 :
    (parent77 : Q) < (parent78 : Q) ∧
    (parent78 : Q) = ((min v ((down (grid * (min (boxWidth78 - xi) ((2 * boxWidth78) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint78 : Q := ((((ka * boxWidth78) / 3) + ra) / parent77)
def boxRaw78 : Q := ((pad + boxPoint78) + ra)
theorem boxRaw78Price :
    (boxRaw78 : Q) = (cap : Q) ∧
    ((cap - boxRaw78) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards78 :
    (parent78 : Q) < (boxWidth78 : Q) ∧
    ((boxPoint78 + ra) : Q) = (j : Q) ∧
    (boxWidth78 : Q) < ((2 * parent77) : Q) ∧
    (((8 * b) * parent77) : Q) > ((2 * boxPoint78) : Q) ∧
    ((boxPoint78 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth78 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth78) - parent78) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth79 : Q := ((3 * (((j - ra) * parent78) - ra)) / ka)
def parent79 : Q := (10987647041752866756091514103184921 / 1000000000000000000000000)
theorem idealStep79 :
    (parent78 : Q) < (parent79 : Q) ∧
    (parent79 : Q) = ((min v ((down (grid * (min (boxWidth79 - xi) ((2 * boxWidth79) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint79 : Q := ((((ka * boxWidth79) / 3) + ra) / parent78)
def boxRaw79 : Q := ((pad + boxPoint79) + ra)
theorem boxRaw79Price :
    (boxRaw79 : Q) = (cap : Q) ∧
    ((cap - boxRaw79) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards79 :
    (parent79 : Q) < (boxWidth79 : Q) ∧
    ((boxPoint79 + ra) : Q) = (j : Q) ∧
    (boxWidth79 : Q) < ((2 * parent78) : Q) ∧
    (((8 * b) * parent78) : Q) > ((2 * boxPoint79) : Q) ∧
    ((boxPoint79 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth79 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth79) - parent79) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth80 : Q := ((3 * (((j - ra) * parent79) - ra)) / ka)
def parent80 : Q := (23794195821337214800044425753251767 / 1250000000000000000000000)
theorem idealStep80 :
    (parent79 : Q) < (parent80 : Q) ∧
    (parent80 : Q) = ((min v ((down (grid * (min (boxWidth80 - xi) ((2 * boxWidth80) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint80 : Q := ((((ka * boxWidth80) / 3) + ra) / parent79)
def boxRaw80 : Q := ((pad + boxPoint80) + ra)
theorem boxRaw80Price :
    (boxRaw80 : Q) = (cap : Q) ∧
    ((cap - boxRaw80) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards80 :
    (parent80 : Q) < (boxWidth80 : Q) ∧
    ((boxPoint80 + ra) : Q) = (j : Q) ∧
    (boxWidth80 : Q) < ((2 * parent79) : Q) ∧
    (((8 * b) * parent79) : Q) > ((2 * boxPoint80) : Q) ∧
    ((boxPoint80 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth80 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth80) - parent80) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth81 : Q := ((3 * (((j - ra) * parent80) - ra)) / ka)
def parent81 : Q := (329774702162887040929796749275842263 / 10000000000000000000000000)
theorem idealStep81 :
    (parent80 : Q) < (parent81 : Q) ∧
    (parent81 : Q) = ((min v ((down (grid * (min (boxWidth81 - xi) ((2 * boxWidth81) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint81 : Q := ((((ka * boxWidth81) / 3) + ra) / parent80)
def boxRaw81 : Q := ((pad + boxPoint81) + ra)
theorem boxRaw81Price :
    (boxRaw81 : Q) = (cap : Q) ∧
    ((cap - boxRaw81) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards81 :
    (parent81 : Q) < (boxWidth81 : Q) ∧
    ((boxPoint81 + ra) : Q) = (j : Q) ∧
    (boxWidth81 : Q) < ((2 * parent80) : Q) ∧
    (((8 * b) * parent80) : Q) > ((2 * boxPoint81) : Q) ∧
    ((boxPoint81 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth81 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth81) - parent81) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth82 : Q := ((3 * (((j - ra) * parent81) - ra)) / ka)
def parent82 : Q := (285656203208137675856208955683766749 / 5000000000000000000000000)
theorem idealStep82 :
    (parent81 : Q) < (parent82 : Q) ∧
    (parent82 : Q) = ((min v ((down (grid * (min (boxWidth82 - xi) ((2 * boxWidth82) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint82 : Q := ((((ka * boxWidth82) / 3) + ra) / parent81)
def boxRaw82 : Q := ((pad + boxPoint82) + ra)
theorem boxRaw82Price :
    (boxRaw82 : Q) = (cap : Q) ∧
    ((cap - boxRaw82) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards82 :
    (parent82 : Q) < (boxWidth82 : Q) ∧
    ((boxPoint82 + ra) : Q) = (j : Q) ∧
    (boxWidth82 : Q) < ((2 * parent81) : Q) ∧
    (((8 * b) * parent81) : Q) > ((2 * boxPoint82) : Q) ∧
    ((boxPoint82 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth82 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth82) - parent82) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth83 : Q := ((3 * (((j - ra) * parent82) - ra)) / ka)
def parent83 : Q := (494880085685485816923453367506628757 / 5000000000000000000000000)
theorem idealStep83 :
    (parent82 : Q) < (parent83 : Q) ∧
    (parent83 : Q) = ((min v ((down (grid * (min (boxWidth83 - xi) ((2 * boxWidth83) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint83 : Q := ((((ka * boxWidth83) / 3) + ra) / parent82)
def boxRaw83 : Q := ((pad + boxPoint83) + ra)
theorem boxRaw83Price :
    (boxRaw83 : Q) = (cap : Q) ∧
    ((cap - boxRaw83) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards83 :
    (parent83 : Q) < (boxWidth83 : Q) ∧
    ((boxPoint83 + ra) : Q) = (j : Q) ∧
    (boxWidth83 : Q) < ((2 * parent82) : Q) ∧
    (((8 * b) * parent82) : Q) > ((2 * boxPoint83) : Q) ∧
    ((boxPoint83 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth83 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth83) - parent83) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth84 : Q := ((3 * (((j - ra) * parent83) - ra)) / ka)
def parent84 : Q := (857346336113806780437579128537315579 / 5000000000000000000000000)
theorem idealStep84 :
    (parent83 : Q) < (parent84 : Q) ∧
    (parent84 : Q) = ((min v ((down (grid * (min (boxWidth84 - xi) ((2 * boxWidth84) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint84 : Q := ((((ka * boxWidth84) / 3) + ra) / parent83)
def boxRaw84 : Q := ((pad + boxPoint84) + ra)
theorem boxRaw84Price :
    (boxRaw84 : Q) = (cap : Q) ∧
    ((cap - boxRaw84) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards84 :
    (parent84 : Q) < (boxWidth84 : Q) ∧
    ((boxPoint84 + ra) : Q) = (j : Q) ∧
    (boxWidth84 : Q) < ((2 * parent83) : Q) ∧
    (((8 * b) * parent83) : Q) > ((2 * boxPoint84) : Q) ∧
    ((boxPoint84 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth84 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth84) - parent84) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth85 : Q := ((3 * (((j - ra) * parent84) - ra)) / ka)
def parent85 : Q := (2970589285405035918708261398432012459 / 10000000000000000000000000)
theorem idealStep85 :
    (parent84 : Q) < (parent85 : Q) ∧
    (parent85 : Q) = ((min v ((down (grid * (min (boxWidth85 - xi) ((2 * boxWidth85) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint85 : Q := ((((ka * boxWidth85) / 3) + ra) / parent84)
def boxRaw85 : Q := ((pad + boxPoint85) + ra)
theorem boxRaw85Price :
    (boxRaw85 : Q) = (cap : Q) ∧
    ((cap - boxRaw85) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards85 :
    (parent85 : Q) < (boxWidth85 : Q) ∧
    ((boxPoint85 + ra) : Q) = (j : Q) ∧
    (boxWidth85 : Q) < ((2 * parent84) : Q) ∧
    (((8 * b) * parent84) : Q) > ((2 * boxPoint85) : Q) ∧
    ((boxPoint85 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth85 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth85) - parent85) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth86 : Q := ((3 * (((j - ra) * parent85) - ra)) / ka)
def parent86 : Q := (257317268729748104666950458140676811 / 500000000000000000000000)
theorem idealStep86 :
    (parent85 : Q) < (parent86 : Q) ∧
    (parent86 : Q) = ((min v ((down (grid * (min (boxWidth86 - xi) ((2 * boxWidth86) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint86 : Q := ((((ka * boxWidth86) / 3) + ra) / parent85)
def boxRaw86 : Q := ((pad + boxPoint86) + ra)
theorem boxRaw86Price :
    (boxRaw86 : Q) = (cap : Q) ∧
    ((cap - boxRaw86) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards86 :
    (parent86 : Q) < (boxWidth86 : Q) ∧
    ((boxPoint86 + ra) : Q) = (j : Q) ∧
    (boxWidth86 : Q) < ((2 * parent85) : Q) ∧
    (((8 * b) * parent85) : Q) > ((2 * boxPoint86) : Q) ∧
    ((boxPoint86 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth86 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth86) - parent86) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth87 : Q := ((3 * (((j - ra) * parent86) - ra)) / ka)
def parent87 : Q := (557230993795401695264031488209164521 / 625000000000000000000000)
theorem idealStep87 :
    (parent86 : Q) < (parent87 : Q) ∧
    (parent87 : Q) = ((min v ((down (grid * (min (boxWidth87 - xi) ((2 * boxWidth87) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint87 : Q := ((((ka * boxWidth87) / 3) + ra) / parent86)
def boxRaw87 : Q := ((pad + boxPoint87) + ra)
theorem boxRaw87Price :
    (boxRaw87 : Q) = (cap : Q) ∧
    ((cap - boxRaw87) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards87 :
    (parent87 : Q) < (boxWidth87 : Q) ∧
    ((boxPoint87 + ra) : Q) = (j : Q) ∧
    (boxWidth87 : Q) < ((2 * parent86) : Q) ∧
    (((8 * b) * parent86) : Q) > ((2 * boxPoint87) : Q) ∧
    ((boxPoint87 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth87 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth87) - parent87) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth88 : Q := ((3 * (((j - ra) * parent87) - ra)) / ka)
def parent88 : Q := (772292059785318382389292754198997919 / 500000000000000000000000)
theorem idealStep88 :
    (parent87 : Q) < (parent88 : Q) ∧
    (parent88 : Q) = ((min v ((down (grid * (min (boxWidth88 - xi) ((2 * boxWidth88) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint88 : Q := ((((ka * boxWidth88) / 3) + ra) / parent87)
def boxRaw88 : Q := ((pad + boxPoint88) + ra)
theorem boxRaw88Price :
    (boxRaw88 : Q) = (cap : Q) ∧
    ((cap - boxRaw88) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards88 :
    (parent88 : Q) < (boxWidth88 : Q) ∧
    ((boxPoint88 + ra) : Q) = (j : Q) ∧
    (boxWidth88 : Q) < ((2 * parent87) : Q) ∧
    (((8 * b) * parent87) : Q) > ((2 * boxPoint88) : Q) ∧
    ((boxPoint88 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth88 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth88) - parent88) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth89 : Q := ((3 * (((j - ra) * parent88) - ra)) / ka)
def parent89 : Q := (26758877029843430290466928741715200431 / 10000000000000000000000000)
theorem idealStep89 :
    (parent88 : Q) < (parent89 : Q) ∧
    (parent89 : Q) = ((min v ((down (grid * (min (boxWidth89 - xi) ((2 * boxWidth89) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint89 : Q := ((((ka * boxWidth89) / 3) + ra) / parent88)
def boxRaw89 : Q := ((pad + boxPoint89) + ra)
theorem boxRaw89Price :
    (boxRaw89 : Q) = (cap : Q) ∧
    ((cap - boxRaw89) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards89 :
    (parent89 : Q) < (boxWidth89 : Q) ∧
    ((boxPoint89 + ra) : Q) = (j : Q) ∧
    (boxWidth89 : Q) < ((2 * parent88) : Q) ∧
    (((8 * b) * parent88) : Q) > ((2 * boxPoint89) : Q) ∧
    ((boxPoint89 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth89 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth89) - parent89) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth90 : Q := ((3 * (((j - ra) * parent89) - ra)) / ka)
def parent90 : Q := (46357947801340316537113066366490519159 / 10000000000000000000000000)
theorem idealStep90 :
    (parent89 : Q) < (parent90 : Q) ∧
    (parent90 : Q) = ((min v ((down (grid * (min (boxWidth90 - xi) ((2 * boxWidth90) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint90 : Q := ((((ka * boxWidth90) / 3) + ra) / parent89)
def boxRaw90 : Q := ((pad + boxPoint90) + ra)
theorem boxRaw90Price :
    (boxRaw90 : Q) = (cap : Q) ∧
    ((cap - boxRaw90) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards90 :
    (parent90 : Q) < (boxWidth90 : Q) ∧
    ((boxPoint90 + ra) : Q) = (j : Q) ∧
    (boxWidth90 : Q) < ((2 * parent89) : Q) ∧
    (((8 * b) * parent89) : Q) > ((2 * boxPoint90) : Q) ∧
    ((boxPoint90 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth90 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth90) - parent90) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth91 : Q := ((3 * (((j - ra) * parent90) - ra)) / ka)
def parent91 : Q := (80312014661718451686393282861160786303 / 10000000000000000000000000)
theorem idealStep91 :
    (parent90 : Q) < (parent91 : Q) ∧
    (parent91 : Q) = ((min v ((down (grid * (min (boxWidth91 - xi) ((2 * boxWidth91) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint91 : Q := ((((ka * boxWidth91) / 3) + ra) / parent90)
def boxRaw91 : Q := ((pad + boxPoint91) + ra)
theorem boxRaw91Price :
    (boxRaw91 : Q) = (cap : Q) ∧
    ((cap - boxRaw91) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards91 :
    (parent91 : Q) < (boxWidth91 : Q) ∧
    ((boxPoint91 + ra) : Q) = (j : Q) ∧
    (boxWidth91 : Q) < ((2 * parent90) : Q) ∧
    (((8 * b) * parent90) : Q) > ((2 * boxPoint91) : Q) ∧
    ((boxPoint91 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth91 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth91) - parent91) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth92 : Q := ((3 * (((j - ra) * parent91) - ra)) / ka)
def parent92 : Q := (34783785763472636366514859377760203423 / 2500000000000000000000000)
theorem idealStep92 :
    (parent91 : Q) < (parent92 : Q) ∧
    (parent92 : Q) = ((min v ((down (grid * (min (boxWidth92 - xi) ((2 * boxWidth92) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint92 : Q := ((((ka * boxWidth92) / 3) + ra) / parent91)
def boxRaw92 : Q := ((pad + boxPoint92) + ra)
theorem boxRaw92Price :
    (boxRaw92 : Q) = (cap : Q) ∧
    ((cap - boxRaw92) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards92 :
    (parent92 : Q) < (boxWidth92 : Q) ∧
    ((boxPoint92 + ra) : Q) = (j : Q) ∧
    (boxWidth92 : Q) < ((2 * parent91) : Q) ∧
    (((8 * b) * parent91) : Q) > ((2 * boxPoint92) : Q) ∧
    ((boxPoint92 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth92 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth92) - parent92) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth93 : Q := ((3 * (((j - ra) * parent92) - ra)) / ka)
def parent93 : Q := (120521120744928818265486225073979854677 / 5000000000000000000000000)
theorem idealStep93 :
    (parent92 : Q) < (parent93 : Q) ∧
    (parent93 : Q) = ((min v ((down (grid * (min (boxWidth93 - xi) ((2 * boxWidth93) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint93 : Q := ((((ka * boxWidth93) / 3) + ra) / parent92)
def boxRaw93 : Q := ((pad + boxPoint93) + ra)
theorem boxRaw93Price :
    (boxRaw93 : Q) = (cap : Q) ∧
    ((cap - boxRaw93) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards93 :
    (parent93 : Q) < (boxWidth93 : Q) ∧
    ((boxPoint93 + ra) : Q) = (j : Q) ∧
    (boxWidth93 : Q) < ((2 * parent92) : Q) ∧
    (((8 * b) * parent92) : Q) > ((2 * boxPoint93) : Q) ∧
    ((boxPoint93 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth93 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth93) - parent93) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth94 : Q := ((3 * (((j - ra) * parent93) - ra)) / ka)
def parent94 : Q := (417589409168547112862456882661817159803 / 10000000000000000000000000)
theorem idealStep94 :
    (parent93 : Q) < (parent94 : Q) ∧
    (parent94 : Q) = ((min v ((down (grid * (min (boxWidth94 - xi) ((2 * boxWidth94) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint94 : Q := ((((ka * boxWidth94) / 3) + ra) / parent93)
def boxRaw94 : Q := ((pad + boxPoint94) + ra)
theorem boxRaw94Price :
    (boxRaw94 : Q) = (cap : Q) ∧
    ((cap - boxRaw94) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards94 :
    (parent94 : Q) < (boxWidth94 : Q) ∧
    ((boxPoint94 + ra) : Q) = (j : Q) ∧
    (boxWidth94 : Q) < ((2 * parent93) : Q) ∧
    (((8 * b) * parent93) : Q) > ((2 * boxPoint94) : Q) ∧
    ((boxPoint94 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth94 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth94) - parent94) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth95 : Q := ((3 * (((j - ra) * parent94) - ra)) / ka)
def parent95 : Q := (361722728704949264723412287501114266529 / 5000000000000000000000000)
theorem idealStep95 :
    (parent94 : Q) < (parent95 : Q) ∧
    (parent95 : Q) = ((min v ((down (grid * (min (boxWidth95 - xi) ((2 * boxWidth95) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint95 : Q := ((((ka * boxWidth95) / 3) + ra) / parent94)
def boxRaw95 : Q := ((pad + boxPoint95) + ra)
theorem boxRaw95Price :
    (boxRaw95 : Q) = (cap : Q) ∧
    ((cap - boxRaw95) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards95 :
    (parent95 : Q) < (boxWidth95 : Q) ∧
    ((boxPoint95 + ra) : Q) = (j : Q) ∧
    (boxWidth95 : Q) < ((2 * parent94) : Q) ∧
    (((8 * b) * parent94) : Q) > ((2 * boxPoint95) : Q) ∧
    ((boxPoint95 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth95 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth95) - parent95) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth96 : Q := ((3 * (((j - ra) * parent95) - ra)) / ka)
def parent96 : Q := (1253320410805187678032396139863110095551 / 10000000000000000000000000)
theorem idealStep96 :
    (parent95 : Q) < (parent96 : Q) ∧
    (parent96 : Q) = ((min v ((down (grid * (min (boxWidth96 - xi) ((2 * boxWidth96) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint96 : Q := ((((ka * boxWidth96) / 3) + ra) / parent95)
def boxRaw96 : Q := ((pad + boxPoint96) + ra)
theorem boxRaw96Price :
    (boxRaw96 : Q) = (cap : Q) ∧
    ((cap - boxRaw96) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards96 :
    (parent96 : Q) < (boxWidth96 : Q) ∧
    ((boxPoint96 + ra) : Q) = (j : Q) ∧
    (boxWidth96 : Q) < ((2 * parent95) : Q) ∧
    (((8 * b) * parent95) : Q) > ((2 * boxPoint96) : Q) ∧
    ((boxPoint96 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth96 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth96) - parent96) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth97 : Q := ((3 * (((j - ra) * parent96) - ra)) / ka)
def parent97 : Q := (1085646496257476434359501467355088169377 / 5000000000000000000000000)
theorem idealStep97 :
    (parent96 : Q) < (parent97 : Q) ∧
    (parent97 : Q) = ((min v ((down (grid * (min (boxWidth97 - xi) ((2 * boxWidth97) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint97 : Q := ((((ka * boxWidth97) / 3) + ra) / parent96)
def boxRaw97 : Q := ((pad + boxPoint97) + ra)
theorem boxRaw97Price :
    (boxRaw97 : Q) = (cap : Q) ∧
    ((cap - boxRaw97) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards97 :
    (parent97 : Q) < (boxWidth97 : Q) ∧
    ((boxPoint97 + ra) : Q) = (j : Q) ∧
    (boxWidth97 : Q) < ((2 * parent96) : Q) ∧
    (((8 * b) * parent96) : Q) > ((2 * boxPoint97) : Q) ∧
    ((boxPoint97 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth97 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth97) - parent97) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth98 : Q := ((3 * (((j - ra) * parent97) - ra)) / ka)
def parent98 : Q := (3761618512472589191911824935220288432441 / 10000000000000000000000000)
theorem idealStep98 :
    (parent97 : Q) < (parent98 : Q) ∧
    (parent98 : Q) = ((min v ((down (grid * (min (boxWidth98 - xi) ((2 * boxWidth98) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint98 : Q := ((((ka * boxWidth98) / 3) + ra) / parent97)
def boxRaw98 : Q := ((pad + boxPoint98) + ra)
theorem boxRaw98Price :
    (boxRaw98 : Q) = (cap : Q) ∧
    ((cap - boxRaw98) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards98 :
    (parent98 : Q) < (boxWidth98 : Q) ∧
    ((boxPoint98 + ra) : Q) = (j : Q) ∧
    (boxWidth98 : Q) < ((2 * parent97) : Q) ∧
    (((8 * b) * parent97) : Q) > ((2 * boxPoint98) : Q) ∧
    ((boxPoint98 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth98 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth98) - parent98) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth99 : Q := ((3 * (((j - ra) * parent98) - ra)) / ka)
def parent99 : Q := (6516750103350715679592302085771145713159 / 10000000000000000000000000)
theorem idealStep99 :
    (parent98 : Q) < (parent99 : Q) ∧
    (parent99 : Q) = ((min v ((down (grid * (min (boxWidth99 - xi) ((2 * boxWidth99) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint99 : Q := ((((ka * boxWidth99) / 3) + ra) / parent98)
def boxRaw99 : Q := ((pad + boxPoint99) + ra)
theorem boxRaw99Price :
    (boxRaw99 : Q) = (cap : Q) ∧
    ((cap - boxRaw99) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards99 :
    (parent99 : Q) < (boxWidth99 : Q) ∧
    ((boxPoint99 + ra) : Q) = (j : Q) ∧
    (boxWidth99 : Q) < ((2 * parent98) : Q) ∧
    (((8 * b) * parent98) : Q) > ((2 * boxPoint99) : Q) ∧
    ((boxPoint99 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth99 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth99) - parent99) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth100 : Q := ((3 * (((j - ra) * parent99) - ra)) / ka)
def parent100 : Q := (11289829569029441220686904126305859607247 / 10000000000000000000000000)
theorem idealStep100 :
    (parent99 : Q) < (parent100 : Q) ∧
    (parent100 : Q) = ((min v ((down (grid * (min (boxWidth100 - xi) ((2 * boxWidth100) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint100 : Q := ((((ka * boxWidth100) / 3) + ra) / parent99)
def boxRaw100 : Q := ((pad + boxPoint100) + ra)
theorem boxRaw100Price :
    (boxRaw100 : Q) = (cap : Q) ∧
    ((cap - boxRaw100) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards100 :
    (parent100 : Q) < (boxWidth100 : Q) ∧
    ((boxPoint100 + ra) : Q) = (j : Q) ∧
    (boxWidth100 : Q) < ((2 * parent99) : Q) ∧
    (((8 * b) * parent99) : Q) > ((2 * boxPoint100) : Q) ∧
    ((boxPoint100 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth100 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth100) - parent100) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth101 : Q := ((3 * (((j - ra) * parent100) - ra)) / ka)
def parent101 : Q := (19558867483992568949129347835246918575243 / 10000000000000000000000000)
theorem idealStep101 :
    (parent100 : Q) < (parent101 : Q) ∧
    (parent101 : Q) = ((min v ((down (grid * (min (boxWidth101 - xi) ((2 * boxWidth101) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint101 : Q := ((((ka * boxWidth101) / 3) + ra) / parent100)
def boxRaw101 : Q := ((pad + boxPoint101) + ra)
theorem boxRaw101Price :
    (boxRaw101 : Q) = (cap : Q) ∧
    ((cap - boxRaw101) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards101 :
    (parent101 : Q) < (boxWidth101 : Q) ∧
    ((boxPoint101 + ra) : Q) = (j : Q) ∧
    (boxWidth101 : Q) < ((2 * parent100) : Q) ∧
    (((8 * b) * parent100) : Q) > ((2 * boxPoint101) : Q) ∧
    ((boxPoint101 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth101 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth101) - parent101) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth102 : Q := ((3 * (((j - ra) * parent101) - ra)) / ka)
def parent102 : Q := (2117776086196427138019328967405549226137 / 625000000000000000000000)
theorem idealStep102 :
    (parent101 : Q) < (parent102 : Q) ∧
    (parent102 : Q) = ((min v ((down (grid * (min (boxWidth102 - xi) ((2 * boxWidth102) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint102 : Q := ((((ka * boxWidth102) / 3) + ra) / parent101)
def boxRaw102 : Q := ((pad + boxPoint102) + ra)
theorem boxRaw102Price :
    (boxRaw102 : Q) = (cap : Q) ∧
    ((cap - boxRaw102) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards102 :
    (parent102 : Q) < (boxWidth102 : Q) ∧
    ((boxPoint102 + ra) : Q) = (j : Q) ∧
    (boxWidth102 : Q) < ((2 * parent101) : Q) ∧
    (((8 * b) * parent101) : Q) > ((2 * boxPoint102) : Q) ∧
    ((boxPoint102 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth102 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth102) - parent102) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth103 : Q := ((3 * (((j - ra) * parent102) - ra)) / ka)
def parent103 : Q := (58702465368387647553169160028814796641107 / 10000000000000000000000000)
theorem idealStep103 :
    (parent102 : Q) < (parent103 : Q) ∧
    (parent103 : Q) = ((min v ((down (grid * (min (boxWidth103 - xi) ((2 * boxWidth103) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint103 : Q := ((((ka * boxWidth103) / 3) + ra) / parent102)
def boxRaw103 : Q := ((pad + boxPoint103) + ra)
theorem boxRaw103Price :
    (boxRaw103 : Q) = (cap : Q) ∧
    ((cap - boxRaw103) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards103 :
    (parent103 : Q) < (boxWidth103 : Q) ∧
    ((boxPoint103 + ra) : Q) = (j : Q) ∧
    (boxWidth103 : Q) < ((2 * parent102) : Q) ∧
    (((8 * b) * parent102) : Q) > ((2 * boxPoint103) : Q) ∧
    ((boxPoint103 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth103 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth103) - parent103) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth104 : Q := ((3 * (((j - ra) * parent103) - ra)) / ka)
def parent104 : Q := (50849028946973786644766460220771284805139 / 5000000000000000000000000)
theorem idealStep104 :
    (parent103 : Q) < (parent104 : Q) ∧
    (parent104 : Q) = ((min v ((down (grid * (min (boxWidth104 - xi) ((2 * boxWidth104) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint104 : Q := ((((ka * boxWidth104) / 3) + ra) / parent103)
def boxRaw104 : Q := ((pad + boxPoint104) + ra)
theorem boxRaw104Price :
    (boxRaw104 : Q) = (cap : Q) ∧
    ((cap - boxRaw104) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards104 :
    (parent104 : Q) < (boxWidth104 : Q) ∧
    ((boxPoint104 + ra) : Q) = (j : Q) ∧
    (boxWidth104 : Q) < ((2 * parent103) : Q) ∧
    (((8 * b) * parent103) : Q) > ((2 * boxPoint104) : Q) ∧
    ((boxPoint104 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth104 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth104) - parent104) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth105 : Q := ((3 * (((j - ra) * parent104) - ra)) / ka)
def parent105 : Q := (35237003810645184562948566979574511416153 / 2000000000000000000000000)
theorem idealStep105 :
    (parent104 : Q) < (parent105 : Q) ∧
    (parent105 : Q) = ((min v ((down (grid * (min (boxWidth105 - xi) ((2 * boxWidth105) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint105 : Q := ((((ka * boxWidth105) / 3) + ra) / parent104)
def boxRaw105 : Q := ((pad + boxPoint105) + ra)
theorem boxRaw105Price :
    (boxRaw105 : Q) = (cap : Q) ∧
    ((cap - boxRaw105) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards105 :
    (parent105 : Q) < (boxWidth105 : Q) ∧
    ((boxPoint105 + ra) : Q) = (j : Q) ∧
    (boxWidth105 : Q) < ((2 * parent104) : Q) ∧
    (((8 * b) * parent104) : Q) > ((2 * boxPoint105) : Q) ∧
    ((boxPoint105 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth105 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth105) - parent105) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth106 : Q := ((3 * (((j - ra) * parent105) - ra)) / ka)
def parent106 : Q := (30522865019856938598486323623789977295273 / 1000000000000000000000000)
theorem idealStep106 :
    (parent105 : Q) < (parent106 : Q) ∧
    (parent106 : Q) = ((min v ((down (grid * (min (boxWidth106 - xi) ((2 * boxWidth106) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint106 : Q := ((((ka * boxWidth106) / 3) + ra) / parent105)
def boxRaw106 : Q := ((pad + boxPoint106) + ra)
theorem boxRaw106Price :
    (boxRaw106 : Q) = (cap : Q) ∧
    ((cap - boxRaw106) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards106 :
    (parent106 : Q) < (boxWidth106 : Q) ∧
    ((boxPoint106 + ra) : Q) = (j : Q) ∧
    (boxWidth106 : Q) < ((2 * parent105) : Q) ∧
    (((8 * b) * parent105) : Q) > ((2 * boxPoint106) : Q) ∧
    ((boxPoint106 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth106 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth106) - parent106) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth107 : Q := ((3 * (((j - ra) * parent106) - ra)) / ka)
def parent107 : Q := (66098503580698454005299899252619338481119 / 1250000000000000000000000)
theorem idealStep107 :
    (parent106 : Q) < (parent107 : Q) ∧
    (parent107 : Q) = ((min v ((down (grid * (min (boxWidth107 - xi) ((2 * boxWidth107) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint107 : Q := ((((ka * boxWidth107) / 3) + ra) / parent106)
def boxRaw107 : Q := ((pad + boxPoint107) + ra)
theorem boxRaw107Price :
    (boxRaw107 : Q) = (cap : Q) ∧
    ((cap - boxRaw107) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards107 :
    (parent107 : Q) < (boxWidth107 : Q) ∧
    ((boxPoint107 + ra) : Q) = (j : Q) ∧
    (boxWidth107 : Q) < ((2 * parent106) : Q) ∧
    (((8 * b) * parent106) : Q) > ((2 * boxPoint107) : Q) ∧
    ((boxPoint107 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth107 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth107) - parent107) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth108 : Q := ((3 * (((j - ra) * parent107) - ra)) / ka)
def parent108 : Q := (916089557965739672121757077079782690896947 / 10000000000000000000000000)
theorem idealStep108 :
    (parent107 : Q) < (parent108 : Q) ∧
    (parent108 : Q) = ((min v ((down (grid * (min (boxWidth108 - xi) ((2 * boxWidth108) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint108 : Q := ((((ka * boxWidth108) / 3) + ra) / parent107)
def boxRaw108 : Q := ((pad + boxPoint108) + ra)
theorem boxRaw108Price :
    (boxRaw108 : Q) = (cap : Q) ∧
    ((cap - boxRaw108) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards108 :
    (parent108 : Q) < (boxWidth108 : Q) ∧
    ((boxPoint108 + ra) : Q) = (j : Q) ∧
    (boxWidth108 : Q) < ((2 * parent107) : Q) ∧
    (((8 * b) * parent107) : Q) > ((2 * boxPoint108) : Q) ∧
    ((boxPoint108 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth108 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth108) - parent108) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth109 : Q := ((3 * (((j - ra) * parent108) - ra)) / ka)
def parent109 : Q := (1587063308455379526453347413782349277298877 / 10000000000000000000000000)
theorem idealStep109 :
    (parent108 : Q) < (parent109 : Q) ∧
    (parent109 : Q) = ((min v ((down (grid * (min (boxWidth109 - xi) ((2 * boxWidth109) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint109 : Q := ((((ka * boxWidth109) / 3) + ra) / parent108)
def boxRaw109 : Q := ((pad + boxPoint109) + ra)
theorem boxRaw109Price :
    (boxRaw109 : Q) = (cap : Q) ∧
    ((cap - boxRaw109) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards109 :
    (parent109 : Q) < (boxWidth109 : Q) ∧
    ((boxPoint109 + ra) : Q) = (j : Q) ∧
    (boxWidth109 : Q) < ((2 * parent108) : Q) ∧
    (((8 * b) * parent108) : Q) > ((2 * boxPoint109) : Q) ∧
    ((boxPoint109 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth109 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth109) - parent109) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth110 : Q := ((3 * (((j - ra) * parent109) - ra)) / ka)
def parent110 : Q := (2749480029702001286965232148287080554599259 / 10000000000000000000000000)
theorem idealStep110 :
    (parent109 : Q) < (parent110 : Q) ∧
    (parent110 : Q) = ((min v ((down (grid * (min (boxWidth110 - xi) ((2 * boxWidth110) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint110 : Q := ((((ka * boxWidth110) / 3) + ra) / parent109)
def boxRaw110 : Q := ((pad + boxPoint110) + ra)
theorem boxRaw110Price :
    (boxRaw110 : Q) = (cap : Q) ∧
    ((cap - boxRaw110) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards110 :
    (parent110 : Q) < (boxWidth110 : Q) ∧
    ((boxPoint110 + ra) : Q) = (j : Q) ∧
    (boxWidth110 : Q) < ((2 * parent109) : Q) ∧
    (((8 * b) * parent109) : Q) > ((2 * boxPoint110) : Q) ∧
    ((boxPoint110 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth110 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth110) - parent110) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth111 : Q := ((3 * (((j - ra) * parent110) - ra)) / ka)
def parent111 : Q := (4763288517512001995339826535724792450276867 / 10000000000000000000000000)
theorem idealStep111 :
    (parent110 : Q) < (parent111 : Q) ∧
    (parent111 : Q) = ((min v ((down (grid * (min (boxWidth111 - xi) ((2 * boxWidth111) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint111 : Q := ((((ka * boxWidth111) / 3) + ra) / parent110)
def boxRaw111 : Q := ((pad + boxPoint111) + ra)
theorem boxRaw111Price :
    (boxRaw111 : Q) = (cap : Q) ∧
    ((cap - boxRaw111) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards111 :
    (parent111 : Q) < (boxWidth111 : Q) ∧
    ((boxPoint111 + ra) : Q) = (j : Q) ∧
    (boxWidth111 : Q) < ((2 * parent110) : Q) ∧
    (((8 * b) * parent110) : Q) > ((2 * boxPoint111) : Q) ∧
    ((boxPoint111 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth111 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth111) - parent111) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth112 : Q := ((3 * (((j - ra) * parent111) - ra)) / ka)
def parent112 : Q := (8252075758310124444475352829634539667329451 / 10000000000000000000000000)
theorem idealStep112 :
    (parent111 : Q) < (parent112 : Q) ∧
    (parent112 : Q) = ((min v ((down (grid * (min (boxWidth112 - xi) ((2 * boxWidth112) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint112 : Q := ((((ka * boxWidth112) / 3) + ra) / parent111)
def boxRaw112 : Q := ((pad + boxPoint112) + ra)
theorem boxRaw112Price :
    (boxRaw112 : Q) = (cap : Q) ∧
    ((cap - boxRaw112) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards112 :
    (parent112 : Q) < (boxWidth112 : Q) ∧
    ((boxPoint112 + ra) : Q) = (j : Q) ∧
    (boxWidth112 : Q) < ((2 * parent111) : Q) ∧
    (((8 * b) * parent111) : Q) > ((2 * boxPoint112) : Q) ∧
    ((boxPoint112 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth112 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth112) - parent112) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth113 : Q := ((3 * (((j - ra) * parent112) - ra)) / ka)
def parent113 : Q := (893510256497889550075507425202422657682887 / 625000000000000000000000)
theorem idealStep113 :
    (parent112 : Q) < (parent113 : Q) ∧
    (parent113 : Q) = ((min v ((down (grid * (min (boxWidth113 - xi) ((2 * boxWidth113) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint113 : Q := ((((ka * boxWidth113) / 3) + ra) / parent112)
def boxRaw113 : Q := ((pad + boxPoint113) + ra)
theorem boxRaw113Price :
    (boxRaw113 : Q) = (cap : Q) ∧
    ((cap - boxRaw113) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards113 :
    (parent113 : Q) < (boxWidth113 : Q) ∧
    ((boxPoint113 + ra) : Q) = (j : Q) ∧
    (boxWidth113 : Q) < ((2 * parent112) : Q) ∧
    (((8 * b) * parent112) : Q) > ((2 * boxPoint113) : Q) ∧
    ((boxPoint113 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth113 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth113) - parent113) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth114 : Q := ((3 * (((j - ra) * parent113) - ra)) / ka)
def parent114 : Q := (24767139090030121457452906106133730079577777 / 10000000000000000000000000)
theorem idealStep114 :
    (parent113 : Q) < (parent114 : Q) ∧
    (parent114 : Q) = ((min v ((down (grid * (min (boxWidth114 - xi) ((2 * boxWidth114) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint114 : Q := ((((ka * boxWidth114) / 3) + ra) / parent113)
def boxRaw114 : Q := ((pad + boxPoint114) + ra)
theorem boxRaw114Price :
    (boxRaw114 : Q) = (cap : Q) ∧
    ((cap - boxRaw114) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards114 :
    (parent114 : Q) < (boxWidth114 : Q) ∧
    ((boxPoint114 + ra) : Q) = (j : Q) ∧
    (boxWidth114 : Q) < ((2 * parent113) : Q) ∧
    (((8 * b) * parent113) : Q) > ((2 * boxPoint114) : Q) ∧
    ((boxPoint114 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth114 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth114) - parent114) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth115 : Q := ((3 * (((j - ra) * parent114) - ra)) / ka)
def parent115 : Q := (42907396294836693306710904411795546964544909 / 10000000000000000000000000)
theorem idealStep115 :
    (parent114 : Q) < (parent115 : Q) ∧
    (parent115 : Q) = ((min v ((down (grid * (min (boxWidth115 - xi) ((2 * boxWidth115) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint115 : Q := ((((ka * boxWidth115) / 3) + ra) / parent114)
def boxRaw115 : Q := ((pad + boxPoint115) + ra)
theorem boxRaw115Price :
    (boxRaw115 : Q) = (cap : Q) ∧
    ((cap - boxRaw115) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards115 :
    (parent115 : Q) < (boxWidth115 : Q) ∧
    ((boxPoint115 + ra) : Q) = (j : Q) ∧
    (boxWidth115 : Q) < ((2 * parent114) : Q) ∧
    (((8 * b) * parent114) : Q) > ((2 * boxPoint115) : Q) ∧
    ((boxPoint115 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth115 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth115) - parent115) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth116 : Q := ((3 * (((j - ra) * parent115) - ra)) / ka)
def parent116 : Q := (74334167144208763906275159284933809497896781 / 10000000000000000000000000)
theorem idealStep116 :
    (parent115 : Q) < (parent116 : Q) ∧
    (parent116 : Q) = ((min v ((down (grid * (min (boxWidth116 - xi) ((2 * boxWidth116) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint116 : Q := ((((ka * boxWidth116) / 3) + ra) / parent115)
def boxRaw116 : Q := ((pad + boxPoint116) + ra)
theorem boxRaw116Price :
    (boxRaw116 : Q) = (cap : Q) ∧
    ((cap - boxRaw116) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards116 :
    (parent116 : Q) < (boxWidth116 : Q) ∧
    ((boxPoint116 + ra) : Q) = (j : Q) ∧
    (boxWidth116 : Q) < ((2 * parent115) : Q) ∧
    (((8 * b) * parent115) : Q) > ((2 * boxPoint116) : Q) ∧
    ((boxPoint116 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth116 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth116) - parent116) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth117 : Q := ((3 * (((j - ra) * parent116) - ra)) / ka)
def parent117 : Q := (128778925830279074491802014551456870216244089 / 10000000000000000000000000)
theorem idealStep117 :
    (parent116 : Q) < (parent117 : Q) ∧
    (parent117 : Q) = ((min v ((down (grid * (min (boxWidth117 - xi) ((2 * boxWidth117) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint117 : Q := ((((ka * boxWidth117) / 3) + ra) / parent116)
def boxRaw117 : Q := ((pad + boxPoint117) + ra)
theorem boxRaw117Price :
    (boxRaw117 : Q) = (cap : Q) ∧
    ((cap - boxRaw117) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards117 :
    (parent117 : Q) < (boxWidth117 : Q) ∧
    ((boxPoint117 + ra) : Q) = (j : Q) ∧
    (boxWidth117 : Q) < ((2 * parent116) : Q) ∧
    (((8 * b) * parent116) : Q) > ((2 * boxPoint117) : Q) ∧
    ((boxPoint117 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth117 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth117) - parent117) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth118 : Q := ((3 * (((j - ra) * parent117) - ra)) / ka)
def parent118 : Q := (223100794360518349987532409218525999419864593 / 10000000000000000000000000)
theorem idealStep118 :
    (parent117 : Q) < (parent118 : Q) ∧
    (parent118 : Q) = ((min v ((down (grid * (min (boxWidth118 - xi) ((2 * boxWidth118) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint118 : Q := ((((ka * boxWidth118) / 3) + ra) / parent117)
def boxRaw118 : Q := ((pad + boxPoint118) + ra)
theorem boxRaw118Price :
    (boxRaw118 : Q) = (cap : Q) ∧
    ((cap - boxRaw118) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards118 :
    (parent118 : Q) < (boxWidth118 : Q) ∧
    ((boxPoint118 + ra) : Q) = (j : Q) ∧
    (boxWidth118 : Q) < ((2 * parent117) : Q) ∧
    (((8 * b) * parent117) : Q) > ((2 * boxPoint118) : Q) ∧
    ((boxPoint118 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth118 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth118) - parent118) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth119 : Q := ((3 * (((j - ra) * parent118) - ra)) / ka)
def parent119 : Q := 36893488147419103232
theorem idealStep119 :
    (parent118 : Q) < (parent119 : Q) ∧
    (parent119 : Q) = ((min v ((down (grid * (min (boxWidth119 - xi) ((2 * boxWidth119) - ((j + (3 * xi)) / b))))) / grid)) : Q) := by decide +kernel

def boxPoint119 : Q := ((((ka * boxWidth119) / 3) + ra) / parent118)
def boxRaw119 : Q := ((pad + boxPoint119) + ra)
theorem boxRaw119Price :
    (boxRaw119 : Q) = (cap : Q) ∧
    ((cap - boxRaw119) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards119 :
    (parent119 : Q) < (boxWidth119 : Q) ∧
    ((boxPoint119 + ra) : Q) = (j : Q) ∧
    (boxWidth119 : Q) < ((2 * parent118) : Q) ∧
    (((8 * b) * parent118) : Q) > ((2 * boxPoint119) : Q) ∧
    ((boxPoint119 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth119 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth119) - parent119) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

def boxWidth120 : Q := ((3 * (((j - ra) * parent119) - ra)) / ka)
def parent120 : Q := v
theorem entryCeiling :
    (parent119 : Q) = (v : Q) := by decide +kernel

def boxPoint120 : Q := ((((ka * boxWidth120) / 3) + ra) / parent119)
def boxRaw120 : Q := ((pad + boxPoint120) + ra)
theorem boxRaw120Price :
    (boxRaw120 : Q) = (cap : Q) ∧
    ((cap - boxRaw120) : Q) = (0 : Q) := by decide +kernel

theorem boxGuards120 :
    (parent120 : Q) < (boxWidth120 : Q) ∧
    ((boxPoint120 + ra) : Q) = (j : Q) ∧
    (boxWidth120 : Q) < ((2 * parent119) : Q) ∧
    (((8 * b) * parent119) : Q) > ((2 * boxPoint120) : Q) ∧
    ((boxPoint120 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    ((15 * (1 + ((boxWidth120 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((((((2 * boxWidth120) - (parent120 + parent119)) * b) - j) - (2 * xi)) : Q) ≥ (xi : Q) := by decide +kernel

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
  boxRaw23,
  boxRaw24,
  boxRaw25,
  boxRaw26,
  boxRaw27,
  boxRaw28,
  boxRaw29,
  boxRaw30,
  boxRaw31,
  boxRaw32,
  boxRaw33,
  boxRaw34,
  boxRaw35,
  boxRaw36,
  boxRaw37,
  boxRaw38,
  boxRaw39,
  boxRaw40,
  boxRaw41,
  boxRaw42,
  boxRaw43,
  boxRaw44,
  boxRaw45,
  boxRaw46,
  boxRaw47,
  boxRaw48,
  boxRaw49,
  boxRaw50,
  boxRaw51,
  boxRaw52,
  boxRaw53,
  boxRaw54,
  boxRaw55,
  boxRaw56,
  boxRaw57,
  boxRaw58,
  boxRaw59,
  boxRaw60,
  boxRaw61,
  boxRaw62,
  boxRaw63,
  boxRaw64,
  boxRaw65,
  boxRaw66,
  boxRaw67,
  boxRaw68,
  boxRaw69,
  boxRaw70,
  boxRaw71,
  boxRaw72,
  boxRaw73,
  boxRaw74,
  boxRaw75,
  boxRaw76,
  boxRaw77,
  boxRaw78,
  boxRaw79,
  boxRaw80,
  boxRaw81,
  boxRaw82,
  boxRaw83,
  boxRaw84,
  boxRaw85,
  boxRaw86,
  boxRaw87,
  boxRaw88,
  boxRaw89,
  boxRaw90,
  boxRaw91,
  boxRaw92,
  boxRaw93,
  boxRaw94,
  boxRaw95,
  boxRaw96,
  boxRaw97,
  boxRaw98,
  boxRaw99,
  boxRaw100,
  boxRaw101,
  boxRaw102,
  boxRaw103,
  boxRaw104,
  boxRaw105,
  boxRaw106,
  boxRaw107,
  boxRaw108,
  boxRaw109,
  boxRaw110,
  boxRaw111,
  boxRaw112,
  boxRaw113,
  boxRaw114,
  boxRaw115,
  boxRaw116,
  boxRaw117,
  boxRaw118,
  boxRaw119,
  boxRaw120]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 120 ∧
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
#print axioms idealStep23
#print axioms boxRaw23Price
#print axioms boxGuards23
#print axioms idealStep24
#print axioms boxRaw24Price
#print axioms boxGuards24
#print axioms idealStep25
#print axioms boxRaw25Price
#print axioms boxGuards25
#print axioms idealStep26
#print axioms boxRaw26Price
#print axioms boxGuards26
#print axioms idealStep27
#print axioms boxRaw27Price
#print axioms boxGuards27
#print axioms idealStep28
#print axioms boxRaw28Price
#print axioms boxGuards28
#print axioms idealStep29
#print axioms boxRaw29Price
#print axioms boxGuards29
#print axioms idealStep30
#print axioms boxRaw30Price
#print axioms boxGuards30
#print axioms idealStep31
#print axioms boxRaw31Price
#print axioms boxGuards31
#print axioms idealStep32
#print axioms boxRaw32Price
#print axioms boxGuards32
#print axioms idealStep33
#print axioms boxRaw33Price
#print axioms boxGuards33
#print axioms idealStep34
#print axioms boxRaw34Price
#print axioms boxGuards34
#print axioms idealStep35
#print axioms boxRaw35Price
#print axioms boxGuards35
#print axioms idealStep36
#print axioms boxRaw36Price
#print axioms boxGuards36
#print axioms idealStep37
#print axioms boxRaw37Price
#print axioms boxGuards37
#print axioms idealStep38
#print axioms boxRaw38Price
#print axioms boxGuards38
#print axioms idealStep39
#print axioms boxRaw39Price
#print axioms boxGuards39
#print axioms idealStep40
#print axioms boxRaw40Price
#print axioms boxGuards40
#print axioms idealStep41
#print axioms boxRaw41Price
#print axioms boxGuards41
#print axioms idealStep42
#print axioms boxRaw42Price
#print axioms boxGuards42
#print axioms idealStep43
#print axioms boxRaw43Price
#print axioms boxGuards43
#print axioms idealStep44
#print axioms boxRaw44Price
#print axioms boxGuards44
#print axioms idealStep45
#print axioms boxRaw45Price
#print axioms boxGuards45
#print axioms idealStep46
#print axioms boxRaw46Price
#print axioms boxGuards46
#print axioms idealStep47
#print axioms boxRaw47Price
#print axioms boxGuards47
#print axioms idealStep48
#print axioms boxRaw48Price
#print axioms boxGuards48
#print axioms idealStep49
#print axioms boxRaw49Price
#print axioms boxGuards49
#print axioms idealStep50
#print axioms boxRaw50Price
#print axioms boxGuards50
#print axioms idealStep51
#print axioms boxRaw51Price
#print axioms boxGuards51
#print axioms idealStep52
#print axioms boxRaw52Price
#print axioms boxGuards52
#print axioms idealStep53
#print axioms boxRaw53Price
#print axioms boxGuards53
#print axioms idealStep54
#print axioms boxRaw54Price
#print axioms boxGuards54
#print axioms idealStep55
#print axioms boxRaw55Price
#print axioms boxGuards55
#print axioms idealStep56
#print axioms boxRaw56Price
#print axioms boxGuards56
#print axioms idealStep57
#print axioms boxRaw57Price
#print axioms boxGuards57
#print axioms idealStep58
#print axioms boxRaw58Price
#print axioms boxGuards58
#print axioms idealStep59
#print axioms boxRaw59Price
#print axioms boxGuards59
#print axioms idealStep60
#print axioms boxRaw60Price
#print axioms boxGuards60
#print axioms idealStep61
#print axioms boxRaw61Price
#print axioms boxGuards61
#print axioms idealStep62
#print axioms boxRaw62Price
#print axioms boxGuards62
#print axioms idealStep63
#print axioms boxRaw63Price
#print axioms boxGuards63
#print axioms idealStep64
#print axioms boxRaw64Price
#print axioms boxGuards64
#print axioms idealStep65
#print axioms boxRaw65Price
#print axioms boxGuards65
#print axioms idealStep66
#print axioms boxRaw66Price
#print axioms boxGuards66
#print axioms idealStep67
#print axioms boxRaw67Price
#print axioms boxGuards67
#print axioms idealStep68
#print axioms boxRaw68Price
#print axioms boxGuards68
#print axioms idealStep69
#print axioms boxRaw69Price
#print axioms boxGuards69
#print axioms idealStep70
#print axioms boxRaw70Price
#print axioms boxGuards70
#print axioms idealStep71
#print axioms boxRaw71Price
#print axioms boxGuards71
#print axioms idealStep72
#print axioms boxRaw72Price
#print axioms boxGuards72
#print axioms idealStep73
#print axioms boxRaw73Price
#print axioms boxGuards73
#print axioms idealStep74
#print axioms boxRaw74Price
#print axioms boxGuards74
#print axioms idealStep75
#print axioms boxRaw75Price
#print axioms boxGuards75
#print axioms idealStep76
#print axioms boxRaw76Price
#print axioms boxGuards76
#print axioms idealStep77
#print axioms boxRaw77Price
#print axioms boxGuards77
#print axioms idealStep78
#print axioms boxRaw78Price
#print axioms boxGuards78
#print axioms idealStep79
#print axioms boxRaw79Price
#print axioms boxGuards79
#print axioms idealStep80
#print axioms boxRaw80Price
#print axioms boxGuards80
#print axioms idealStep81
#print axioms boxRaw81Price
#print axioms boxGuards81
#print axioms idealStep82
#print axioms boxRaw82Price
#print axioms boxGuards82
#print axioms idealStep83
#print axioms boxRaw83Price
#print axioms boxGuards83
#print axioms idealStep84
#print axioms boxRaw84Price
#print axioms boxGuards84
#print axioms idealStep85
#print axioms boxRaw85Price
#print axioms boxGuards85
#print axioms idealStep86
#print axioms boxRaw86Price
#print axioms boxGuards86
#print axioms idealStep87
#print axioms boxRaw87Price
#print axioms boxGuards87
#print axioms idealStep88
#print axioms boxRaw88Price
#print axioms boxGuards88
#print axioms idealStep89
#print axioms boxRaw89Price
#print axioms boxGuards89
#print axioms idealStep90
#print axioms boxRaw90Price
#print axioms boxGuards90
#print axioms idealStep91
#print axioms boxRaw91Price
#print axioms boxGuards91
#print axioms idealStep92
#print axioms boxRaw92Price
#print axioms boxGuards92
#print axioms idealStep93
#print axioms boxRaw93Price
#print axioms boxGuards93
#print axioms idealStep94
#print axioms boxRaw94Price
#print axioms boxGuards94
#print axioms idealStep95
#print axioms boxRaw95Price
#print axioms boxGuards95
#print axioms idealStep96
#print axioms boxRaw96Price
#print axioms boxGuards96
#print axioms idealStep97
#print axioms boxRaw97Price
#print axioms boxGuards97
#print axioms idealStep98
#print axioms boxRaw98Price
#print axioms boxGuards98
#print axioms idealStep99
#print axioms boxRaw99Price
#print axioms boxGuards99
#print axioms idealStep100
#print axioms boxRaw100Price
#print axioms boxGuards100
#print axioms idealStep101
#print axioms boxRaw101Price
#print axioms boxGuards101
#print axioms idealStep102
#print axioms boxRaw102Price
#print axioms boxGuards102
#print axioms idealStep103
#print axioms boxRaw103Price
#print axioms boxGuards103
#print axioms idealStep104
#print axioms boxRaw104Price
#print axioms boxGuards104
#print axioms idealStep105
#print axioms boxRaw105Price
#print axioms boxGuards105
#print axioms idealStep106
#print axioms boxRaw106Price
#print axioms boxGuards106
#print axioms idealStep107
#print axioms boxRaw107Price
#print axioms boxGuards107
#print axioms idealStep108
#print axioms boxRaw108Price
#print axioms boxGuards108
#print axioms idealStep109
#print axioms boxRaw109Price
#print axioms boxGuards109
#print axioms idealStep110
#print axioms boxRaw110Price
#print axioms boxGuards110
#print axioms idealStep111
#print axioms boxRaw111Price
#print axioms boxGuards111
#print axioms idealStep112
#print axioms boxRaw112Price
#print axioms boxGuards112
#print axioms idealStep113
#print axioms boxRaw113Price
#print axioms boxGuards113
#print axioms idealStep114
#print axioms boxRaw114Price
#print axioms boxGuards114
#print axioms idealStep115
#print axioms boxRaw115Price
#print axioms boxGuards115
#print axioms idealStep116
#print axioms boxRaw116Price
#print axioms boxGuards116
#print axioms idealStep117
#print axioms boxRaw117Price
#print axioms boxGuards117
#print axioms idealStep118
#print axioms boxRaw118Price
#print axioms boxGuards118
#print axioms idealStep119
#print axioms boxRaw119Price
#print axioms boxGuards119
#print axioms entryCeiling
#print axioms boxRaw120Price
#print axioms boxGuards120
#print axioms ceilingGrowth
#print axioms roundMaximum
end Round20
