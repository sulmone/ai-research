import Round12

open Ledger
open Round12
namespace Rounded12
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 24366932045596289297968774454648476682809099841091628671679167456320302666742523
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4936287273406632813973529879816664929107
def splitAt : Q := (sqrtOld * eb)
def emax : Q := ((down (x * ml)) - eb)
def pr : Q := ((z * ml) / (m ^ 2))
def ch : Q := ((x * ml) / (m ^ 2))
def wl : Q := ((h * mlLow) / (m ^ 2))
def wu : Q := ((h * ml) / (m ^ 2))
theorem allBandEndpoints :
    ((sqrtOld ^ 2) : Q) ≤ (dOld : Q) ∧
    (dOld : Q) < (((sqrtOld + 1) ^ 2) : Q) ∧
    ((trim * pr) : Q) > (4 : Q) ∧
    (((trim * pr) - wu) : Q) > (4 : Q) ∧
    (((trim * pr) - ch) : Q) > (4 : Q) ∧
    ((pr / (2 * m)) : Q) > (4 : Q) ∧
    (((2 * wl) - pr) : Q) > (4 : Q) ∧
    ((mlLow - (z * ml)) : Q) > (4 : Q) ∧
    (ch : Q) > ((eb + 2) : Q) ∧
    ((wl - ch) : Q) > (7 : Q) ∧
    ((15 * mlLow) : Q) > (4 : Q) ∧
    (((15 * mlLow) + (((15 * (wl - pr)) - (33 * ch)) * (m ^ 2))) : Q) > (4 : Q) ∧
    (emax : Q) > ((splitAt + 1) : Q) ∧
    ((((width * eb) + (slope * emax)) + 1) : Q) < ((h * mlLow) : Q) ∧
    (((width - 1) * eb) : Q) > (6 : Q) := by decide +kernel

theorem activeStepGaps :
    (eb : Q) > (0 : Q) ∧
    (mlLow : Q) > (2 : Q) ∧
    (shrink : Q) < (1 : Q) ∧
    ((2 * slope) : Q) > (1 : Q) ∧
    (width : Q) > (1 : Q) ∧
    (slope : Q) > (shrink : Q) ∧
    ((trim * z) : Q) > ((z * ((s / m) ^ 2)) : Q) := by decide +kernel

def pointNearStart : Q := ((k * ((((1 + (2 * h)) * ml) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * 1)) + 1)))) / ((3 * dOld) * ((eb + (shrink * 1)) - 1)))
def pointNearEnd : Q := ((k * ((((1 + (2 * h)) * ml) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * splitAt)) + 1)))) / ((3 * dOld) * ((eb + (shrink * splitAt)) - 1)))
theorem allNearEndpoints :
    (0 : Q) < (((eb + (shrink * 1)) - 1) : Q) ∧
    (((max pointNearStart pointNearEnd) + (((1 + ((((width * eb) + (slope * splitAt)) + 1) / mlLow)) * rho) / v)) : Q) < ((nearJoint + xi) : Q) ∧
    ((((((2 * width) - 1) * eb) + (((2 * slope) - 1) * 1)) - (up ((nearJoint + xi) * scaleOld))) : Q) > ((xi * scaleOld) : Q) := by decide +kernel

def pointFarStart : Q := ((k * ((((1 + (2 * h)) * ml) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * (splitAt + 1))) + 1)))) / ((3 * dOld) * ((eb + (shrink * (splitAt + 1))) - 1)))
def pointFarEnd : Q := ((k * ((((1 + (2 * h)) * ml) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * emax)) + 1)))) / ((3 * dOld) * ((eb + (shrink * emax)) - 1)))
theorem allFarEndpoints :
    (0 : Q) < (((eb + (shrink * (splitAt + 1))) - 1) : Q) ∧
    (((max pointFarStart pointFarEnd) + (((1 + ((((width * eb) + (slope * emax)) + 1) / mlLow)) * rho) / 1)) : Q) < ((farJoint + xi) : Q) ∧
    ((((((2 * width) - 1) * eb) + (((2 * slope) - 1) * (splitAt + 1))) - (up ((farJoint + xi) * scaleOld))) : Q) > ((xi * scaleOld) : Q) := by decide +kernel

def tupleBits : Q := (2 ^ 24)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((25 + 3) : Q) ∧
    ((1 / (2 ^ 34)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 19)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 34) - 19) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 34) - 1) : Q) > (20 : Q) ∧
    ((((tupleBits / 4) - 19) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def dTier1 : Q := 27418541014275330890238823928718705590898120655695071034107857809290510176785057
theorem dTier1Bracket :
    ((((dTier1 - 2) ^ 3) * mb) : Q) < (((degree1 ^ 3) * nb) : Q) ∧
    (((degree1 ^ 3) * nb) : Q) ≤ (((dTier1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier1 / 2))) + 1) : Q) = (dTier1 : Q) := by decide +kernel

def sqTier1 : Q := 5236271671167886500135970318316091093164
theorem sqrtTier1 :
    ((sqTier1 ^ 2) : Q) ≤ (dTier1 : Q) ∧
    (dTier1 : Q) < (((sqTier1 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier1 :
    ((2 * (((((nb / dTier1) + ((4 * sqTier1) * eb)) + (dTier1 * (up (tierWidth1 * eb)))) + (32 * mb)) + dTier1)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling1 * eb)) + 2) : Q) < ((nb / dTier1) : Q) ∧
    (((4 * sqTier1) * eb) : Q) < ((nb / dTier1) : Q) ∧
    ((((degree1 * (((((nb / dTier1) + ((4 * sqTier1) * eb)) + (dTier1 * (up (tierWidth1 * eb)))) + (32 * mb)) + dTier1)) / ((3 * dTier1) * (up (1 * eb)))) + (((1 / ((3 * degree1) * b)) * (1 + (((up (tierWidth1 * eb)) + 1) / ((nb / dTier1) - 2)))) / baseCeiling)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth1 * eb))) - (up (ceiling1 * eb))) - (up ((j + xi) * ((dTier1 * mb) / degree1)))) : Q) ≥ ((xi * ((dTier1 * mb) / degree1)) : Q) ∧
    ((15 * ((nb / dTier1) + (dTier1 * ((up (tierWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier1) + (3 * (up (tierWidth1 * eb)))) + (up (ceiling1 * eb)))) + (32 * dTier1)) : Q) ∧
    ((up (tierWidth1 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth1 * eb))) : Q) > ((up (ceiling1 * eb)) : Q) ∧
    ((up (baseCeiling * eb)) : Q) < ((up (ceiling1 * eb)) : Q) ∧
    (((4 * sqTier1) * eb) : Q) > (((2 * (up (tierWidth1 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling1 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier2 : Q := 25112975280037462916856212180719117948915399259504855371643377098680512093433381
theorem dTier2Bracket :
    ((((dTier2 - 2) ^ 3) * mb) : Q) < (((degree2 ^ 3) * nb) : Q) ∧
    (((degree2 ^ 3) * nb) : Q) ≤ (((dTier2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier2 / 2))) + 1) : Q) = (dTier2 : Q) := by decide +kernel

def sqTier2 : Q := 5011284793347656360760272124843697889320
theorem sqrtTier2 :
    ((sqTier2 ^ 2) : Q) ≤ (dTier2 : Q) ∧
    (dTier2 : Q) < (((sqTier2 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier2 :
    ((2 * (((((nb / dTier2) + ((4 * sqTier2) * eb)) + (dTier2 * (up (tierWidth2 * eb)))) + (32 * mb)) + dTier2)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling2 * eb)) + 2) : Q) < ((nb / dTier2) : Q) ∧
    (((4 * sqTier2) * eb) : Q) < ((nb / dTier2) : Q) ∧
    ((((degree2 * (((((nb / dTier2) + ((4 * sqTier2) * eb)) + (dTier2 * (up (tierWidth2 * eb)))) + (32 * mb)) + dTier2)) / ((3 * dTier2) * (up (1 * eb)))) + (((1 / ((3 * degree2) * b)) * (1 + (((up (tierWidth2 * eb)) + 1) / ((nb / dTier2) - 2)))) / ceiling1)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth2 * eb))) - (up (ceiling2 * eb))) - (up ((j + xi) * ((dTier2 * mb) / degree2)))) : Q) ≥ ((xi * ((dTier2 * mb) / degree2)) : Q) ∧
    ((15 * ((nb / dTier2) + (dTier2 * ((up (tierWidth2 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier2) + (3 * (up (tierWidth2 * eb)))) + (up (ceiling2 * eb)))) + (32 * dTier2)) : Q) ∧
    ((up (tierWidth2 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth2 * eb))) : Q) > ((up (ceiling2 * eb)) : Q) ∧
    ((up (ceiling1 * eb)) : Q) < ((up (ceiling2 * eb)) : Q) ∧
    (((4 * sqTier2) * eb) : Q) > (((2 * (up (tierWidth2 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling2 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier3 : Q := 23201643164580931815353555562324409191164179847961722900194498846365310120271211
theorem dTier3Bracket :
    ((((dTier3 - 2) ^ 3) * mb) : Q) < (((degree3 ^ 3) * nb) : Q) ∧
    (((degree3 ^ 3) * nb) : Q) ≤ (((dTier3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier3 / 2))) + 1) : Q) = (dTier3 : Q) := by decide +kernel

def sqTier3 : Q := 4816808400235671800366609388577337869825
theorem sqrtTier3 :
    ((sqTier3 ^ 2) : Q) ≤ (dTier3 : Q) ∧
    (dTier3 : Q) < (((sqTier3 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier3 :
    ((2 * (((((nb / dTier3) + ((4 * sqTier3) * eb)) + (dTier3 * (up (tierWidth3 * eb)))) + (32 * mb)) + dTier3)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling3 * eb)) + 2) : Q) < ((nb / dTier3) : Q) ∧
    (((4 * sqTier3) * eb) : Q) < ((nb / dTier3) : Q) ∧
    ((((degree3 * (((((nb / dTier3) + ((4 * sqTier3) * eb)) + (dTier3 * (up (tierWidth3 * eb)))) + (32 * mb)) + dTier3)) / ((3 * dTier3) * (up (1 * eb)))) + (((1 / ((3 * degree3) * b)) * (1 + (((up (tierWidth3 * eb)) + 1) / ((nb / dTier3) - 2)))) / ceiling2)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth3 * eb))) - (up (ceiling3 * eb))) - (up ((j + xi) * ((dTier3 * mb) / degree3)))) : Q) ≥ ((xi * ((dTier3 * mb) / degree3)) : Q) ∧
    ((15 * ((nb / dTier3) + (dTier3 * ((up (tierWidth3 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier3) + (3 * (up (tierWidth3 * eb)))) + (up (ceiling3 * eb)))) + (32 * dTier3)) : Q) ∧
    ((up (tierWidth3 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth3 * eb))) : Q) > ((up (ceiling3 * eb)) : Q) ∧
    ((up (ceiling2 * eb)) : Q) < ((up (ceiling3 * eb)) : Q) ∧
    (((4 * sqTier3) * eb) : Q) > (((2 * (up (tierWidth3 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling3 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier4 : Q := 21862825475577687915778000840907494813014517797761448161678515383507034789234971
theorem dTier4Bracket :
    ((((dTier4 - 2) ^ 3) * mb) : Q) < (((degree4 ^ 3) * nb) : Q) ∧
    (((degree4 ^ 3) * nb) : Q) ≤ (((dTier4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier4 / 2))) + 1) : Q) = (dTier4 : Q) := by decide +kernel

def sqTier4 : Q := 4675770040921354797308328082189476590338
theorem sqrtTier4 :
    ((sqTier4 ^ 2) : Q) ≤ (dTier4 : Q) ∧
    (dTier4 : Q) < (((sqTier4 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier4 :
    ((2 * (((((nb / dTier4) + ((4 * sqTier4) * eb)) + (dTier4 * (up (tierWidth4 * eb)))) + (32 * mb)) + dTier4)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling4 * eb)) + 2) : Q) < ((nb / dTier4) : Q) ∧
    (((4 * sqTier4) * eb) : Q) < ((nb / dTier4) : Q) ∧
    ((((degree4 * (((((nb / dTier4) + ((4 * sqTier4) * eb)) + (dTier4 * (up (tierWidth4 * eb)))) + (32 * mb)) + dTier4)) / ((3 * dTier4) * (up (1 * eb)))) + (((1 / ((3 * degree4) * b)) * (1 + (((up (tierWidth4 * eb)) + 1) / ((nb / dTier4) - 2)))) / ceiling3)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth4 * eb))) - (up (ceiling4 * eb))) - (up ((j + xi) * ((dTier4 * mb) / degree4)))) : Q) ≥ ((xi * ((dTier4 * mb) / degree4)) : Q) ∧
    ((15 * ((nb / dTier4) + (dTier4 * ((up (tierWidth4 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier4) + (3 * (up (tierWidth4 * eb)))) + (up (ceiling4 * eb)))) + (32 * dTier4)) : Q) ∧
    ((up (tierWidth4 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth4 * eb))) : Q) > ((up (ceiling4 * eb)) : Q) ∧
    ((up (ceiling3 * eb)) : Q) < ((up (ceiling4 * eb)) : Q) ∧
    (((4 * sqTier4) * eb) : Q) > (((2 * (up (tierWidth4 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling4 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier5 : Q := 21031850487879458965786807779499599270237158978388583677571340924724580508117587
theorem dTier5Bracket :
    ((((dTier5 - 2) ^ 3) * mb) : Q) < (((degree5 ^ 3) * nb) : Q) ∧
    (((degree5 ^ 3) * nb) : Q) ≤ (((dTier5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier5 / 2))) + 1) : Q) = (dTier5 : Q) := by decide +kernel

def sqTier5 : Q := 4586049551398181193204933550103882714269
theorem sqrtTier5 :
    ((sqTier5 ^ 2) : Q) ≤ (dTier5 : Q) ∧
    (dTier5 : Q) < (((sqTier5 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier5 :
    ((2 * (((((nb / dTier5) + ((4 * sqTier5) * eb)) + (dTier5 * (up (tierWidth5 * eb)))) + (32 * mb)) + dTier5)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling5 * eb)) + 2) : Q) < ((nb / dTier5) : Q) ∧
    (((4 * sqTier5) * eb) : Q) < ((nb / dTier5) : Q) ∧
    ((((degree5 * (((((nb / dTier5) + ((4 * sqTier5) * eb)) + (dTier5 * (up (tierWidth5 * eb)))) + (32 * mb)) + dTier5)) / ((3 * dTier5) * (up (1 * eb)))) + (((1 / ((3 * degree5) * b)) * (1 + (((up (tierWidth5 * eb)) + 1) / ((nb / dTier5) - 2)))) / ceiling4)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth5 * eb))) - (up (ceiling5 * eb))) - (up ((j + xi) * ((dTier5 * mb) / degree5)))) : Q) ≥ ((xi * ((dTier5 * mb) / degree5)) : Q) ∧
    ((15 * ((nb / dTier5) + (dTier5 * ((up (tierWidth5 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier5) + (3 * (up (tierWidth5 * eb)))) + (up (ceiling5 * eb)))) + (32 * dTier5)) : Q) ∧
    ((up (tierWidth5 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth5 * eb))) : Q) > ((up (ceiling5 * eb)) : Q) ∧
    ((up (ceiling4 * eb)) : Q) < ((up (ceiling5 * eb)) : Q) ∧
    (((4 * sqTier5) * eb) : Q) > (((2 * (up (tierWidth5 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling5 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier6 : Q := 20554192321080174418008938071790893658645156735571363244830051547945759841387749
theorem dTier6Bracket :
    ((((dTier6 - 2) ^ 3) * mb) : Q) < (((degree6 ^ 3) * nb) : Q) ∧
    (((degree6 ^ 3) * nb) : Q) ≤ (((dTier6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier6 / 2))) + 1) : Q) = (dTier6 : Q) := by decide +kernel

def sqTier6 : Q := 4533673159931158338948743153056780732367
theorem sqrtTier6 :
    ((sqTier6 ^ 2) : Q) ≤ (dTier6 : Q) ∧
    (dTier6 : Q) < (((sqTier6 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier6 :
    ((2 * (((((nb / dTier6) + ((4 * sqTier6) * eb)) + (dTier6 * (up (tierWidth6 * eb)))) + (32 * mb)) + dTier6)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling6 * eb)) + 2) : Q) < ((nb / dTier6) : Q) ∧
    (((4 * sqTier6) * eb) : Q) < ((nb / dTier6) : Q) ∧
    ((((degree6 * (((((nb / dTier6) + ((4 * sqTier6) * eb)) + (dTier6 * (up (tierWidth6 * eb)))) + (32 * mb)) + dTier6)) / ((3 * dTier6) * (up (1 * eb)))) + (((1 / ((3 * degree6) * b)) * (1 + (((up (tierWidth6 * eb)) + 1) / ((nb / dTier6) - 2)))) / ceiling5)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth6 * eb))) - (up (ceiling6 * eb))) - (up ((j + xi) * ((dTier6 * mb) / degree6)))) : Q) ≥ ((xi * ((dTier6 * mb) / degree6)) : Q) ∧
    ((15 * ((nb / dTier6) + (dTier6 * ((up (tierWidth6 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier6) + (3 * (up (tierWidth6 * eb)))) + (up (ceiling6 * eb)))) + (32 * dTier6)) : Q) ∧
    ((up (tierWidth6 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth6 * eb))) : Q) > ((up (ceiling6 * eb)) : Q) ∧
    ((up (ceiling5 * eb)) : Q) < ((up (ceiling6 * eb)) : Q) ∧
    (((4 * sqTier6) * eb) : Q) > (((2 * (up (tierWidth6 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling6 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier7 : Q := 20291666388618172558148733726228091092477109702162362038623203003808730083812935
theorem dTier7Bracket :
    ((((dTier7 - 2) ^ 3) * mb) : Q) < (((degree7 ^ 3) * nb) : Q) ∧
    (((degree7 ^ 3) * nb) : Q) ≤ (((dTier7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier7 / 2))) + 1) : Q) = (dTier7 : Q) := by decide +kernel

def sqTier7 : Q := 4504627219717317802611513822614128326369
theorem sqrtTier7 :
    ((sqTier7 ^ 2) : Q) ≤ (dTier7 : Q) ∧
    (dTier7 : Q) < (((sqTier7 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier7 :
    ((2 * (((((nb / dTier7) + ((4 * sqTier7) * eb)) + (dTier7 * (up (tierWidth7 * eb)))) + (32 * mb)) + dTier7)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling7 * eb)) + 2) : Q) < ((nb / dTier7) : Q) ∧
    (((4 * sqTier7) * eb) : Q) < ((nb / dTier7) : Q) ∧
    ((((degree7 * (((((nb / dTier7) + ((4 * sqTier7) * eb)) + (dTier7 * (up (tierWidth7 * eb)))) + (32 * mb)) + dTier7)) / ((3 * dTier7) * (up (1 * eb)))) + (((1 / ((3 * degree7) * b)) * (1 + (((up (tierWidth7 * eb)) + 1) / ((nb / dTier7) - 2)))) / ceiling6)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth7 * eb))) - (up (ceiling7 * eb))) - (up ((j + xi) * ((dTier7 * mb) / degree7)))) : Q) ≥ ((xi * ((dTier7 * mb) / degree7)) : Q) ∧
    ((15 * ((nb / dTier7) + (dTier7 * ((up (tierWidth7 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier7) + (3 * (up (tierWidth7 * eb)))) + (up (ceiling7 * eb)))) + (32 * dTier7)) : Q) ∧
    ((up (tierWidth7 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth7 * eb))) : Q) > ((up (ceiling7 * eb)) : Q) ∧
    ((up (ceiling6 * eb)) : Q) < ((up (ceiling7 * eb)) : Q) ∧
    (((4 * sqTier7) * eb) : Q) > (((2 * (up (tierWidth7 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling7 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier8 : Q := 20150926875020873930377484121910127176963278906839742552627405733517204764171373
theorem dTier8Bracket :
    ((((dTier8 - 2) ^ 3) * mb) : Q) < (((degree8 ^ 3) * nb) : Q) ∧
    (((degree8 ^ 3) * nb) : Q) ≤ (((dTier8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier8 / 2))) + 1) : Q) = (dTier8 : Q) := by decide +kernel

def sqTier8 : Q := 4488978377651297389948788322238338901792
theorem sqrtTier8 :
    ((sqTier8 ^ 2) : Q) ≤ (dTier8 : Q) ∧
    (dTier8 : Q) < (((sqTier8 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier8 :
    ((2 * (((((nb / dTier8) + ((4 * sqTier8) * eb)) + (dTier8 * (up (tierWidth8 * eb)))) + (32 * mb)) + dTier8)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling8 * eb)) + 2) : Q) < ((nb / dTier8) : Q) ∧
    (((4 * sqTier8) * eb) : Q) < ((nb / dTier8) : Q) ∧
    ((((degree8 * (((((nb / dTier8) + ((4 * sqTier8) * eb)) + (dTier8 * (up (tierWidth8 * eb)))) + (32 * mb)) + dTier8)) / ((3 * dTier8) * (up (1 * eb)))) + (((1 / ((3 * degree8) * b)) * (1 + (((up (tierWidth8 * eb)) + 1) / ((nb / dTier8) - 2)))) / ceiling7)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth8 * eb))) - (up (ceiling8 * eb))) - (up ((j + xi) * ((dTier8 * mb) / degree8)))) : Q) ≥ ((xi * ((dTier8 * mb) / degree8)) : Q) ∧
    ((15 * ((nb / dTier8) + (dTier8 * ((up (tierWidth8 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier8) + (3 * (up (tierWidth8 * eb)))) + (up (ceiling8 * eb)))) + (32 * dTier8)) : Q) ∧
    ((up (tierWidth8 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth8 * eb))) : Q) > ((up (ceiling8 * eb)) : Q) ∧
    ((up (ceiling7 * eb)) : Q) < ((up (ceiling8 * eb)) : Q) ∧
    (((4 * sqTier8) * eb) : Q) > (((2 * (up (tierWidth8 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling8 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier9 : Q := 20076482721179188436288855961108255314798564137593968607972595584941819577994179
theorem dTier9Bracket :
    ((((dTier9 - 2) ^ 3) * mb) : Q) < (((degree9 ^ 3) * nb) : Q) ∧
    (((degree9 ^ 3) * nb) : Q) ≤ (((dTier9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier9 / 2))) + 1) : Q) = (dTier9 : Q) := by decide +kernel

def sqTier9 : Q := 4480678823702853669678753124962307246462
theorem sqrtTier9 :
    ((sqTier9 ^ 2) : Q) ≤ (dTier9 : Q) ∧
    (dTier9 : Q) < (((sqTier9 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier9 :
    ((2 * (((((nb / dTier9) + ((4 * sqTier9) * eb)) + (dTier9 * (up (tierWidth9 * eb)))) + (32 * mb)) + dTier9)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling9 * eb)) + 2) : Q) < ((nb / dTier9) : Q) ∧
    (((4 * sqTier9) * eb) : Q) < ((nb / dTier9) : Q) ∧
    ((((degree9 * (((((nb / dTier9) + ((4 * sqTier9) * eb)) + (dTier9 * (up (tierWidth9 * eb)))) + (32 * mb)) + dTier9)) / ((3 * dTier9) * (up (1 * eb)))) + (((1 / ((3 * degree9) * b)) * (1 + (((up (tierWidth9 * eb)) + 1) / ((nb / dTier9) - 2)))) / ceiling8)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth9 * eb))) - (up (ceiling9 * eb))) - (up ((j + xi) * ((dTier9 * mb) / degree9)))) : Q) ≥ ((xi * ((dTier9 * mb) / degree9)) : Q) ∧
    ((15 * ((nb / dTier9) + (dTier9 * ((up (tierWidth9 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier9) + (3 * (up (tierWidth9 * eb)))) + (up (ceiling9 * eb)))) + (32 * dTier9)) : Q) ∧
    ((up (tierWidth9 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth9 * eb))) : Q) > ((up (ceiling9 * eb)) : Q) ∧
    ((up (ceiling8 * eb)) : Q) < ((up (ceiling9 * eb)) : Q) ∧
    (((4 * sqTier9) * eb) : Q) > (((2 * (up (tierWidth9 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling9 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier10 : Q := 20037384949782593694011933489014796589230171081961008165046116027522722996275545
theorem dTier10Bracket :
    ((((dTier10 - 2) ^ 3) * mb) : Q) < (((degree10 ^ 3) * nb) : Q) ∧
    (((degree10 ^ 3) * nb) : Q) ≤ (((dTier10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier10 / 2))) + 1) : Q) = (dTier10 : Q) := by decide +kernel

def sqTier10 : Q := 4476313768021919360458407998562344185646
theorem sqrtTier10 :
    ((sqTier10 ^ 2) : Q) ≤ (dTier10 : Q) ∧
    (dTier10 : Q) < (((sqTier10 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier10 :
    ((2 * (((((nb / dTier10) + ((4 * sqTier10) * eb)) + (dTier10 * (up (tierWidth10 * eb)))) + (32 * mb)) + dTier10)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling10 * eb)) + 2) : Q) < ((nb / dTier10) : Q) ∧
    (((4 * sqTier10) * eb) : Q) < ((nb / dTier10) : Q) ∧
    ((((degree10 * (((((nb / dTier10) + ((4 * sqTier10) * eb)) + (dTier10 * (up (tierWidth10 * eb)))) + (32 * mb)) + dTier10)) / ((3 * dTier10) * (up (1 * eb)))) + (((1 / ((3 * degree10) * b)) * (1 + (((up (tierWidth10 * eb)) + 1) / ((nb / dTier10) - 2)))) / ceiling9)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth10 * eb))) - (up (ceiling10 * eb))) - (up ((j + xi) * ((dTier10 * mb) / degree10)))) : Q) ≥ ((xi * ((dTier10 * mb) / degree10)) : Q) ∧
    ((15 * ((nb / dTier10) + (dTier10 * ((up (tierWidth10 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier10) + (3 * (up (tierWidth10 * eb)))) + (up (ceiling10 * eb)))) + (32 * dTier10)) : Q) ∧
    ((up (tierWidth10 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth10 * eb))) : Q) > ((up (ceiling10 * eb)) : Q) ∧
    ((up (ceiling9 * eb)) : Q) < ((up (ceiling10 * eb)) : Q) ∧
    (((4 * sqTier10) * eb) : Q) > (((2 * (up (tierWidth10 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling10 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier11 : Q := 20016927751159411349029793417196540643124959952911078528751825742803457048920927
theorem dTier11Bracket :
    ((((dTier11 - 2) ^ 3) * mb) : Q) < (((degree11 ^ 3) * nb) : Q) ∧
    (((degree11 ^ 3) * nb) : Q) ≤ (((dTier11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier11 / 2))) + 1) : Q) = (dTier11 : Q) := by decide +kernel

def sqTier11 : Q := 4474028134819830494203780008904401591805
theorem sqrtTier11 :
    ((sqTier11 ^ 2) : Q) ≤ (dTier11 : Q) ∧
    (dTier11 : Q) < (((sqTier11 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier11 :
    ((2 * (((((nb / dTier11) + ((4 * sqTier11) * eb)) + (dTier11 * (up (tierWidth11 * eb)))) + (32 * mb)) + dTier11)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling11 * eb)) + 2) : Q) < ((nb / dTier11) : Q) ∧
    (((4 * sqTier11) * eb) : Q) < ((nb / dTier11) : Q) ∧
    ((((degree11 * (((((nb / dTier11) + ((4 * sqTier11) * eb)) + (dTier11 * (up (tierWidth11 * eb)))) + (32 * mb)) + dTier11)) / ((3 * dTier11) * (up (1 * eb)))) + (((1 / ((3 * degree11) * b)) * (1 + (((up (tierWidth11 * eb)) + 1) / ((nb / dTier11) - 2)))) / ceiling10)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth11 * eb))) - (up (ceiling11 * eb))) - (up ((j + xi) * ((dTier11 * mb) / degree11)))) : Q) ≥ ((xi * ((dTier11 * mb) / degree11)) : Q) ∧
    ((15 * ((nb / dTier11) + (dTier11 * ((up (tierWidth11 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier11) + (3 * (up (tierWidth11 * eb)))) + (up (ceiling11 * eb)))) + (32 * dTier11)) : Q) ∧
    ((up (tierWidth11 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth11 * eb))) : Q) > ((up (ceiling11 * eb)) : Q) ∧
    ((up (ceiling10 * eb)) : Q) < ((up (ceiling11 * eb)) : Q) ∧
    (((4 * sqTier11) * eb) : Q) > (((2 * (up (tierWidth11 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling11 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier12 : Q := 20006244876808998378605141357933528484895364510651509533443291624542186290937701
theorem dTier12Bracket :
    ((((dTier12 - 2) ^ 3) * mb) : Q) < (((degree12 ^ 3) * nb) : Q) ∧
    (((degree12 ^ 3) * nb) : Q) ≤ (((dTier12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier12 / 2))) + 1) : Q) = (dTier12 : Q) := by decide +kernel

def sqTier12 : Q := 4472834098958846738527720181267081090366
theorem sqrtTier12 :
    ((sqTier12 ^ 2) : Q) ≤ (dTier12 : Q) ∧
    (dTier12 : Q) < (((sqTier12 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier12 :
    ((2 * (((((nb / dTier12) + ((4 * sqTier12) * eb)) + (dTier12 * (up (tierWidth12 * eb)))) + (32 * mb)) + dTier12)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling12 * eb)) + 2) : Q) < ((nb / dTier12) : Q) ∧
    (((4 * sqTier12) * eb) : Q) < ((nb / dTier12) : Q) ∧
    ((((degree12 * (((((nb / dTier12) + ((4 * sqTier12) * eb)) + (dTier12 * (up (tierWidth12 * eb)))) + (32 * mb)) + dTier12)) / ((3 * dTier12) * (up (1 * eb)))) + (((1 / ((3 * degree12) * b)) * (1 + (((up (tierWidth12 * eb)) + 1) / ((nb / dTier12) - 2)))) / ceiling11)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth12 * eb))) - (up (ceiling12 * eb))) - (up ((j + xi) * ((dTier12 * mb) / degree12)))) : Q) ≥ ((xi * ((dTier12 * mb) / degree12)) : Q) ∧
    ((15 * ((nb / dTier12) + (dTier12 * ((up (tierWidth12 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier12) + (3 * (up (tierWidth12 * eb)))) + (up (ceiling12 * eb)))) + (32 * dTier12)) : Q) ∧
    ((up (tierWidth12 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth12 * eb))) : Q) > ((up (ceiling12 * eb)) : Q) ∧
    ((up (ceiling11 * eb)) : Q) < ((up (ceiling12 * eb)) : Q) ∧
    (((4 * sqTier12) * eb) : Q) > (((2 * (up (tierWidth12 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling12 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier13 : Q := 20000671930687057331390437411255458600558096372646792995449334581548006985672959
theorem dTier13Bracket :
    ((((dTier13 - 2) ^ 3) * mb) : Q) < (((degree13 ^ 3) * nb) : Q) ∧
    (((degree13 ^ 3) * nb) : Q) ≤ (((dTier13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier13 / 2))) + 1) : Q) = (dTier13 : Q) := by decide +kernel

def sqTier13 : Q := 4472211078503233766098326496287297267244
theorem sqrtTier13 :
    ((sqTier13 ^ 2) : Q) ≤ (dTier13 : Q) ∧
    (dTier13 : Q) < (((sqTier13 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier13 :
    ((2 * (((((nb / dTier13) + ((4 * sqTier13) * eb)) + (dTier13 * (up (tierWidth13 * eb)))) + (32 * mb)) + dTier13)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling13 * eb)) + 2) : Q) < ((nb / dTier13) : Q) ∧
    (((4 * sqTier13) * eb) : Q) < ((nb / dTier13) : Q) ∧
    ((((degree13 * (((((nb / dTier13) + ((4 * sqTier13) * eb)) + (dTier13 * (up (tierWidth13 * eb)))) + (32 * mb)) + dTier13)) / ((3 * dTier13) * (up (1 * eb)))) + (((1 / ((3 * degree13) * b)) * (1 + (((up (tierWidth13 * eb)) + 1) / ((nb / dTier13) - 2)))) / ceiling12)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth13 * eb))) - (up (ceiling13 * eb))) - (up ((j + xi) * ((dTier13 * mb) / degree13)))) : Q) ≥ ((xi * ((dTier13 * mb) / degree13)) : Q) ∧
    ((15 * ((nb / dTier13) + (dTier13 * ((up (tierWidth13 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier13) + (3 * (up (tierWidth13 * eb)))) + (up (ceiling13 * eb)))) + (32 * dTier13)) : Q) ∧
    ((up (tierWidth13 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth13 * eb))) : Q) > ((up (ceiling13 * eb)) : Q) ∧
    ((up (ceiling12 * eb)) : Q) < ((up (ceiling13 * eb)) : Q) ∧
    (((4 * sqTier13) * eb) : Q) > (((2 * (up (tierWidth13 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling13 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier14 : Q := 19997766240853667426111896408315399873431020078565547547552054224657791271441745
theorem dTier14Bracket :
    ((((dTier14 - 2) ^ 3) * mb) : Q) < (((degree14 ^ 3) * nb) : Q) ∧
    (((degree14 ^ 3) * nb) : Q) ≤ (((dTier14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier14 / 2))) + 1) : Q) = (dTier14 : Q) := by decide +kernel

def sqTier14 : Q := 4471886206161072187855885722711826774661
theorem sqrtTier14 :
    ((sqTier14 ^ 2) : Q) ≤ (dTier14 : Q) ∧
    (dTier14 : Q) < (((sqTier14 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier14 :
    ((2 * (((((nb / dTier14) + ((4 * sqTier14) * eb)) + (dTier14 * (up (tierWidth14 * eb)))) + (32 * mb)) + dTier14)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling14 * eb)) + 2) : Q) < ((nb / dTier14) : Q) ∧
    (((4 * sqTier14) * eb) : Q) < ((nb / dTier14) : Q) ∧
    ((((degree14 * (((((nb / dTier14) + ((4 * sqTier14) * eb)) + (dTier14 * (up (tierWidth14 * eb)))) + (32 * mb)) + dTier14)) / ((3 * dTier14) * (up (1 * eb)))) + (((1 / ((3 * degree14) * b)) * (1 + (((up (tierWidth14 * eb)) + 1) / ((nb / dTier14) - 2)))) / ceiling13)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth14 * eb))) - (up (ceiling14 * eb))) - (up ((j + xi) * ((dTier14 * mb) / degree14)))) : Q) ≥ ((xi * ((dTier14 * mb) / degree14)) : Q) ∧
    ((15 * ((nb / dTier14) + (dTier14 * ((up (tierWidth14 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier14) + (3 * (up (tierWidth14 * eb)))) + (up (ceiling14 * eb)))) + (32 * dTier14)) : Q) ∧
    ((up (tierWidth14 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth14 * eb))) : Q) > ((up (ceiling14 * eb)) : Q) ∧
    ((up (ceiling13 * eb)) : Q) < ((up (ceiling14 * eb)) : Q) ∧
    (((4 * sqTier14) * eb) : Q) > (((2 * (up (tierWidth14 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling14 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier15 : Q := 19996251659799934248061117215653859365272173254046948845367524834534709300970467
theorem dTier15Bracket :
    ((((dTier15 - 2) ^ 3) * mb) : Q) < (((degree15 ^ 3) * nb) : Q) ∧
    (((degree15 ^ 3) * nb) : Q) ≤ (((dTier15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier15 / 2))) + 1) : Q) = (dTier15 : Q) := by decide +kernel

def sqTier15 : Q := 4471716858187684298595845021155680363952
theorem sqrtTier15 :
    ((sqTier15 ^ 2) : Q) ≤ (dTier15 : Q) ∧
    (dTier15 : Q) < (((sqTier15 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier15 :
    ((2 * (((((nb / dTier15) + ((4 * sqTier15) * eb)) + (dTier15 * (up (tierWidth15 * eb)))) + (32 * mb)) + dTier15)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling15 * eb)) + 2) : Q) < ((nb / dTier15) : Q) ∧
    (((4 * sqTier15) * eb) : Q) < ((nb / dTier15) : Q) ∧
    ((((degree15 * (((((nb / dTier15) + ((4 * sqTier15) * eb)) + (dTier15 * (up (tierWidth15 * eb)))) + (32 * mb)) + dTier15)) / ((3 * dTier15) * (up (1 * eb)))) + (((1 / ((3 * degree15) * b)) * (1 + (((up (tierWidth15 * eb)) + 1) / ((nb / dTier15) - 2)))) / ceiling14)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth15 * eb))) - (up (ceiling15 * eb))) - (up ((j + xi) * ((dTier15 * mb) / degree15)))) : Q) ≥ ((xi * ((dTier15 * mb) / degree15)) : Q) ∧
    ((15 * ((nb / dTier15) + (dTier15 * ((up (tierWidth15 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier15) + (3 * (up (tierWidth15 * eb)))) + (up (ceiling15 * eb)))) + (32 * dTier15)) : Q) ∧
    ((up (tierWidth15 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth15 * eb))) : Q) > ((up (ceiling15 * eb)) : Q) ∧
    ((up (ceiling14 * eb)) : Q) < ((up (ceiling15 * eb)) : Q) ∧
    (((4 * sqTier15) * eb) : Q) > (((2 * (up (tierWidth15 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling15 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier16 : Q := 19995462304233565108543265716921599476117281489189033812377186970931946403997449
theorem dTier16Bracket :
    ((((dTier16 - 2) ^ 3) * mb) : Q) < (((degree16 ^ 3) * nb) : Q) ∧
    (((degree16 ^ 3) * nb) : Q) ≤ (((dTier16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier16 / 2))) + 1) : Q) = (dTier16 : Q) := by decide +kernel

def sqTier16 : Q := 4471628596410212276535744696841204429597
theorem sqrtTier16 :
    ((sqTier16 ^ 2) : Q) ≤ (dTier16 : Q) ∧
    (dTier16 : Q) < (((sqTier16 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier16 :
    ((2 * (((((nb / dTier16) + ((4 * sqTier16) * eb)) + (dTier16 * (up (tierWidth16 * eb)))) + (32 * mb)) + dTier16)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling16 * eb)) + 2) : Q) < ((nb / dTier16) : Q) ∧
    (((4 * sqTier16) * eb) : Q) < ((nb / dTier16) : Q) ∧
    ((((degree16 * (((((nb / dTier16) + ((4 * sqTier16) * eb)) + (dTier16 * (up (tierWidth16 * eb)))) + (32 * mb)) + dTier16)) / ((3 * dTier16) * (up (1 * eb)))) + (((1 / ((3 * degree16) * b)) * (1 + (((up (tierWidth16 * eb)) + 1) / ((nb / dTier16) - 2)))) / ceiling15)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth16 * eb))) - (up (ceiling16 * eb))) - (up ((j + xi) * ((dTier16 * mb) / degree16)))) : Q) ≥ ((xi * ((dTier16 * mb) / degree16)) : Q) ∧
    ((15 * ((nb / dTier16) + (dTier16 * ((up (tierWidth16 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier16) + (3 * (up (tierWidth16 * eb)))) + (up (ceiling16 * eb)))) + (32 * dTier16)) : Q) ∧
    ((up (tierWidth16 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth16 * eb))) : Q) > ((up (ceiling16 * eb)) : Q) ∧
    ((up (ceiling15 * eb)) : Q) < ((up (ceiling16 * eb)) : Q) ∧
    (((4 * sqTier16) * eb) : Q) > (((2 * (up (tierWidth16 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling16 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier17 : Q := 19995050946122980836484997888380458700120748689944479633027783346035420459485171
theorem dTier17Bracket :
    ((((dTier17 - 2) ^ 3) * mb) : Q) < (((degree17 ^ 3) * nb) : Q) ∧
    (((degree17 ^ 3) * nb) : Q) ≤ (((dTier17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier17 / 2))) + 1) : Q) = (dTier17 : Q) := by decide +kernel

def sqTier17 : Q := 4471582599720481607161507802231523695186
theorem sqrtTier17 :
    ((sqTier17 ^ 2) : Q) ≤ (dTier17 : Q) ∧
    (dTier17 : Q) < (((sqTier17 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier17 :
    ((2 * (((((nb / dTier17) + ((4 * sqTier17) * eb)) + (dTier17 * (up (tierWidth17 * eb)))) + (32 * mb)) + dTier17)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling17 * eb)) + 2) : Q) < ((nb / dTier17) : Q) ∧
    (((4 * sqTier17) * eb) : Q) < ((nb / dTier17) : Q) ∧
    ((((degree17 * (((((nb / dTier17) + ((4 * sqTier17) * eb)) + (dTier17 * (up (tierWidth17 * eb)))) + (32 * mb)) + dTier17)) / ((3 * dTier17) * (up (1 * eb)))) + (((1 / ((3 * degree17) * b)) * (1 + (((up (tierWidth17 * eb)) + 1) / ((nb / dTier17) - 2)))) / ceiling16)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth17 * eb))) - (up (ceiling17 * eb))) - (up ((j + xi) * ((dTier17 * mb) / degree17)))) : Q) ≥ ((xi * ((dTier17 * mb) / degree17)) : Q) ∧
    ((15 * ((nb / dTier17) + (dTier17 * ((up (tierWidth17 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier17) + (3 * (up (tierWidth17 * eb)))) + (up (ceiling17 * eb)))) + (32 * dTier17)) : Q) ∧
    ((up (tierWidth17 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth17 * eb))) : Q) > ((up (ceiling17 * eb)) : Q) ∧
    ((up (ceiling16 * eb)) : Q) < ((up (ceiling17 * eb)) : Q) ∧
    (((4 * sqTier17) * eb) : Q) > (((2 * (up (tierWidth17 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling17 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier18 : Q := 19994836582986660314393857207414097288363955618330058774367002368922645186231191
theorem dTier18Bracket :
    ((((dTier18 - 2) ^ 3) * mb) : Q) < (((degree18 ^ 3) * nb) : Q) ∧
    (((degree18 ^ 3) * nb) : Q) ≤ (((dTier18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier18 / 2))) + 1) : Q) = (dTier18 : Q) := by decide +kernel

def sqTier18 : Q := 4471558630163162728604011967456702096656
theorem sqrtTier18 :
    ((sqTier18 ^ 2) : Q) ≤ (dTier18 : Q) ∧
    (dTier18 : Q) < (((sqTier18 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier18 :
    ((2 * (((((nb / dTier18) + ((4 * sqTier18) * eb)) + (dTier18 * (up (tierWidth18 * eb)))) + (32 * mb)) + dTier18)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling18 * eb)) + 2) : Q) < ((nb / dTier18) : Q) ∧
    (((4 * sqTier18) * eb) : Q) < ((nb / dTier18) : Q) ∧
    ((((degree18 * (((((nb / dTier18) + ((4 * sqTier18) * eb)) + (dTier18 * (up (tierWidth18 * eb)))) + (32 * mb)) + dTier18)) / ((3 * dTier18) * (up (1 * eb)))) + (((1 / ((3 * degree18) * b)) * (1 + (((up (tierWidth18 * eb)) + 1) / ((nb / dTier18) - 2)))) / ceiling17)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth18 * eb))) - (up (ceiling18 * eb))) - (up ((j + xi) * ((dTier18 * mb) / degree18)))) : Q) ≥ ((xi * ((dTier18 * mb) / degree18)) : Q) ∧
    ((15 * ((nb / dTier18) + (dTier18 * ((up (tierWidth18 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier18) + (3 * (up (tierWidth18 * eb)))) + (up (ceiling18 * eb)))) + (32 * dTier18)) : Q) ∧
    ((up (tierWidth18 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth18 * eb))) : Q) > ((up (ceiling18 * eb)) : Q) ∧
    ((up (ceiling17 * eb)) : Q) < ((up (ceiling18 * eb)) : Q) ∧
    (((4 * sqTier18) * eb) : Q) > (((2 * (up (tierWidth18 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling18 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier19 : Q := 19994724878487752474779157197947730376306623861884890558244977928680262513693105
theorem dTier19Bracket :
    ((((dTier19 - 2) ^ 3) * mb) : Q) < (((degree19 ^ 3) * nb) : Q) ∧
    (((degree19 ^ 3) * nb) : Q) ≤ (((dTier19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier19 / 2))) + 1) : Q) = (dTier19 : Q) := by decide +kernel

def sqTier19 : Q := 4471546139590617315492082008972943401095
theorem sqrtTier19 :
    ((sqTier19 ^ 2) : Q) ≤ (dTier19 : Q) ∧
    (dTier19 : Q) < (((sqTier19 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier19 :
    ((2 * (((((nb / dTier19) + ((4 * sqTier19) * eb)) + (dTier19 * (up (tierWidth19 * eb)))) + (32 * mb)) + dTier19)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling19 * eb)) + 2) : Q) < ((nb / dTier19) : Q) ∧
    (((4 * sqTier19) * eb) : Q) < ((nb / dTier19) : Q) ∧
    ((((degree19 * (((((nb / dTier19) + ((4 * sqTier19) * eb)) + (dTier19 * (up (tierWidth19 * eb)))) + (32 * mb)) + dTier19)) / ((3 * dTier19) * (up (1 * eb)))) + (((1 / ((3 * degree19) * b)) * (1 + (((up (tierWidth19 * eb)) + 1) / ((nb / dTier19) - 2)))) / ceiling18)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth19 * eb))) - (up (ceiling19 * eb))) - (up ((j + xi) * ((dTier19 * mb) / degree19)))) : Q) ≥ ((xi * ((dTier19 * mb) / degree19)) : Q) ∧
    ((15 * ((nb / dTier19) + (dTier19 * ((up (tierWidth19 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier19) + (3 * (up (tierWidth19 * eb)))) + (up (ceiling19 * eb)))) + (32 * dTier19)) : Q) ∧
    ((up (tierWidth19 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth19 * eb))) : Q) > ((up (ceiling19 * eb)) : Q) ∧
    ((up (ceiling18 * eb)) : Q) < ((up (ceiling19 * eb)) : Q) ∧
    (((4 * sqTier19) * eb) : Q) > (((2 * (up (tierWidth19 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling19 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier20 : Q := 19994666669907393135531693413613392726419368549967726849712120472568269220505101
theorem dTier20Bracket :
    ((((dTier20 - 2) ^ 3) * mb) : Q) < (((degree20 ^ 3) * nb) : Q) ∧
    (((degree20 ^ 3) * nb) : Q) ≤ (((dTier20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier20 / 2))) + 1) : Q) = (dTier20 : Q) := by decide +kernel

def sqTier20 : Q := 4471539630810331209663801721048169771300
theorem sqrtTier20 :
    ((sqTier20 ^ 2) : Q) ≤ (dTier20 : Q) ∧
    (dTier20 : Q) < (((sqTier20 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier20 :
    ((2 * (((((nb / dTier20) + ((4 * sqTier20) * eb)) + (dTier20 * (up (tierWidth20 * eb)))) + (32 * mb)) + dTier20)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling20 * eb)) + 2) : Q) < ((nb / dTier20) : Q) ∧
    (((4 * sqTier20) * eb) : Q) < ((nb / dTier20) : Q) ∧
    ((((degree20 * (((((nb / dTier20) + ((4 * sqTier20) * eb)) + (dTier20 * (up (tierWidth20 * eb)))) + (32 * mb)) + dTier20)) / ((3 * dTier20) * (up (1 * eb)))) + (((1 / ((3 * degree20) * b)) * (1 + (((up (tierWidth20 * eb)) + 1) / ((nb / dTier20) - 2)))) / ceiling19)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth20 * eb))) - (up (ceiling20 * eb))) - (up ((j + xi) * ((dTier20 * mb) / degree20)))) : Q) ≥ ((xi * ((dTier20 * mb) / degree20)) : Q) ∧
    ((15 * ((nb / dTier20) + (dTier20 * ((up (tierWidth20 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier20) + (3 * (up (tierWidth20 * eb)))) + (up (ceiling20 * eb)))) + (32 * dTier20)) : Q) ∧
    ((up (tierWidth20 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth20 * eb))) : Q) > ((up (ceiling20 * eb)) : Q) ∧
    ((up (ceiling19 * eb)) : Q) < ((up (ceiling20 * eb)) : Q) ∧
    (((4 * sqTier20) * eb) : Q) > (((2 * (up (tierWidth20 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling20 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier21 : Q := 19994636337990444217816068465479916068075718937500612396066695538033418653350809
theorem dTier21Bracket :
    ((((dTier21 - 2) ^ 3) * mb) : Q) < (((degree21 ^ 3) * nb) : Q) ∧
    (((degree21 ^ 3) * nb) : Q) ≤ (((dTier21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier21 / 2))) + 1) : Q) = (dTier21 : Q) := by decide +kernel

def sqTier21 : Q := 4471536239145383938237488135895936580283
theorem sqrtTier21 :
    ((sqTier21 ^ 2) : Q) ≤ (dTier21 : Q) ∧
    (dTier21 : Q) < (((sqTier21 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier21 :
    ((2 * (((((nb / dTier21) + ((4 * sqTier21) * eb)) + (dTier21 * (up (tierWidth21 * eb)))) + (32 * mb)) + dTier21)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling21 * eb)) + 2) : Q) < ((nb / dTier21) : Q) ∧
    (((4 * sqTier21) * eb) : Q) < ((nb / dTier21) : Q) ∧
    ((((degree21 * (((((nb / dTier21) + ((4 * sqTier21) * eb)) + (dTier21 * (up (tierWidth21 * eb)))) + (32 * mb)) + dTier21)) / ((3 * dTier21) * (up (1 * eb)))) + (((1 / ((3 * degree21) * b)) * (1 + (((up (tierWidth21 * eb)) + 1) / ((nb / dTier21) - 2)))) / ceiling20)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth21 * eb))) - (up (ceiling21 * eb))) - (up ((j + xi) * ((dTier21 * mb) / degree21)))) : Q) ≥ ((xi * ((dTier21 * mb) / degree21)) : Q) ∧
    ((15 * ((nb / dTier21) + (dTier21 * ((up (tierWidth21 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier21) + (3 * (up (tierWidth21 * eb)))) + (up (ceiling21 * eb)))) + (32 * dTier21)) : Q) ∧
    ((up (tierWidth21 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth21 * eb))) : Q) > ((up (ceiling21 * eb)) : Q) ∧
    ((up (ceiling20 * eb)) : Q) < ((up (ceiling21 * eb)) : Q) ∧
    (((4 * sqTier21) * eb) : Q) > (((2 * (up (tierWidth21 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling21 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier22 : Q := 19994620532266353616011388206247305402666435078575151482661223238234606270824601
theorem dTier22Bracket :
    ((((dTier22 - 2) ^ 3) * mb) : Q) < (((degree22 ^ 3) * nb) : Q) ∧
    (((degree22 ^ 3) * nb) : Q) ≤ (((dTier22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier22 / 2))) + 1) : Q) = (dTier22 : Q) := by decide +kernel

def sqTier22 : Q := 4471534471774354287026557917863683685618
theorem sqrtTier22 :
    ((sqTier22 ^ 2) : Q) ≤ (dTier22 : Q) ∧
    (dTier22 : Q) < (((sqTier22 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier22 :
    ((2 * (((((nb / dTier22) + ((4 * sqTier22) * eb)) + (dTier22 * (up (tierWidth22 * eb)))) + (32 * mb)) + dTier22)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling22 * eb)) + 2) : Q) < ((nb / dTier22) : Q) ∧
    (((4 * sqTier22) * eb) : Q) < ((nb / dTier22) : Q) ∧
    ((((degree22 * (((((nb / dTier22) + ((4 * sqTier22) * eb)) + (dTier22 * (up (tierWidth22 * eb)))) + (32 * mb)) + dTier22)) / ((3 * dTier22) * (up (1 * eb)))) + (((1 / ((3 * degree22) * b)) * (1 + (((up (tierWidth22 * eb)) + 1) / ((nb / dTier22) - 2)))) / ceiling21)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth22 * eb))) - (up (ceiling22 * eb))) - (up ((j + xi) * ((dTier22 * mb) / degree22)))) : Q) ≥ ((xi * ((dTier22 * mb) / degree22)) : Q) ∧
    ((15 * ((nb / dTier22) + (dTier22 * ((up (tierWidth22 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier22) + (3 * (up (tierWidth22 * eb)))) + (up (ceiling22 * eb)))) + (32 * dTier22)) : Q) ∧
    ((up (tierWidth22 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth22 * eb))) : Q) > ((up (ceiling22 * eb)) : Q) ∧
    ((up (ceiling21 * eb)) : Q) < ((up (ceiling22 * eb)) : Q) ∧
    (((4 * sqTier22) * eb) : Q) > (((2 * (up (tierWidth22 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling22 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier23 : Q := 19994612295881407006403935924373189621651222990217719218568210730132133817632679
theorem dTier23Bracket :
    ((((dTier23 - 2) ^ 3) * mb) : Q) < (((degree23 ^ 3) * nb) : Q) ∧
    (((degree23 ^ 3) * nb) : Q) ≤ (((dTier23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier23 / 2))) + 1) : Q) = (dTier23 : Q) := by decide +kernel

def sqTier23 : Q := 4471533550794560124207567461211651267848
theorem sqrtTier23 :
    ((sqTier23 ^ 2) : Q) ≤ (dTier23 : Q) ∧
    (dTier23 : Q) < (((sqTier23 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier23 :
    ((2 * (((((nb / dTier23) + ((4 * sqTier23) * eb)) + (dTier23 * (up (tierWidth23 * eb)))) + (32 * mb)) + dTier23)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling23 * eb)) + 2) : Q) < ((nb / dTier23) : Q) ∧
    (((4 * sqTier23) * eb) : Q) < ((nb / dTier23) : Q) ∧
    ((((degree23 * (((((nb / dTier23) + ((4 * sqTier23) * eb)) + (dTier23 * (up (tierWidth23 * eb)))) + (32 * mb)) + dTier23)) / ((3 * dTier23) * (up (1 * eb)))) + (((1 / ((3 * degree23) * b)) * (1 + (((up (tierWidth23 * eb)) + 1) / ((nb / dTier23) - 2)))) / ceiling22)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth23 * eb))) - (up (ceiling23 * eb))) - (up ((j + xi) * ((dTier23 * mb) / degree23)))) : Q) ≥ ((xi * ((dTier23 * mb) / degree23)) : Q) ∧
    ((15 * ((nb / dTier23) + (dTier23 * ((up (tierWidth23 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier23) + (3 * (up (tierWidth23 * eb)))) + (up (ceiling23 * eb)))) + (32 * dTier23)) : Q) ∧
    ((up (tierWidth23 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth23 * eb))) : Q) > ((up (ceiling23 * eb)) : Q) ∧
    ((up (ceiling22 * eb)) : Q) < ((up (ceiling23 * eb)) : Q) ∧
    (((4 * sqTier23) * eb) : Q) > (((2 * (up (tierWidth23 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling23 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier24 : Q := 19994608004221043373978379552155523851774920472614450639007347446949438498773657
theorem dTier24Bracket :
    ((((dTier24 - 2) ^ 3) * mb) : Q) < (((degree24 ^ 3) * nb) : Q) ∧
    (((degree24 ^ 3) * nb) : Q) ≤ (((dTier24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier24 / 2))) + 1) : Q) = (dTier24 : Q) := by decide +kernel

def sqTier24 : Q := 4471533070907677338630808941002824300555
theorem sqrtTier24 :
    ((sqTier24 ^ 2) : Q) ≤ (dTier24 : Q) ∧
    (dTier24 : Q) < (((sqTier24 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier24 :
    ((2 * (((((nb / dTier24) + ((4 * sqTier24) * eb)) + (dTier24 * (up (tierWidth24 * eb)))) + (32 * mb)) + dTier24)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling24 * eb)) + 2) : Q) < ((nb / dTier24) : Q) ∧
    (((4 * sqTier24) * eb) : Q) < ((nb / dTier24) : Q) ∧
    ((((degree24 * (((((nb / dTier24) + ((4 * sqTier24) * eb)) + (dTier24 * (up (tierWidth24 * eb)))) + (32 * mb)) + dTier24)) / ((3 * dTier24) * (up (1 * eb)))) + (((1 / ((3 * degree24) * b)) * (1 + (((up (tierWidth24 * eb)) + 1) / ((nb / dTier24) - 2)))) / ceiling23)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth24 * eb))) - (up (ceiling24 * eb))) - (up ((j + xi) * ((dTier24 * mb) / degree24)))) : Q) ≥ ((xi * ((dTier24 * mb) / degree24)) : Q) ∧
    ((15 * ((nb / dTier24) + (dTier24 * ((up (tierWidth24 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier24) + (3 * (up (tierWidth24 * eb)))) + (up (ceiling24 * eb)))) + (32 * dTier24)) : Q) ∧
    ((up (tierWidth24 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth24 * eb))) : Q) > ((up (ceiling24 * eb)) : Q) ∧
    ((up (ceiling23 * eb)) : Q) < ((up (ceiling24 * eb)) : Q) ∧
    (((4 * sqTier24) * eb) : Q) > (((2 * (up (tierWidth24 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling24 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier25 : Q := 19994605767764890278428685531847544611032765917352872428493450986130683212896565
theorem dTier25Bracket :
    ((((dTier25 - 2) ^ 3) * mb) : Q) < (((degree25 ^ 3) * nb) : Q) ∧
    (((degree25 ^ 3) * nb) : Q) ≤ (((dTier25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier25 / 2))) + 1) : Q) = (dTier25 : Q) := by decide +kernel

def sqTier25 : Q := 4471532820830558354007436129299840744142
theorem sqrtTier25 :
    ((sqTier25 ^ 2) : Q) ≤ (dTier25 : Q) ∧
    (dTier25 : Q) < (((sqTier25 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier25 :
    ((2 * (((((nb / dTier25) + ((4 * sqTier25) * eb)) + (dTier25 * (up (tierWidth25 * eb)))) + (32 * mb)) + dTier25)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling25 * eb)) + 2) : Q) < ((nb / dTier25) : Q) ∧
    (((4 * sqTier25) * eb) : Q) < ((nb / dTier25) : Q) ∧
    ((((degree25 * (((((nb / dTier25) + ((4 * sqTier25) * eb)) + (dTier25 * (up (tierWidth25 * eb)))) + (32 * mb)) + dTier25)) / ((3 * dTier25) * (up (1 * eb)))) + (((1 / ((3 * degree25) * b)) * (1 + (((up (tierWidth25 * eb)) + 1) / ((nb / dTier25) - 2)))) / ceiling24)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth25 * eb))) - (up (ceiling25 * eb))) - (up ((j + xi) * ((dTier25 * mb) / degree25)))) : Q) ≥ ((xi * ((dTier25 * mb) / degree25)) : Q) ∧
    ((15 * ((nb / dTier25) + (dTier25 * ((up (tierWidth25 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier25) + (3 * (up (tierWidth25 * eb)))) + (up (ceiling25 * eb)))) + (32 * dTier25)) : Q) ∧
    ((up (tierWidth25 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth25 * eb))) : Q) > ((up (ceiling25 * eb)) : Q) ∧
    ((up (ceiling24 * eb)) : Q) < ((up (ceiling25 * eb)) : Q) ∧
    (((4 * sqTier25) * eb) : Q) > (((2 * (up (tierWidth25 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling25 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier26 : Q := 19994604602422307089233385798012895244727240723888900174698045509694100626866403
theorem dTier26Bracket :
    ((((dTier26 - 2) ^ 3) * mb) : Q) < (((degree26 ^ 3) * nb) : Q) ∧
    (((degree26 ^ 3) * nb) : Q) ≤ (((dTier26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier26 / 2))) + 1) : Q) = (dTier26 : Q) := by decide +kernel

def sqTier26 : Q := 4471532690523720982677094342154595082777
theorem sqrtTier26 :
    ((sqTier26 ^ 2) : Q) ≤ (dTier26 : Q) ∧
    (dTier26 : Q) < (((sqTier26 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier26 :
    ((2 * (((((nb / dTier26) + ((4 * sqTier26) * eb)) + (dTier26 * (up (tierWidth26 * eb)))) + (32 * mb)) + dTier26)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling26 * eb)) + 2) : Q) < ((nb / dTier26) : Q) ∧
    (((4 * sqTier26) * eb) : Q) < ((nb / dTier26) : Q) ∧
    ((((degree26 * (((((nb / dTier26) + ((4 * sqTier26) * eb)) + (dTier26 * (up (tierWidth26 * eb)))) + (32 * mb)) + dTier26)) / ((3 * dTier26) * (up (1 * eb)))) + (((1 / ((3 * degree26) * b)) * (1 + (((up (tierWidth26 * eb)) + 1) / ((nb / dTier26) - 2)))) / ceiling25)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth26 * eb))) - (up (ceiling26 * eb))) - (up ((j + xi) * ((dTier26 * mb) / degree26)))) : Q) ≥ ((xi * ((dTier26 * mb) / degree26)) : Q) ∧
    ((15 * ((nb / dTier26) + (dTier26 * ((up (tierWidth26 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier26) + (3 * (up (tierWidth26 * eb)))) + (up (ceiling26 * eb)))) + (32 * dTier26)) : Q) ∧
    ((up (tierWidth26 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth26 * eb))) : Q) > ((up (ceiling26 * eb)) : Q) ∧
    ((up (ceiling25 * eb)) : Q) < ((up (ceiling26 * eb)) : Q) ∧
    (((4 * sqTier26) * eb) : Q) > (((2 * (up (tierWidth26 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling26 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier27 : Q := 19994603995257091870026445015360628811325464383174633160820776944244431603774871
theorem dTier27Bracket :
    ((((dTier27 - 2) ^ 3) * mb) : Q) < (((degree27 ^ 3) * nb) : Q) ∧
    (((degree27 ^ 3) * nb) : Q) ≤ (((dTier27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier27 / 2))) + 1) : Q) = (dTier27 : Q) := by decide +kernel

def sqTier27 : Q := 4471532622631427461564848712865143479744
theorem sqrtTier27 :
    ((sqTier27 ^ 2) : Q) ≤ (dTier27 : Q) ∧
    (dTier27 : Q) < (((sqTier27 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier27 :
    ((2 * (((((nb / dTier27) + ((4 * sqTier27) * eb)) + (dTier27 * (up (tierWidth27 * eb)))) + (32 * mb)) + dTier27)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling27 * eb)) + 2) : Q) < ((nb / dTier27) : Q) ∧
    (((4 * sqTier27) * eb) : Q) < ((nb / dTier27) : Q) ∧
    ((((degree27 * (((((nb / dTier27) + ((4 * sqTier27) * eb)) + (dTier27 * (up (tierWidth27 * eb)))) + (32 * mb)) + dTier27)) / ((3 * dTier27) * (up (1 * eb)))) + (((1 / ((3 * degree27) * b)) * (1 + (((up (tierWidth27 * eb)) + 1) / ((nb / dTier27) - 2)))) / ceiling26)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth27 * eb))) - (up (ceiling27 * eb))) - (up ((j + xi) * ((dTier27 * mb) / degree27)))) : Q) ≥ ((xi * ((dTier27 * mb) / degree27)) : Q) ∧
    ((15 * ((nb / dTier27) + (dTier27 * ((up (tierWidth27 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier27) + (3 * (up (tierWidth27 * eb)))) + (up (ceiling27 * eb)))) + (32 * dTier27)) : Q) ∧
    ((up (tierWidth27 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth27 * eb))) : Q) > ((up (ceiling27 * eb)) : Q) ∧
    ((up (ceiling26 * eb)) : Q) < ((up (ceiling27 * eb)) : Q) ∧
    (((4 * sqTier27) * eb) : Q) > (((2 * (up (tierWidth27 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling27 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier28 : Q := 19994603678851155301379403360849890182825894493906063275763624535620634307245467
theorem dTier28Bracket :
    ((((dTier28 - 2) ^ 3) * mb) : Q) < (((degree28 ^ 3) * nb) : Q) ∧
    (((degree28 ^ 3) * nb) : Q) ≤ (((dTier28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier28 / 2))) + 1) : Q) = (dTier28 : Q) := by decide +kernel

def sqTier28 : Q := 4471532587251395096488000151782375826010
theorem sqrtTier28 :
    ((sqTier28 ^ 2) : Q) ≤ (dTier28 : Q) ∧
    (dTier28 : Q) < (((sqTier28 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier28 :
    ((2 * (((((nb / dTier28) + ((4 * sqTier28) * eb)) + (dTier28 * (up (tierWidth28 * eb)))) + (32 * mb)) + dTier28)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling28 * eb)) + 2) : Q) < ((nb / dTier28) : Q) ∧
    (((4 * sqTier28) * eb) : Q) < ((nb / dTier28) : Q) ∧
    ((((degree28 * (((((nb / dTier28) + ((4 * sqTier28) * eb)) + (dTier28 * (up (tierWidth28 * eb)))) + (32 * mb)) + dTier28)) / ((3 * dTier28) * (up (1 * eb)))) + (((1 / ((3 * degree28) * b)) * (1 + (((up (tierWidth28 * eb)) + 1) / ((nb / dTier28) - 2)))) / ceiling27)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth28 * eb))) - (up (ceiling28 * eb))) - (up ((j + xi) * ((dTier28 * mb) / degree28)))) : Q) ≥ ((xi * ((dTier28 * mb) / degree28)) : Q) ∧
    ((15 * ((nb / dTier28) + (dTier28 * ((up (tierWidth28 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier28) + (3 * (up (tierWidth28 * eb)))) + (up (ceiling28 * eb)))) + (32 * dTier28)) : Q) ∧
    ((up (tierWidth28 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth28 * eb))) : Q) > ((up (ceiling28 * eb)) : Q) ∧
    ((up (ceiling27 * eb)) : Q) < ((up (ceiling28 * eb)) : Q) ∧
    (((4 * sqTier28) * eb) : Q) > (((2 * (up (tierWidth28 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling28 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier29 : Q := 19994603514020388579879408769173189340511918755806393990853501514516986202928135
theorem dTier29Bracket :
    ((((dTier29 - 2) ^ 3) * mb) : Q) < (((degree29 ^ 3) * nb) : Q) ∧
    (((degree29 ^ 3) * nb) : Q) ≤ (((dTier29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier29 / 2))) + 1) : Q) = (dTier29 : Q) := by decide +kernel

def sqTier29 : Q := 4471532568820268425159613919629552410604
theorem sqrtTier29 :
    ((sqTier29 ^ 2) : Q) ≤ (dTier29 : Q) ∧
    (dTier29 : Q) < (((sqTier29 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier29 :
    ((2 * (((((nb / dTier29) + ((4 * sqTier29) * eb)) + (dTier29 * (up (tierWidth29 * eb)))) + (32 * mb)) + dTier29)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling29 * eb)) + 2) : Q) < ((nb / dTier29) : Q) ∧
    (((4 * sqTier29) * eb) : Q) < ((nb / dTier29) : Q) ∧
    ((((degree29 * (((((nb / dTier29) + ((4 * sqTier29) * eb)) + (dTier29 * (up (tierWidth29 * eb)))) + (32 * mb)) + dTier29)) / ((3 * dTier29) * (up (1 * eb)))) + (((1 / ((3 * degree29) * b)) * (1 + (((up (tierWidth29 * eb)) + 1) / ((nb / dTier29) - 2)))) / ceiling28)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth29 * eb))) - (up (ceiling29 * eb))) - (up ((j + xi) * ((dTier29 * mb) / degree29)))) : Q) ≥ ((xi * ((dTier29 * mb) / degree29)) : Q) ∧
    ((15 * ((nb / dTier29) + (dTier29 * ((up (tierWidth29 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier29) + (3 * (up (tierWidth29 * eb)))) + (up (ceiling29 * eb)))) + (32 * dTier29)) : Q) ∧
    ((up (tierWidth29 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth29 * eb))) : Q) > ((up (ceiling29 * eb)) : Q) ∧
    ((up (ceiling28 * eb)) : Q) < ((up (ceiling29 * eb)) : Q) ∧
    (((4 * sqTier29) * eb) : Q) > (((2 * (up (tierWidth29 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling29 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier30 : Q := 19994603427858854870694320480663170055840640421474572692716447928617696208172737
theorem dTier30Bracket :
    ((((dTier30 - 2) ^ 3) * mb) : Q) < (((degree30 ^ 3) * nb) : Q) ∧
    (((degree30 ^ 3) * nb) : Q) ≤ (((dTier30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier30 / 2))) + 1) : Q) = (dTier30 : Q) := by decide +kernel

def sqTier30 : Q := 4471532559185816201462639603686844784467
theorem sqrtTier30 :
    ((sqTier30 ^ 2) : Q) ≤ (dTier30 : Q) ∧
    (dTier30 : Q) < (((sqTier30 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier30 :
    ((2 * (((((nb / dTier30) + ((4 * sqTier30) * eb)) + (dTier30 * (up (tierWidth30 * eb)))) + (32 * mb)) + dTier30)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling30 * eb)) + 2) : Q) < ((nb / dTier30) : Q) ∧
    (((4 * sqTier30) * eb) : Q) < ((nb / dTier30) : Q) ∧
    ((((degree30 * (((((nb / dTier30) + ((4 * sqTier30) * eb)) + (dTier30 * (up (tierWidth30 * eb)))) + (32 * mb)) + dTier30)) / ((3 * dTier30) * (up (1 * eb)))) + (((1 / ((3 * degree30) * b)) * (1 + (((up (tierWidth30 * eb)) + 1) / ((nb / dTier30) - 2)))) / ceiling29)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth30 * eb))) - (up (ceiling30 * eb))) - (up ((j + xi) * ((dTier30 * mb) / degree30)))) : Q) ≥ ((xi * ((dTier30 * mb) / degree30)) : Q) ∧
    ((15 * ((nb / dTier30) + (dTier30 * ((up (tierWidth30 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier30) + (3 * (up (tierWidth30 * eb)))) + (up (ceiling30 * eb)))) + (32 * dTier30)) : Q) ∧
    ((up (tierWidth30 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth30 * eb))) : Q) > ((up (ceiling30 * eb)) : Q) ∧
    ((up (ceiling29 * eb)) : Q) < ((up (ceiling30 * eb)) : Q) ∧
    (((4 * sqTier30) * eb) : Q) > (((2 * (up (tierWidth30 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling30 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

#print axioms dOldBracket
#print axioms allBandEndpoints
#print axioms activeStepGaps
#print axioms allNearEndpoints
#print axioms allFarEndpoints
#print axioms symbolicTuple
#print axioms dTier1Bracket
#print axioms sqrtTier1
#print axioms roundedTier1
#print axioms dTier2Bracket
#print axioms sqrtTier2
#print axioms roundedTier2
#print axioms dTier3Bracket
#print axioms sqrtTier3
#print axioms roundedTier3
#print axioms dTier4Bracket
#print axioms sqrtTier4
#print axioms roundedTier4
#print axioms dTier5Bracket
#print axioms sqrtTier5
#print axioms roundedTier5
#print axioms dTier6Bracket
#print axioms sqrtTier6
#print axioms roundedTier6
#print axioms dTier7Bracket
#print axioms sqrtTier7
#print axioms roundedTier7
#print axioms dTier8Bracket
#print axioms sqrtTier8
#print axioms roundedTier8
#print axioms dTier9Bracket
#print axioms sqrtTier9
#print axioms roundedTier9
#print axioms dTier10Bracket
#print axioms sqrtTier10
#print axioms roundedTier10
#print axioms dTier11Bracket
#print axioms sqrtTier11
#print axioms roundedTier11
#print axioms dTier12Bracket
#print axioms sqrtTier12
#print axioms roundedTier12
#print axioms dTier13Bracket
#print axioms sqrtTier13
#print axioms roundedTier13
#print axioms dTier14Bracket
#print axioms sqrtTier14
#print axioms roundedTier14
#print axioms dTier15Bracket
#print axioms sqrtTier15
#print axioms roundedTier15
#print axioms dTier16Bracket
#print axioms sqrtTier16
#print axioms roundedTier16
#print axioms dTier17Bracket
#print axioms sqrtTier17
#print axioms roundedTier17
#print axioms dTier18Bracket
#print axioms sqrtTier18
#print axioms roundedTier18
#print axioms dTier19Bracket
#print axioms sqrtTier19
#print axioms roundedTier19
#print axioms dTier20Bracket
#print axioms sqrtTier20
#print axioms roundedTier20
#print axioms dTier21Bracket
#print axioms sqrtTier21
#print axioms roundedTier21
#print axioms dTier22Bracket
#print axioms sqrtTier22
#print axioms roundedTier22
#print axioms dTier23Bracket
#print axioms sqrtTier23
#print axioms roundedTier23
#print axioms dTier24Bracket
#print axioms sqrtTier24
#print axioms roundedTier24
#print axioms dTier25Bracket
#print axioms sqrtTier25
#print axioms roundedTier25
#print axioms dTier26Bracket
#print axioms sqrtTier26
#print axioms roundedTier26
#print axioms dTier27Bracket
#print axioms sqrtTier27
#print axioms roundedTier27
#print axioms dTier28Bracket
#print axioms sqrtTier28
#print axioms roundedTier28
#print axioms dTier29Bracket
#print axioms sqrtTier29
#print axioms roundedTier29
#print axioms dTier30Bracket
#print axioms sqrtTier30
#print axioms roundedTier30
end Rounded12
