import Round15

open Ledger
open Round15
namespace Rounded15
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 23856790556311060823446139616126217543526407915750869374839927390156392710235905
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4884341363614040113935121609824792298789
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

def tupleBits : Q := (2 ^ 75)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((76 + 3) : Q) ∧
    ((1 / (2 ^ 133)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 67)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 133) - 67) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 133) - 1) : Q) > (69 : Q) ∧
    ((((tupleBits / 4) - 67) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def dTier1 : Q := 28687668777781558415841348962023129374365282748847016223154017181850768601770231
theorem dTier1Bracket :
    ((((dTier1 - 2) ^ 3) * mb) : Q) < (((degree1 ^ 3) * nb) : Q) ∧
    (((degree1 ^ 3) * nb) : Q) ≤ (((dTier1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier1 / 2))) + 1) : Q) = (dTier1 : Q) := by decide +kernel

def sqTier1 : Q := 5356087077128373051731181677501726016774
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

def dTier2 : Q := 28687668777781556715900142619201255429153911238967894614908541358602538649405741
theorem dTier2Bracket :
    ((((dTier2 - 2) ^ 3) * mb) : Q) < (((degree2 ^ 3) * nb) : Q) ∧
    (((degree2 ^ 3) * nb) : Q) ≤ (((dTier2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier2 / 2))) + 1) : Q) = (dTier2 : Q) := by decide +kernel

def sqTier2 : Q := 5356087077128372893038727478807764990259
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

def dTier3 : Q := 28687668777781554497418241501844555263436264205394359782819525313190509098722353
theorem dTier3Bracket :
    ((((dTier3 - 2) ^ 3) * mb) : Q) < (((degree3 ^ 3) * nb) : Q) ∧
    (((degree3 ^ 3) * nb) : Q) ≤ (((dTier3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier3 / 2))) + 1) : Q) = (dTier3 : Q) := by decide +kernel

def sqTier3 : Q := 5356087077128372685939601832517892764779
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

def dTier4 : Q := 28687668777781551602222850583419745837707568891277442025527226163627818661352813
theorem dTier4Bracket :
    ((((dTier4 - 2) ^ 3) * mb) : Q) < (((degree4 ^ 3) * nb) : Q) ∧
    (((degree4 ^ 3) * nb) : Q) ≤ (((dTier4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier4 / 2))) + 1) : Q) = (dTier4 : Q) := by decide +kernel

def sqTier4 : Q := 5356087077128372415668100526879772594860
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

def dTier5 : Q := 28687668777781547823893017191835032369331962877837268303414161042897267750807905
theorem dTier5Bracket :
    ((((dTier5 - 2) ^ 3) * mb) : Q) < (((degree5 ^ 3) * nb) : Q) ∧
    (((degree5 ^ 3) * nb) : Q) ≤ (((dTier5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier5 / 2))) + 1) : Q) = (dTier5 : Q) := by decide +kernel

def sqTier5 : Q := 5356087077128372062954470316697564575374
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

def dTier6 : Q := 28687668777781542893042279300227688877556846311821287748744344974897125762981451
theorem dTier6Bracket :
    ((((dTier6 - 2) ^ 3) * mb) : Q) < (((degree6 ^ 3) * nb) : Q) ∧
    (((degree6 ^ 3) * nb) : Q) ≤ (((dTier6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier6 / 2))) + 1) : Q) = (dTier6 : Q) := by decide +kernel

def sqTier6 : Q := 5356087077128371602651018665641878422270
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

def dTier7 : Q := 28687668777781536458112013521535955227552996324939097495458074571353518568831593
theorem dTier7Bracket :
    ((((dTier7 - 2) ^ 3) * mb) : Q) < (((degree7 ^ 3) * nb) : Q) ∧
    (((degree7 ^ 3) * nb) : Q) ≤ (((dTier7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier7 / 2))) + 1) : Q) = (dTier7 : Q) := by decide +kernel

def sqTier7 : Q := 5356087077128371001939139534959907137195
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

def dTier8 : Q := 28687668777781528060306091711897451421452583658314648712994620144953043851520081
theorem dTier8Bracket :
    ((((dTier8 - 2) ^ 3) * mb) : Q) < (((degree8 ^ 3) * nb) : Q) ∧
    (((degree8 ^ 3) * nb) : Q) ≤ (((dTier8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier8 / 2))) + 1) : Q) = (dTier8 : Q) := by decide +kernel

def sqTier8 : Q := 5356087077128370217989420189464817411016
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

def dTier9 : Q := 28687668777781517100879744126965577734998794229263527695148666698244297813559845
theorem dTier9Bracket :
    ((((dTier9 - 2) ^ 3) * mb) : Q) < (((degree9 ^ 3) * nb) : Q) ∧
    (((degree9 ^ 3) * nb) : Q) ≤ (((dTier9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier9 / 2))) + 1) : Q) = (dTier9 : Q) := by decide +kernel

def sqTier9 : Q := 5356087077128369194907999950423906229428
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

def dTier10 : Q := 28687668777781502798450396821202989528583519794714527716048548890437073309147767
theorem dTier10Bracket :
    ((((dTier10 - 2) ^ 3) * mb) : Q) < (((degree10 ^ 3) * nb) : Q) ∧
    (((degree10 ^ 3) * nb) : Q) ≤ (((dTier10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier10 / 2))) + 1) : Q) = (dTier10 : Q) := by decide +kernel

def sqTier10 : Q := 5356087077128367859751462972134369788301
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

def dTier11 : Q := 28687668777781484133286843125107703625955823093327442370232092524374584021790527
theorem dTier11Bracket :
    ((((dTier11 - 2) ^ 3) * mb) : Q) < (((degree11 ^ 3) * nb) : Q) ∧
    (((degree11 ^ 3) * nb) : Q) ≤ (((dTier11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier11 / 2))) + 1) : Q) = (dTier11 : Q) := by decide +kernel

def sqTier11 : Q := 5356087077128366117326135964259484379753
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

def dTier12 : Q := 28687668777781459774604689867234342890136371069331157168191021897871241933194713
theorem dTier12Bracket :
    ((((dTier12 - 2) ^ 3) * mb) : Q) < (((degree12 ^ 3) * nb) : Q) ∧
    (((degree12 ^ 3) * nb) : Q) ≤ (((dTier12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier12 / 2))) + 1) : Q) = (dTier12 : Q) := by decide +kernel

def sqTier12 : Q := 5356087077128363843400992245569280578526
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

def dTier13 : Q := 28687668777781427985684408943687178168037029475334176724373422586118731192402811
theorem dTier13Bracket :
    ((((dTier13 - 2) ^ 3) * mb) : Q) < (((degree13 ^ 3) * nb) : Q) ∧
    (((degree13 ^ 3) * nb) : Q) ≤ (((dTier13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier13 / 2))) + 1) : Q) = (dTier13 : Q) := by decide +kernel

def sqTier13 : Q := 5356087077128360875850257617949303265097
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

def dTier14 : Q := 28687668777781386500047120635398248755559189887297410433277163692928808920202803
theorem dTier14Bracket :
    ((((dTier14 - 2) ^ 3) * mb) : Q) < (((degree14 ^ 3) * nb) : Q) ∧
    (((degree14 ^ 3) * nb) : Q) ≤ (((dTier14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier14 / 2))) + 1) : Q) = (dTier14 : Q) := by decide +kernel

def sqTier14 : Q := 5356087077128357003094205400196756631340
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

def dTier15 : Q := 28687668777781332359859721878267160853299876354170761370037479063167105017697765
theorem dTier15Bracket :
    ((((dTier15 - 2) ^ 3) * mb) : Q) < (((degree15 ^ 3) * nb) : Q) ∧
    (((degree15 ^ 3) * nb) : Q) ≤ (((dTier15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier15 / 2))) + 1) : Q) = (dTier15 : Q) := by decide +kernel

def sqTier15 : Q := 5356087077128351949013995432420736722298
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

def dTier16 : Q := 28687668777781261705048004708366689829262166230160943084029981843556428472325305
theorem dTier16Bracket :
    ((((dTier16 - 2) ^ 3) * mb) : Q) < (((degree16 ^ 3) * nb) : Q) ∧
    (((degree16 ^ 3) * nb) : Q) ≤ (((dTier16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier16 / 2))) + 1) : Q) = (dTier16 : Q) := by decide +kernel

def sqTier16 : Q := 5356087077128345353265018639152901826376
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

def dTier17 : Q := 28687668777781169498082003143163561415555198589132891712044024124276305371764061
theorem dTier17Bracket :
    ((((dTier17 - 2) ^ 3) * mb) : Q) < (((degree17 ^ 3) * nb) : Q) ∧
    (((degree17 ^ 3) * nb) : Q) ≤ (((dTier17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier17 / 2))) + 1) : Q) = (dTier17 : Q) := by decide +kernel

def sqTier17 : Q := 5356087077128336745585132766027300560356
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

def dTier18 : Q := 28687668777781049164811379770829250207910342809139478060177718479578111904045209
theorem dTier18Bracket :
    ((((dTier18 - 2) ^ 3) * mb) : Q) < (((degree18 ^ 3) * nb) : Q) ∧
    (((degree18 ^ 3) * nb) : Q) ≤ (((dTier18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier18 / 2))) + 1) : Q) = (dTier18 : Q) := by decide +kernel

def sqTier18 : Q := 5356087077128325512266024006402735405919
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

def dTier19 : Q := 28687668777780892125743217902525479276323235447501548092100824617188300911331241
theorem dTier19Bracket :
    ((((dTier19 - 2) ^ 3) * mb) : Q) < (((degree19 ^ 3) * nb) : Q) ∧
    (((degree19 ^ 3) * nb) : Q) ≤ (((dTier19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier19 / 2))) + 1) : Q) = (dTier19 : Q) := by decide +kernel

def sqTier19 : Q := 5356087077128310852397177543840983841614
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

def dTier20 : Q := 28687668777780687184343375585133648604345196517315941878175790014174491186895395
theorem dTier20Bracket :
    ((((dTier20 - 2) ^ 3) * mb) : Q) < (((degree20 ^ 3) * nb) : Q) ∧
    (((degree20 ^ 3) * nb) : Q) ≤ (((dTier20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier20 / 2))) + 1) : Q) = (dTier20 : Q) := by decide +kernel

def sqTier20 : Q := 5356087077128291720762750103018665052826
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

def dTier21 : Q := 28687668777780419728748656877082391359464550385127897015906921029942751845036087
theorem dTier21Bracket :
    ((((dTier21 - 2) ^ 3) * mb) : Q) < (((degree21 ^ 3) * nb) : Q) ∧
    (((degree21 ^ 3) * nb) : Q) ≤ (((dTier21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier21 / 2))) + 1) : Q) = (dTier21 : Q) := by decide +kernel

def sqTier21 : Q := 5356087077128266753320019307545990133592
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

def dTier22 : Q := 28687668777780070689973663620825276630946850179102857936321693245476995085894119
theorem dTier22Bracket :
    ((((dTier22 - 2) ^ 3) * mb) : Q) < (((degree22 ^ 3) * nb) : Q) ∧
    (((degree22 ^ 3) * nb) : Q) ≤ (((dTier22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier22 / 2))) + 1) : Q) = (dTier22 : Q) := by decide +kernel

def sqTier22 : Q := 5356087077128234169946189956097635742711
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

def dTier23 : Q := 28687668777779615182334809117506447221749202879631929141915348315456556302642669
theorem dTier23Bracket :
    ((((dTier23 - 2) ^ 3) * mb) : Q) < (((degree23 ^ 3) * nb) : Q) ∧
    (((degree23 ^ 3) * nb) : Q) ≤ (((dTier23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier23 / 2))) + 1) : Q) = (dTier23 : Q) := by decide +kernel

def sqTier23 : Q := 5356087077128191647519622282180145756071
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

def dTier24 : Q := 28687668777779020729156766574315252862234015123056586260882633629822487642995501
theorem dTier24Bracket :
    ((((dTier24 - 2) ^ 3) * mb) : Q) < (((degree24 ^ 3) * nb) : Q) ∧
    (((degree24 ^ 3) * nb) : Q) ≤ (((dTier24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier24 / 2))) + 1) : Q) = (dTier24 : Q) := by decide +kernel

def sqTier24 : Q := 5356087077128136154286457626637268540157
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

def dTier25 : Q := 28687668777778244947258193922369105566206590605684952417288860400303626392120169
theorem dTier25Bracket :
    ((((dTier25 - 2) ^ 3) * mb) : Q) < (((degree25 ^ 3) * nb) : Q) ∧
    (((degree25 ^ 3) * nb) : Q) ≤ (((dTier25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier25 / 2))) + 1) : Q) = (dTier25 : Q) := by decide +kernel

def sqTier25 : Q := 5356087077128063733703352709931965724220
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

def dTier26 : Q := 28687668777777232525125748291433529525295773715625940281843825248722089479249095
theorem dTier26Bracket :
    ((((dTier26 - 2) ^ 3) * mb) : Q) < (((degree26 ^ 3) * nb) : Q) ∧
    (((degree26 ^ 3) * nb) : Q) ≤ (((dTier26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier26 / 2))) + 1) : Q) = (dTier26 : Q) := by decide +kernel

def sqTier26 : Q := 5356087077127969222344793123082938857320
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

def dTier27 : Q := 28687668777775911279326959209625577545527661347341886741141942658682944547595601
theorem dTier27Bracket :
    ((((dTier27 - 2) ^ 3) * mb) : Q) < (((degree27 ^ 3) * nb) : Q) ∧
    (((degree27 ^ 3) * nb) : Q) ≤ (((dTier27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier27 / 2))) + 1) : Q) = (dTier27 : Q) := by decide +kernel

def sqTier27 : Q := 5356087077127845881762408718223866336463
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

def dTier28 : Q := 28687668777774187007993024123377549234567328933026944971964253722296818409251477
theorem dTier28Bracket :
    ((((dTier28 - 2) ^ 3) * mb) : Q) < (((degree28 ^ 3) * nb) : Q) ∧
    (((degree28 ^ 3) * nb) : Q) ≤ (((dTier28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier28 / 2))) + 1) : Q) = (dTier28 : Q) := by decide +kernel

def sqTier28 : Q := 5356087077127684918048683983809739888738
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

def dTier29 : Q := 28687668777771936774436365184222418196252607921562908748758880414182604511124165
theorem dTier29Bracket :
    ((((dTier29 - 2) ^ 3) * mb) : Q) < (((degree29 ^ 3) * nb) : Q) ∧
    (((degree29 ^ 3) * nb) : Q) ≤ (((dTier29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier29 / 2))) + 1) : Q) = (dTier29 : Q) := by decide +kernel

def sqTier29 : Q := 5356087077127474854851030957725701551860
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

def dTier30 : Q := 28687668777769000142039909908519324655959571113833751940105366441198636241157887
theorem dTier30Bracket :
    ((((dTier30 - 2) ^ 3) * mb) : Q) < (((degree30 ^ 3) * nb) : Q) ∧
    (((degree30 ^ 3) * nb) : Q) ≤ (((dTier30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier30 / 2))) + 1) : Q) = (dTier30 : Q) := by decide +kernel

def sqTier30 : Q := 5356087077127200715133531228677300581479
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

def dTier31 : Q := 28687668777765167735485315504683087715628190940018158445667316845315353994950535
theorem dTier31Bracket :
    ((((dTier31 - 2) ^ 3) * mb) : Q) < (((degree31 ^ 3) * nb) : Q) ∧
    (((degree31 ^ 3) * nb) : Q) ≤ (((dTier31 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier31 / 2))) + 1) : Q) = (dTier31 : Q) := by decide +kernel

def sqTier31 : Q := 5356087077126842953347790238873024396188
theorem sqrtTier31 :
    ((sqTier31 ^ 2) : Q) ≤ (dTier31 : Q) ∧
    (dTier31 : Q) < (((sqTier31 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier31 :
    ((2 * (((((nb / dTier31) + ((4 * sqTier31) * eb)) + (dTier31 * (up (tierWidth31 * eb)))) + (32 * mb)) + dTier31)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling31 * eb)) + 2) : Q) < ((nb / dTier31) : Q) ∧
    (((4 * sqTier31) * eb) : Q) < ((nb / dTier31) : Q) ∧
    ((((degree31 * (((((nb / dTier31) + ((4 * sqTier31) * eb)) + (dTier31 * (up (tierWidth31 * eb)))) + (32 * mb)) + dTier31)) / ((3 * dTier31) * (up (1 * eb)))) + (((1 / ((3 * degree31) * b)) * (1 + (((up (tierWidth31 * eb)) + 1) / ((nb / dTier31) - 2)))) / ceiling30)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth31 * eb))) - (up (ceiling31 * eb))) - (up ((j + xi) * ((dTier31 * mb) / degree31)))) : Q) ≥ ((xi * ((dTier31 * mb) / degree31)) : Q) ∧
    ((15 * ((nb / dTier31) + (dTier31 * ((up (tierWidth31 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier31) + (3 * (up (tierWidth31 * eb)))) + (up (ceiling31 * eb)))) + (32 * dTier31)) : Q) ∧
    ((up (tierWidth31 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth31 * eb))) : Q) > ((up (ceiling31 * eb)) : Q) ∧
    ((up (ceiling30 * eb)) : Q) < ((up (ceiling31 * eb)) : Q) ∧
    (((4 * sqTier31) * eb) : Q) > (((2 * (up (tierWidth31 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling31 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier32 : Q := 28687668777760166312761306449826926137288955225180042832948995490311487356513725
theorem dTier32Bracket :
    ((((dTier32 - 2) ^ 3) * mb) : Q) < (((degree32 ^ 3) * nb) : Q) ∧
    (((degree32 ^ 3) * nb) : Q) ≤ (((dTier32 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier32 / 2))) + 1) : Q) = (dTier32 : Q) := by decide +kernel

def sqTier32 : Q := 5356087077126376061879075340956304457939
theorem sqrtTier32 :
    ((sqTier32 ^ 2) : Q) ≤ (dTier32 : Q) ∧
    (dTier32 : Q) < (((sqTier32 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier32 :
    ((2 * (((((nb / dTier32) + ((4 * sqTier32) * eb)) + (dTier32 * (up (tierWidth32 * eb)))) + (32 * mb)) + dTier32)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling32 * eb)) + 2) : Q) < ((nb / dTier32) : Q) ∧
    (((4 * sqTier32) * eb) : Q) < ((nb / dTier32) : Q) ∧
    ((((degree32 * (((((nb / dTier32) + ((4 * sqTier32) * eb)) + (dTier32 * (up (tierWidth32 * eb)))) + (32 * mb)) + dTier32)) / ((3 * dTier32) * (up (1 * eb)))) + (((1 / ((3 * degree32) * b)) * (1 + (((up (tierWidth32 * eb)) + 1) / ((nb / dTier32) - 2)))) / ceiling31)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth32 * eb))) - (up (ceiling32 * eb))) - (up ((j + xi) * ((dTier32 * mb) / degree32)))) : Q) ≥ ((xi * ((dTier32 * mb) / degree32)) : Q) ∧
    ((15 * ((nb / dTier32) + (dTier32 * ((up (tierWidth32 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier32) + (3 * (up (tierWidth32 * eb)))) + (up (ceiling32 * eb)))) + (32 * dTier32)) : Q) ∧
    ((up (tierWidth32 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth32 * eb))) : Q) > ((up (ceiling32 * eb)) : Q) ∧
    ((up (ceiling31 * eb)) : Q) < ((up (ceiling32 * eb)) : Q) ∧
    (((4 * sqTier32) * eb) : Q) > (((2 * (up (tierWidth32 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling32 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier33 : Q := 28687668777753639283619726044860639725637639645193265579485921349208522374246189
theorem dTier33Bracket :
    ((((dTier33 - 2) ^ 3) * mb) : Q) < (((degree33 ^ 3) * nb) : Q) ∧
    (((degree33 ^ 3) * nb) : Q) ≤ (((dTier33 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier33 / 2))) + 1) : Q) = (dTier33 : Q) := by decide +kernel

def sqTier33 : Q := 5356087077125766752410465783849014552212
theorem sqrtTier33 :
    ((sqTier33 ^ 2) : Q) ≤ (dTier33 : Q) ∧
    (dTier33 : Q) < (((sqTier33 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier33 :
    ((2 * (((((nb / dTier33) + ((4 * sqTier33) * eb)) + (dTier33 * (up (tierWidth33 * eb)))) + (32 * mb)) + dTier33)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling33 * eb)) + 2) : Q) < ((nb / dTier33) : Q) ∧
    (((4 * sqTier33) * eb) : Q) < ((nb / dTier33) : Q) ∧
    ((((degree33 * (((((nb / dTier33) + ((4 * sqTier33) * eb)) + (dTier33 * (up (tierWidth33 * eb)))) + (32 * mb)) + dTier33)) / ((3 * dTier33) * (up (1 * eb)))) + (((1 / ((3 * degree33) * b)) * (1 + (((up (tierWidth33 * eb)) + 1) / ((nb / dTier33) - 2)))) / ceiling32)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth33 * eb))) - (up (ceiling33 * eb))) - (up ((j + xi) * ((dTier33 * mb) / degree33)))) : Q) ≥ ((xi * ((dTier33 * mb) / degree33)) : Q) ∧
    ((15 * ((nb / dTier33) + (dTier33 * ((up (tierWidth33 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier33) + (3 * (up (tierWidth33 * eb)))) + (up (ceiling33 * eb)))) + (32 * dTier33)) : Q) ∧
    ((up (tierWidth33 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth33 * eb))) : Q) > ((up (ceiling33 * eb)) : Q) ∧
    ((up (ceiling32 * eb)) : Q) < ((up (ceiling33 * eb)) : Q) ∧
    (((4 * sqTier33) * eb) : Q) > (((2 * (up (tierWidth33 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling33 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier34 : Q := 28687668777745121285488813529519201312048482456925564868295402429169111676699763
theorem dTier34Bracket :
    ((((dTier34 - 2) ^ 3) * mb) : Q) < (((degree34 ^ 3) * nb) : Q) ∧
    (((degree34 ^ 3) * nb) : Q) ≤ (((dTier34 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier34 / 2))) + 1) : Q) = (dTier34 : Q) := by decide +kernel

def sqTier34 : Q := 5356087077124971582540348198401457976276
theorem sqrtTier34 :
    ((sqTier34 ^ 2) : Q) ≤ (dTier34 : Q) ∧
    (dTier34 : Q) < (((sqTier34 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier34 :
    ((2 * (((((nb / dTier34) + ((4 * sqTier34) * eb)) + (dTier34 * (up (tierWidth34 * eb)))) + (32 * mb)) + dTier34)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling34 * eb)) + 2) : Q) < ((nb / dTier34) : Q) ∧
    (((4 * sqTier34) * eb) : Q) < ((nb / dTier34) : Q) ∧
    ((((degree34 * (((((nb / dTier34) + ((4 * sqTier34) * eb)) + (dTier34 * (up (tierWidth34 * eb)))) + (32 * mb)) + dTier34)) / ((3 * dTier34) * (up (1 * eb)))) + (((1 / ((3 * degree34) * b)) * (1 + (((up (tierWidth34 * eb)) + 1) / ((nb / dTier34) - 2)))) / ceiling33)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth34 * eb))) - (up (ceiling34 * eb))) - (up ((j + xi) * ((dTier34 * mb) / degree34)))) : Q) ≥ ((xi * ((dTier34 * mb) / degree34)) : Q) ∧
    ((15 * ((nb / dTier34) + (dTier34 * ((up (tierWidth34 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier34) + (3 * (up (tierWidth34 * eb)))) + (up (ceiling34 * eb)))) + (32 * dTier34)) : Q) ∧
    ((up (tierWidth34 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth34 * eb))) : Q) > ((up (ceiling34 * eb)) : Q) ∧
    ((up (ceiling33 * eb)) : Q) < ((up (ceiling34 * eb)) : Q) ∧
    (((4 * sqTier34) * eb) : Q) > (((2 * (up (tierWidth34 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling34 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier35 : Q := 28687668777734005004163217916781779091200886864479946941800218737235785631167033
theorem dTier35Bracket :
    ((((dTier35 - 2) ^ 3) * mb) : Q) < (((degree35 ^ 3) * nb) : Q) ∧
    (((degree35 ^ 3) * nb) : Q) ≤ (((dTier35 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier35 / 2))) + 1) : Q) = (dTier35 : Q) := by decide +kernel

def sqTier35 : Q := 5356087077123933858436396208305599807893
theorem sqrtTier35 :
    ((sqTier35 ^ 2) : Q) ≤ (dTier35 : Q) ∧
    (dTier35 : Q) < (((sqTier35 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier35 :
    ((2 * (((((nb / dTier35) + ((4 * sqTier35) * eb)) + (dTier35 * (up (tierWidth35 * eb)))) + (32 * mb)) + dTier35)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling35 * eb)) + 2) : Q) < ((nb / dTier35) : Q) ∧
    (((4 * sqTier35) * eb) : Q) < ((nb / dTier35) : Q) ∧
    ((((degree35 * (((((nb / dTier35) + ((4 * sqTier35) * eb)) + (dTier35 * (up (tierWidth35 * eb)))) + (32 * mb)) + dTier35)) / ((3 * dTier35) * (up (1 * eb)))) + (((1 / ((3 * degree35) * b)) * (1 + (((up (tierWidth35 * eb)) + 1) / ((nb / dTier35) - 2)))) / ceiling34)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth35 * eb))) - (up (ceiling35 * eb))) - (up ((j + xi) * ((dTier35 * mb) / degree35)))) : Q) ≥ ((xi * ((dTier35 * mb) / degree35)) : Q) ∧
    ((15 * ((nb / dTier35) + (dTier35 * ((up (tierWidth35 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier35) + (3 * (up (tierWidth35 * eb)))) + (up (ceiling35 * eb)))) + (32 * dTier35)) : Q) ∧
    ((up (tierWidth35 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth35 * eb))) : Q) > ((up (ceiling35 * eb)) : Q) ∧
    ((up (ceiling34 * eb)) : Q) < ((up (ceiling35 * eb)) : Q) ∧
    (((4 * sqTier35) * eb) : Q) > (((2 * (up (tierWidth35 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling35 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier36 : Q := 28687668777719497873660195531330173803152674989787505255515030128559799107440787
theorem dTier36Bracket :
    ((((dTier36 - 2) ^ 3) * mb) : Q) < (((degree36 ^ 3) * nb) : Q) ∧
    (((degree36 ^ 3) * nb) : Q) ≤ (((dTier36 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier36 / 2))) + 1) : Q) = (dTier36 : Q) := by decide +kernel

def sqTier36 : Q := 5356087077122579592692194180209142030933
theorem sqrtTier36 :
    ((sqTier36 ^ 2) : Q) ≤ (dTier36 : Q) ∧
    (dTier36 : Q) < (((sqTier36 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier36 :
    ((2 * (((((nb / dTier36) + ((4 * sqTier36) * eb)) + (dTier36 * (up (tierWidth36 * eb)))) + (32 * mb)) + dTier36)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling36 * eb)) + 2) : Q) < ((nb / dTier36) : Q) ∧
    (((4 * sqTier36) * eb) : Q) < ((nb / dTier36) : Q) ∧
    ((((degree36 * (((((nb / dTier36) + ((4 * sqTier36) * eb)) + (dTier36 * (up (tierWidth36 * eb)))) + (32 * mb)) + dTier36)) / ((3 * dTier36) * (up (1 * eb)))) + (((1 / ((3 * degree36) * b)) * (1 + (((up (tierWidth36 * eb)) + 1) / ((nb / dTier36) - 2)))) / ceiling35)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth36 * eb))) - (up (ceiling36 * eb))) - (up ((j + xi) * ((dTier36 * mb) / degree36)))) : Q) ≥ ((xi * ((dTier36 * mb) / degree36)) : Q) ∧
    ((15 * ((nb / dTier36) + (dTier36 * ((up (tierWidth36 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier36) + (3 * (up (tierWidth36 * eb)))) + (up (ceiling36 * eb)))) + (32 * dTier36)) : Q) ∧
    ((up (tierWidth36 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth36 * eb))) : Q) > ((up (ceiling36 * eb)) : Q) ∧
    ((up (ceiling35 * eb)) : Q) < ((up (ceiling36 * eb)) : Q) ∧
    (((4 * sqTier36) * eb) : Q) > (((2 * (up (tierWidth36 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling36 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier37 : Q := 28687668777700565568038635184656170448625771462305943916147404586016782594014057
theorem dTier37Bracket :
    ((((dTier37 - 2) ^ 3) * mb) : Q) < (((degree37 ^ 3) * nb) : Q) ∧
    (((degree37 ^ 3) * nb) : Q) ≤ (((dTier37 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier37 / 2))) + 1) : Q) = (dTier37 : Q) := by decide +kernel

def sqTier37 : Q := 5356087077120812229190727885353808026379
theorem sqrtTier37 :
    ((sqTier37 ^ 2) : Q) ≤ (dTier37 : Q) ∧
    (dTier37 : Q) < (((sqTier37 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier37 :
    ((2 * (((((nb / dTier37) + ((4 * sqTier37) * eb)) + (dTier37 * (up (tierWidth37 * eb)))) + (32 * mb)) + dTier37)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling37 * eb)) + 2) : Q) < ((nb / dTier37) : Q) ∧
    (((4 * sqTier37) * eb) : Q) < ((nb / dTier37) : Q) ∧
    ((((degree37 * (((((nb / dTier37) + ((4 * sqTier37) * eb)) + (dTier37 * (up (tierWidth37 * eb)))) + (32 * mb)) + dTier37)) / ((3 * dTier37) * (up (1 * eb)))) + (((1 / ((3 * degree37) * b)) * (1 + (((up (tierWidth37 * eb)) + 1) / ((nb / dTier37) - 2)))) / ceiling36)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth37 * eb))) - (up (ceiling37 * eb))) - (up ((j + xi) * ((dTier37 * mb) / degree37)))) : Q) ≥ ((xi * ((dTier37 * mb) / degree37)) : Q) ∧
    ((15 * ((nb / dTier37) + (dTier37 * ((up (tierWidth37 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier37) + (3 * (up (tierWidth37 * eb)))) + (up (ceiling37 * eb)))) + (32 * dTier37)) : Q) ∧
    ((up (tierWidth37 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth37 * eb))) : Q) > ((up (ceiling37 * eb)) : Q) ∧
    ((up (ceiling36 * eb)) : Q) < ((up (ceiling37 * eb)) : Q) ∧
    (((4 * sqTier37) * eb) : Q) > (((2 * (up (tierWidth37 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling37 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier38 : Q := 28687668777675858256274064150721065526148356787370741765515054780443613044533289
theorem dTier38Bracket :
    ((((dTier38 - 2) ^ 3) * mb) : Q) < (((degree38 ^ 3) * nb) : Q) ∧
    (((degree38 ^ 3) * nb) : Q) ≤ (((dTier38 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier38 / 2))) + 1) : Q) = (dTier38 : Q) := by decide +kernel

def sqTier38 : Q := 5356087077118505758869313891835731403850
theorem sqrtTier38 :
    ((sqTier38 ^ 2) : Q) ≤ (dTier38 : Q) ∧
    (dTier38 : Q) < (((sqTier38 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier38 :
    ((2 * (((((nb / dTier38) + ((4 * sqTier38) * eb)) + (dTier38 * (up (tierWidth38 * eb)))) + (32 * mb)) + dTier38)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling38 * eb)) + 2) : Q) < ((nb / dTier38) : Q) ∧
    (((4 * sqTier38) * eb) : Q) < ((nb / dTier38) : Q) ∧
    ((((degree38 * (((((nb / dTier38) + ((4 * sqTier38) * eb)) + (dTier38 * (up (tierWidth38 * eb)))) + (32 * mb)) + dTier38)) / ((3 * dTier38) * (up (1 * eb)))) + (((1 / ((3 * degree38) * b)) * (1 + (((up (tierWidth38 * eb)) + 1) / ((nb / dTier38) - 2)))) / ceiling37)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth38 * eb))) - (up (ceiling38 * eb))) - (up ((j + xi) * ((dTier38 * mb) / degree38)))) : Q) ≥ ((xi * ((dTier38 * mb) / degree38)) : Q) ∧
    ((15 * ((nb / dTier38) + (dTier38 * ((up (tierWidth38 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier38) + (3 * (up (tierWidth38 * eb)))) + (up (ceiling38 * eb)))) + (32 * dTier38)) : Q) ∧
    ((up (tierWidth38 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth38 * eb))) : Q) > ((up (ceiling38 * eb)) : Q) ∧
    ((up (ceiling37 * eb)) : Q) < ((up (ceiling38 * eb)) : Q) ∧
    (((4 * sqTier38) * eb) : Q) > (((2 * (up (tierWidth38 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling38 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier39 : Q := 28687668777643614362327252674337768567269360374687860038887639091812655795439949
theorem dTier39Bracket :
    ((((dTier39 - 2) ^ 3) * mb) : Q) < (((degree39 ^ 3) * nb) : Q) ∧
    (((degree39 ^ 3) * nb) : Q) ≤ (((dTier39 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier39 / 2))) + 1) : Q) = (dTier39 : Q) := by decide +kernel

def sqTier39 : Q := 5356087077115495735555412947350620779386
theorem sqrtTier39 :
    ((sqTier39 ^ 2) : Q) ≤ (dTier39 : Q) ∧
    (dTier39 : Q) < (((sqTier39 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier39 :
    ((2 * (((((nb / dTier39) + ((4 * sqTier39) * eb)) + (dTier39 * (up (tierWidth39 * eb)))) + (32 * mb)) + dTier39)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling39 * eb)) + 2) : Q) < ((nb / dTier39) : Q) ∧
    (((4 * sqTier39) * eb) : Q) < ((nb / dTier39) : Q) ∧
    ((((degree39 * (((((nb / dTier39) + ((4 * sqTier39) * eb)) + (dTier39 * (up (tierWidth39 * eb)))) + (32 * mb)) + dTier39)) / ((3 * dTier39) * (up (1 * eb)))) + (((1 / ((3 * degree39) * b)) * (1 + (((up (tierWidth39 * eb)) + 1) / ((nb / dTier39) - 2)))) / ceiling38)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth39 * eb))) - (up (ceiling39 * eb))) - (up ((j + xi) * ((dTier39 * mb) / degree39)))) : Q) ≥ ((xi * ((dTier39 * mb) / degree39)) : Q) ∧
    ((15 * ((nb / dTier39) + (dTier39 * ((up (tierWidth39 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier39) + (3 * (up (tierWidth39 * eb)))) + (up (ceiling39 * eb)))) + (32 * dTier39)) : Q) ∧
    ((up (tierWidth39 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth39 * eb))) : Q) > ((up (ceiling39 * eb)) : Q) ∧
    ((up (ceiling38 * eb)) : Q) < ((up (ceiling39 * eb)) : Q) ∧
    (((4 * sqTier39) * eb) : Q) > (((2 * (up (tierWidth39 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling39 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier40 : Q := 28687668777601534968714681064697852136413762654748800563646935150236195953317331
theorem dTier40Bracket :
    ((((dTier40 - 2) ^ 3) * mb) : Q) < (((degree40 ^ 3) * nb) : Q) ∧
    (((degree40 ^ 3) * nb) : Q) ≤ (((dTier40 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier40 / 2))) + 1) : Q) = (dTier40 : Q) := by decide +kernel

def sqTier40 : Q := 5356087077111567551322526206400373241854
theorem sqrtTier40 :
    ((sqTier40 ^ 2) : Q) ≤ (dTier40 : Q) ∧
    (dTier40 : Q) < (((sqTier40 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier40 :
    ((2 * (((((nb / dTier40) + ((4 * sqTier40) * eb)) + (dTier40 * (up (tierWidth40 * eb)))) + (32 * mb)) + dTier40)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling40 * eb)) + 2) : Q) < ((nb / dTier40) : Q) ∧
    (((4 * sqTier40) * eb) : Q) < ((nb / dTier40) : Q) ∧
    ((((degree40 * (((((nb / dTier40) + ((4 * sqTier40) * eb)) + (dTier40 * (up (tierWidth40 * eb)))) + (32 * mb)) + dTier40)) / ((3 * dTier40) * (up (1 * eb)))) + (((1 / ((3 * degree40) * b)) * (1 + (((up (tierWidth40 * eb)) + 1) / ((nb / dTier40) - 2)))) / ceiling39)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth40 * eb))) - (up (ceiling40 * eb))) - (up ((j + xi) * ((dTier40 * mb) / degree40)))) : Q) ≥ ((xi * ((dTier40 * mb) / degree40)) : Q) ∧
    ((15 * ((nb / dTier40) + (dTier40 * ((up (tierWidth40 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier40) + (3 * (up (tierWidth40 * eb)))) + (up (ceiling40 * eb)))) + (32 * dTier40)) : Q) ∧
    ((up (tierWidth40 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth40 * eb))) : Q) > ((up (ceiling40 * eb)) : Q) ∧
    ((up (ceiling39 * eb)) : Q) < ((up (ceiling40 * eb)) : Q) ∧
    (((4 * sqTier40) * eb) : Q) > (((2 * (up (tierWidth40 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling40 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier41 : Q := 28687668777546619908836516405961259444904040065077813660101040412514131800737263
theorem dTier41Bracket :
    ((((dTier41 - 2) ^ 3) * mb) : Q) < (((degree41 ^ 3) * nb) : Q) ∧
    (((degree41 ^ 3) * nb) : Q) ≤ (((dTier41 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier41 / 2))) + 1) : Q) = (dTier41 : Q) := by decide +kernel

def sqTier41 : Q := 5356087077106441135425288259428594320597
theorem sqrtTier41 :
    ((sqTier41 ^ 2) : Q) ≤ (dTier41 : Q) ∧
    (dTier41 : Q) < (((sqTier41 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier41 :
    ((2 * (((((nb / dTier41) + ((4 * sqTier41) * eb)) + (dTier41 * (up (tierWidth41 * eb)))) + (32 * mb)) + dTier41)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling41 * eb)) + 2) : Q) < ((nb / dTier41) : Q) ∧
    (((4 * sqTier41) * eb) : Q) < ((nb / dTier41) : Q) ∧
    ((((degree41 * (((((nb / dTier41) + ((4 * sqTier41) * eb)) + (dTier41 * (up (tierWidth41 * eb)))) + (32 * mb)) + dTier41)) / ((3 * dTier41) * (up (1 * eb)))) + (((1 / ((3 * degree41) * b)) * (1 + (((up (tierWidth41 * eb)) + 1) / ((nb / dTier41) - 2)))) / ceiling40)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth41 * eb))) - (up (ceiling41 * eb))) - (up ((j + xi) * ((dTier41 * mb) / degree41)))) : Q) ≥ ((xi * ((dTier41 * mb) / degree41)) : Q) ∧
    ((15 * ((nb / dTier41) + (dTier41 * ((up (tierWidth41 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier41) + (3 * (up (tierWidth41 * eb)))) + (up (ceiling41 * eb)))) + (32 * dTier41)) : Q) ∧
    ((up (tierWidth41 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth41 * eb))) : Q) > ((up (ceiling41 * eb)) : Q) ∧
    ((up (ceiling40 * eb)) : Q) < ((up (ceiling41 * eb)) : Q) ∧
    (((4 * sqTier41) * eb) : Q) > (((2 * (up (tierWidth41 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling41 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier42 : Q := 28687668777474953861811897823914501607063384583685548289244256172062469947201925
theorem dTier42Bracket :
    ((((dTier42 - 2) ^ 3) * mb) : Q) < (((degree42 ^ 3) * nb) : Q) ∧
    (((degree42 ^ 3) * nb) : Q) ≤ (((dTier42 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier42 / 2))) + 1) : Q) = (dTier42 : Q) := by decide +kernel

def sqTier42 : Q := 5356087077099750985882071719418580350274
theorem sqrtTier42 :
    ((sqTier42 ^ 2) : Q) ≤ (dTier42 : Q) ∧
    (dTier42 : Q) < (((sqTier42 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier42 :
    ((2 * (((((nb / dTier42) + ((4 * sqTier42) * eb)) + (dTier42 * (up (tierWidth42 * eb)))) + (32 * mb)) + dTier42)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling42 * eb)) + 2) : Q) < ((nb / dTier42) : Q) ∧
    (((4 * sqTier42) * eb) : Q) < ((nb / dTier42) : Q) ∧
    ((((degree42 * (((((nb / dTier42) + ((4 * sqTier42) * eb)) + (dTier42 * (up (tierWidth42 * eb)))) + (32 * mb)) + dTier42)) / ((3 * dTier42) * (up (1 * eb)))) + (((1 / ((3 * degree42) * b)) * (1 + (((up (tierWidth42 * eb)) + 1) / ((nb / dTier42) - 2)))) / ceiling41)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth42 * eb))) - (up (ceiling42 * eb))) - (up ((j + xi) * ((dTier42 * mb) / degree42)))) : Q) ≥ ((xi * ((dTier42 * mb) / degree42)) : Q) ∧
    ((15 * ((nb / dTier42) + (dTier42 * ((up (tierWidth42 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier42) + (3 * (up (tierWidth42 * eb)))) + (up (ceiling42 * eb)))) + (32 * dTier42)) : Q) ∧
    ((up (tierWidth42 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth42 * eb))) : Q) > ((up (ceiling42 * eb)) : Q) ∧
    ((up (ceiling41 * eb)) : Q) < ((up (ceiling42 * eb)) : Q) ∧
    (((4 * sqTier42) * eb) : Q) > (((2 * (up (tierWidth42 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling42 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier43 : Q := 28687668777381427198862003661827364417814010002847012222156299574358551659146385
theorem dTier43Bracket :
    ((((dTier43 - 2) ^ 3) * mb) : Q) < (((degree43 ^ 3) * nb) : Q) ∧
    (((degree43 ^ 3) * nb) : Q) ≤ (((dTier43 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier43 / 2))) + 1) : Q) = (dTier43 : Q) := by decide +kernel

def sqTier43 : Q := 5356087077091020110001631980693305598370
theorem sqrtTier43 :
    ((sqTier43 ^ 2) : Q) ≤ (dTier43 : Q) ∧
    (dTier43 : Q) < (((sqTier43 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier43 :
    ((2 * (((((nb / dTier43) + ((4 * sqTier43) * eb)) + (dTier43 * (up (tierWidth43 * eb)))) + (32 * mb)) + dTier43)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling43 * eb)) + 2) : Q) < ((nb / dTier43) : Q) ∧
    (((4 * sqTier43) * eb) : Q) < ((nb / dTier43) : Q) ∧
    ((((degree43 * (((((nb / dTier43) + ((4 * sqTier43) * eb)) + (dTier43 * (up (tierWidth43 * eb)))) + (32 * mb)) + dTier43)) / ((3 * dTier43) * (up (1 * eb)))) + (((1 / ((3 * degree43) * b)) * (1 + (((up (tierWidth43 * eb)) + 1) / ((nb / dTier43) - 2)))) / ceiling42)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth43 * eb))) - (up (ceiling43 * eb))) - (up ((j + xi) * ((dTier43 * mb) / degree43)))) : Q) ≥ ((xi * ((dTier43 * mb) / degree43)) : Q) ∧
    ((15 * ((nb / dTier43) + (dTier43 * ((up (tierWidth43 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier43) + (3 * (up (tierWidth43 * eb)))) + (up (ceiling43 * eb)))) + (32 * dTier43)) : Q) ∧
    ((up (tierWidth43 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth43 * eb))) : Q) > ((up (ceiling43 * eb)) : Q) ∧
    ((up (ceiling42 * eb)) : Q) < ((up (ceiling43 * eb)) : Q) ∧
    (((4 * sqTier43) * eb) : Q) > (((2 * (up (tierWidth43 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling43 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier44 : Q := 28687668777259371678212774008733538678882061938367975318600331358695251384842293
theorem dTier44Bracket :
    ((((dTier44 - 2) ^ 3) * mb) : Q) < (((degree44 ^ 3) * nb) : Q) ∧
    (((degree44 ^ 3) * nb) : Q) ≤ (((dTier44 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier44 / 2))) + 1) : Q) = (dTier44 : Q) := by decide +kernel

def sqTier44 : Q := 5356087077079626015871664076973887497104
theorem sqrtTier44 :
    ((sqTier44 ^ 2) : Q) ≤ (dTier44 : Q) ∧
    (dTier44 : Q) < (((sqTier44 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier44 :
    ((2 * (((((nb / dTier44) + ((4 * sqTier44) * eb)) + (dTier44 * (up (tierWidth44 * eb)))) + (32 * mb)) + dTier44)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling44 * eb)) + 2) : Q) < ((nb / dTier44) : Q) ∧
    (((4 * sqTier44) * eb) : Q) < ((nb / dTier44) : Q) ∧
    ((((degree44 * (((((nb / dTier44) + ((4 * sqTier44) * eb)) + (dTier44 * (up (tierWidth44 * eb)))) + (32 * mb)) + dTier44)) / ((3 * dTier44) * (up (1 * eb)))) + (((1 / ((3 * degree44) * b)) * (1 + (((up (tierWidth44 * eb)) + 1) / ((nb / dTier44) - 2)))) / ceiling43)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth44 * eb))) - (up (ceiling44 * eb))) - (up ((j + xi) * ((dTier44 * mb) / degree44)))) : Q) ≥ ((xi * ((dTier44 * mb) / degree44)) : Q) ∧
    ((15 * ((nb / dTier44) + (dTier44 * ((up (tierWidth44 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier44) + (3 * (up (tierWidth44 * eb)))) + (up (ceiling44 * eb)))) + (32 * dTier44)) : Q) ∧
    ((up (tierWidth44 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth44 * eb))) : Q) > ((up (ceiling44 * eb)) : Q) ∧
    ((up (ceiling43 * eb)) : Q) < ((up (ceiling44 * eb)) : Q) ∧
    (((4 * sqTier44) * eb) : Q) > (((2 * (up (tierWidth44 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling44 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier45 : Q := 28687668777100085014379215998017239515669309843028047918347728262803665585463743
theorem dTier45Bracket :
    ((((dTier45 - 2) ^ 3) * mb) : Q) < (((degree45 ^ 3) * nb) : Q) ∧
    (((degree45 ^ 3) * nb) : Q) ≤ (((dTier45 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier45 / 2))) + 1) : Q) = (dTier45 : Q) := by decide +kernel

def sqTier45 : Q := 5356087077064756330078520735719920894250
theorem sqrtTier45 :
    ((sqTier45 ^ 2) : Q) ≤ (dTier45 : Q) ∧
    (dTier45 : Q) < (((sqTier45 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier45 :
    ((2 * (((((nb / dTier45) + ((4 * sqTier45) * eb)) + (dTier45 * (up (tierWidth45 * eb)))) + (32 * mb)) + dTier45)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling45 * eb)) + 2) : Q) < ((nb / dTier45) : Q) ∧
    (((4 * sqTier45) * eb) : Q) < ((nb / dTier45) : Q) ∧
    ((((degree45 * (((((nb / dTier45) + ((4 * sqTier45) * eb)) + (dTier45 * (up (tierWidth45 * eb)))) + (32 * mb)) + dTier45)) / ((3 * dTier45) * (up (1 * eb)))) + (((1 / ((3 * degree45) * b)) * (1 + (((up (tierWidth45 * eb)) + 1) / ((nb / dTier45) - 2)))) / ceiling44)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth45 * eb))) - (up (ceiling45 * eb))) - (up ((j + xi) * ((dTier45 * mb) / degree45)))) : Q) ≥ ((xi * ((dTier45 * mb) / degree45)) : Q) ∧
    ((15 * ((nb / dTier45) + (dTier45 * ((up (tierWidth45 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier45) + (3 * (up (tierWidth45 * eb)))) + (up (ceiling45 * eb)))) + (32 * dTier45)) : Q) ∧
    ((up (tierWidth45 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth45 * eb))) : Q) > ((up (ceiling45 * eb)) : Q) ∧
    ((up (ceiling44 * eb)) : Q) < ((up (ceiling45 * eb)) : Q) ∧
    (((4 * sqTier45) * eb) : Q) > (((2 * (up (tierWidth45 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling45 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier46 : Q := 28687668776892210424685394993949703947480824992509455388090325001971040700100629
theorem dTier46Bracket :
    ((((dTier46 - 2) ^ 3) * mb) : Q) < (((degree46 ^ 3) * nb) : Q) ∧
    (((degree46 ^ 3) * nb) : Q) ≤ (((dTier46 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier46 / 2))) + 1) : Q) = (dTier46 : Q) := by decide +kernel

def sqTier46 : Q := 5356087077045350877300845112070397697068
theorem sqrtTier46 :
    ((sqTier46 ^ 2) : Q) ≤ (dTier46 : Q) ∧
    (dTier46 : Q) < (((sqTier46 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier46 :
    ((2 * (((((nb / dTier46) + ((4 * sqTier46) * eb)) + (dTier46 * (up (tierWidth46 * eb)))) + (32 * mb)) + dTier46)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling46 * eb)) + 2) : Q) < ((nb / dTier46) : Q) ∧
    (((4 * sqTier46) * eb) : Q) < ((nb / dTier46) : Q) ∧
    ((((degree46 * (((((nb / dTier46) + ((4 * sqTier46) * eb)) + (dTier46 * (up (tierWidth46 * eb)))) + (32 * mb)) + dTier46)) / ((3 * dTier46) * (up (1 * eb)))) + (((1 / ((3 * degree46) * b)) * (1 + (((up (tierWidth46 * eb)) + 1) / ((nb / dTier46) - 2)))) / ceiling45)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth46 * eb))) - (up (ceiling46 * eb))) - (up ((j + xi) * ((dTier46 * mb) / degree46)))) : Q) ≥ ((xi * ((dTier46 * mb) / degree46)) : Q) ∧
    ((15 * ((nb / dTier46) + (dTier46 * ((up (tierWidth46 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier46) + (3 * (up (tierWidth46 * eb)))) + (up (ceiling46 * eb)))) + (32 * dTier46)) : Q) ∧
    ((up (tierWidth46 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth46 * eb))) : Q) > ((up (ceiling46 * eb)) : Q) ∧
    ((up (ceiling45 * eb)) : Q) < ((up (ceiling46 * eb)) : Q) ∧
    (((4 * sqTier46) * eb) : Q) > (((2 * (up (tierWidth46 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling46 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier47 : Q := 28687668776620926916075804701160308772455796415577754664674471962413684300213631
theorem dTier47Bracket :
    ((((dTier47 - 2) ^ 3) * mb) : Q) < (((degree47 ^ 3) * nb) : Q) ∧
    (((degree47 ^ 3) * nb) : Q) ≤ (((dTier47 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier47 / 2))) + 1) : Q) = (dTier47 : Q) := by decide +kernel

def sqTier47 : Q := 5356087077020026092181791059480214942317
theorem sqrtTier47 :
    ((sqTier47 ^ 2) : Q) ≤ (dTier47 : Q) ∧
    (dTier47 : Q) < (((sqTier47 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier47 :
    ((2 * (((((nb / dTier47) + ((4 * sqTier47) * eb)) + (dTier47 * (up (tierWidth47 * eb)))) + (32 * mb)) + dTier47)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling47 * eb)) + 2) : Q) < ((nb / dTier47) : Q) ∧
    (((4 * sqTier47) * eb) : Q) < ((nb / dTier47) : Q) ∧
    ((((degree47 * (((((nb / dTier47) + ((4 * sqTier47) * eb)) + (dTier47 * (up (tierWidth47 * eb)))) + (32 * mb)) + dTier47)) / ((3 * dTier47) * (up (1 * eb)))) + (((1 / ((3 * degree47) * b)) * (1 + (((up (tierWidth47 * eb)) + 1) / ((nb / dTier47) - 2)))) / ceiling46)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth47 * eb))) - (up (ceiling47 * eb))) - (up ((j + xi) * ((dTier47 * mb) / degree47)))) : Q) ≥ ((xi * ((dTier47 * mb) / degree47)) : Q) ∧
    ((15 * ((nb / dTier47) + (dTier47 * ((up (tierWidth47 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier47) + (3 * (up (tierWidth47 * eb)))) + (up (ceiling47 * eb)))) + (32 * dTier47)) : Q) ∧
    ((up (tierWidth47 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth47 * eb))) : Q) > ((up (ceiling47 * eb)) : Q) ∧
    ((up (ceiling46 * eb)) : Q) < ((up (ceiling47 * eb)) : Q) ∧
    (((4 * sqTier47) * eb) : Q) > (((2 * (up (tierWidth47 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling47 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier48 : Q := 28687668776266892581480371836837239379902050980095124830131132164597152027245809
theorem dTier48Bracket :
    ((((dTier48 - 2) ^ 3) * mb) : Q) < (((degree48 ^ 3) * nb) : Q) ∧
    (((degree48 ^ 3) * nb) : Q) ≤ (((dTier48 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier48 / 2))) + 1) : Q) = (dTier48 : Q) := by decide +kernel

def sqTier48 : Q := 5356087076986976374215527174298837990538
theorem sqrtTier48 :
    ((sqTier48 ^ 2) : Q) ≤ (dTier48 : Q) ∧
    (dTier48 : Q) < (((sqTier48 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier48 :
    ((2 * (((((nb / dTier48) + ((4 * sqTier48) * eb)) + (dTier48 * (up (tierWidth48 * eb)))) + (32 * mb)) + dTier48)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling48 * eb)) + 2) : Q) < ((nb / dTier48) : Q) ∧
    (((4 * sqTier48) * eb) : Q) < ((nb / dTier48) : Q) ∧
    ((((degree48 * (((((nb / dTier48) + ((4 * sqTier48) * eb)) + (dTier48 * (up (tierWidth48 * eb)))) + (32 * mb)) + dTier48)) / ((3 * dTier48) * (up (1 * eb)))) + (((1 / ((3 * degree48) * b)) * (1 + (((up (tierWidth48 * eb)) + 1) / ((nb / dTier48) - 2)))) / ceiling47)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth48 * eb))) - (up (ceiling48 * eb))) - (up ((j + xi) * ((dTier48 * mb) / degree48)))) : Q) ≥ ((xi * ((dTier48 * mb) / degree48)) : Q) ∧
    ((15 * ((nb / dTier48) + (dTier48 * ((up (tierWidth48 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier48) + (3 * (up (tierWidth48 * eb)))) + (up (ceiling48 * eb)))) + (32 * dTier48)) : Q) ∧
    ((up (tierWidth48 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth48 * eb))) : Q) > ((up (ceiling48 * eb)) : Q) ∧
    ((up (ceiling47 * eb)) : Q) < ((up (ceiling48 * eb)) : Q) ∧
    (((4 * sqTier48) * eb) : Q) > (((2 * (up (tierWidth48 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling48 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier49 : Q := 28687668775804865565129695385201765166859315458858242819194838045593463024948675
theorem dTier49Bracket :
    ((((dTier49 - 2) ^ 3) * mb) : Q) < (((degree49 ^ 3) * nb) : Q) ∧
    (((degree49 ^ 3) * nb) : Q) ≤ (((dTier49 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier49 / 2))) + 1) : Q) = (dTier49 : Q) := by decide +kernel

def sqTier49 : Q := 5356087076943845352472276660184216262122
theorem sqrtTier49 :
    ((sqTier49 ^ 2) : Q) ≤ (dTier49 : Q) ∧
    (dTier49 : Q) < (((sqTier49 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier49 :
    ((2 * (((((nb / dTier49) + ((4 * sqTier49) * eb)) + (dTier49 * (up (tierWidth49 * eb)))) + (32 * mb)) + dTier49)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling49 * eb)) + 2) : Q) < ((nb / dTier49) : Q) ∧
    (((4 * sqTier49) * eb) : Q) < ((nb / dTier49) : Q) ∧
    ((((degree49 * (((((nb / dTier49) + ((4 * sqTier49) * eb)) + (dTier49 * (up (tierWidth49 * eb)))) + (32 * mb)) + dTier49)) / ((3 * dTier49) * (up (1 * eb)))) + (((1 / ((3 * degree49) * b)) * (1 + (((up (tierWidth49 * eb)) + 1) / ((nb / dTier49) - 2)))) / ceiling48)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth49 * eb))) - (up (ceiling49 * eb))) - (up ((j + xi) * ((dTier49 * mb) / degree49)))) : Q) ≥ ((xi * ((dTier49 * mb) / degree49)) : Q) ∧
    ((15 * ((nb / dTier49) + (dTier49 * ((up (tierWidth49 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier49) + (3 * (up (tierWidth49 * eb)))) + (up (ceiling49 * eb)))) + (32 * dTier49)) : Q) ∧
    ((up (tierWidth49 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth49 * eb))) : Q) > ((up (ceiling49 * eb)) : Q) ∧
    ((up (ceiling48 * eb)) : Q) < ((up (ceiling49 * eb)) : Q) ∧
    (((4 * sqTier49) * eb) : Q) > (((2 * (up (tierWidth49 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling49 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier50 : Q := 28687668775201904374735352694433249454652451394510069727142094455608031362894251
theorem dTier50Bracket :
    ((((dTier50 - 2) ^ 3) * mb) : Q) < (((degree50 ^ 3) * nb) : Q) ∧
    (((degree50 ^ 3) * nb) : Q) ≤ (((dTier50 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier50 / 2))) + 1) : Q) = (dTier50 : Q) := by decide +kernel

def sqTier50 : Q := 5356087076887557881625036682021123924981
theorem sqrtTier50 :
    ((sqTier50 ^ 2) : Q) ≤ (dTier50 : Q) ∧
    (dTier50 : Q) < (((sqTier50 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier50 :
    ((2 * (((((nb / dTier50) + ((4 * sqTier50) * eb)) + (dTier50 * (up (tierWidth50 * eb)))) + (32 * mb)) + dTier50)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling50 * eb)) + 2) : Q) < ((nb / dTier50) : Q) ∧
    (((4 * sqTier50) * eb) : Q) < ((nb / dTier50) : Q) ∧
    ((((degree50 * (((((nb / dTier50) + ((4 * sqTier50) * eb)) + (dTier50 * (up (tierWidth50 * eb)))) + (32 * mb)) + dTier50)) / ((3 * dTier50) * (up (1 * eb)))) + (((1 / ((3 * degree50) * b)) * (1 + (((up (tierWidth50 * eb)) + 1) / ((nb / dTier50) - 2)))) / ceiling49)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth50 * eb))) - (up (ceiling50 * eb))) - (up ((j + xi) * ((dTier50 * mb) / degree50)))) : Q) ≥ ((xi * ((dTier50 * mb) / degree50)) : Q) ∧
    ((15 * ((nb / dTier50) + (dTier50 * ((up (tierWidth50 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier50) + (3 * (up (tierWidth50 * eb)))) + (up (ceiling50 * eb)))) + (32 * dTier50)) : Q) ∧
    ((up (tierWidth50 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth50 * eb))) : Q) > ((up (ceiling50 * eb)) : Q) ∧
    ((up (ceiling49 * eb)) : Q) < ((up (ceiling50 * eb)) : Q) ∧
    (((4 * sqTier50) * eb) : Q) > (((2 * (up (tierWidth50 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling50 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier51 : Q := 28687668774415019226824240076104509004488831114046963781230007286288625446334843
theorem dTier51Bracket :
    ((((dTier51 - 2) ^ 3) * mb) : Q) < (((degree51 ^ 3) * nb) : Q) ∧
    (((degree51 ^ 3) * nb) : Q) ≤ (((dTier51 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier51 / 2))) + 1) : Q) = (dTier51 : Q) := by decide +kernel

def sqTier51 : Q := 5356087076814100790970923339246046453607
theorem sqrtTier51 :
    ((sqTier51 ^ 2) : Q) ≤ (dTier51 : Q) ∧
    (dTier51 : Q) < (((sqTier51 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier51 :
    ((2 * (((((nb / dTier51) + ((4 * sqTier51) * eb)) + (dTier51 * (up (tierWidth51 * eb)))) + (32 * mb)) + dTier51)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling51 * eb)) + 2) : Q) < ((nb / dTier51) : Q) ∧
    (((4 * sqTier51) * eb) : Q) < ((nb / dTier51) : Q) ∧
    ((((degree51 * (((((nb / dTier51) + ((4 * sqTier51) * eb)) + (dTier51 * (up (tierWidth51 * eb)))) + (32 * mb)) + dTier51)) / ((3 * dTier51) * (up (1 * eb)))) + (((1 / ((3 * degree51) * b)) * (1 + (((up (tierWidth51 * eb)) + 1) / ((nb / dTier51) - 2)))) / ceiling50)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth51 * eb))) - (up (ceiling51 * eb))) - (up ((j + xi) * ((dTier51 * mb) / degree51)))) : Q) ≥ ((xi * ((dTier51 * mb) / degree51)) : Q) ∧
    ((15 * ((nb / dTier51) + (dTier51 * ((up (tierWidth51 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier51) + (3 * (up (tierWidth51 * eb)))) + (up (ceiling51 * eb)))) + (32 * dTier51)) : Q) ∧
    ((up (tierWidth51 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth51 * eb))) : Q) > ((up (ceiling51 * eb)) : Q) ∧
    ((up (ceiling50 * eb)) : Q) < ((up (ceiling51 * eb)) : Q) ∧
    (((4 * sqTier51) * eb) : Q) > (((2 * (up (tierWidth51 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling51 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier52 : Q := 28687668773388106971410522321229895857324662737061971522741561653510618496619137
theorem dTier52Bracket :
    ((((dTier52 - 2) ^ 3) * mb) : Q) < (((degree52 ^ 3) * nb) : Q) ∧
    (((degree52 ^ 3) * nb) : Q) ≤ (((dTier52 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier52 / 2))) + 1) : Q) = (dTier52 : Q) := by decide +kernel

def sqTier52 : Q := 5356087076718236754343485423755275746902
theorem sqrtTier52 :
    ((sqTier52 ^ 2) : Q) ≤ (dTier52 : Q) ∧
    (dTier52 : Q) < (((sqTier52 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier52 :
    ((2 * (((((nb / dTier52) + ((4 * sqTier52) * eb)) + (dTier52 * (up (tierWidth52 * eb)))) + (32 * mb)) + dTier52)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling52 * eb)) + 2) : Q) < ((nb / dTier52) : Q) ∧
    (((4 * sqTier52) * eb) : Q) < ((nb / dTier52) : Q) ∧
    ((((degree52 * (((((nb / dTier52) + ((4 * sqTier52) * eb)) + (dTier52 * (up (tierWidth52 * eb)))) + (32 * mb)) + dTier52)) / ((3 * dTier52) * (up (1 * eb)))) + (((1 / ((3 * degree52) * b)) * (1 + (((up (tierWidth52 * eb)) + 1) / ((nb / dTier52) - 2)))) / ceiling51)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth52 * eb))) - (up (ceiling52 * eb))) - (up ((j + xi) * ((dTier52 * mb) / degree52)))) : Q) ≥ ((xi * ((dTier52 * mb) / degree52)) : Q) ∧
    ((15 * ((nb / dTier52) + (dTier52 * ((up (tierWidth52 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier52) + (3 * (up (tierWidth52 * eb)))) + (up (ceiling52 * eb)))) + (32 * dTier52)) : Q) ∧
    ((up (tierWidth52 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth52 * eb))) : Q) > ((up (ceiling52 * eb)) : Q) ∧
    ((up (ceiling51 * eb)) : Q) < ((up (ceiling52 * eb)) : Q) ∧
    (((4 * sqTier52) * eb) : Q) > (((2 * (up (tierWidth52 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling52 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier53 : Q := 28687668772047951063002576289740236925856401897684988029233362292439736990650991
theorem dTier53Bracket :
    ((((dTier53 - 2) ^ 3) * mb) : Q) < (((degree53 ^ 3) * nb) : Q) ∧
    (((degree53 ^ 3) * nb) : Q) ≤ (((dTier53 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier53 / 2))) + 1) : Q) = (dTier53 : Q) := by decide +kernel

def sqTier53 : Q := 5356087076593130880481859071288094526830
theorem sqrtTier53 :
    ((sqTier53 ^ 2) : Q) ≤ (dTier53 : Q) ∧
    (dTier53 : Q) < (((sqTier53 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier53 :
    ((2 * (((((nb / dTier53) + ((4 * sqTier53) * eb)) + (dTier53 * (up (tierWidth53 * eb)))) + (32 * mb)) + dTier53)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling53 * eb)) + 2) : Q) < ((nb / dTier53) : Q) ∧
    (((4 * sqTier53) * eb) : Q) < ((nb / dTier53) : Q) ∧
    ((((degree53 * (((((nb / dTier53) + ((4 * sqTier53) * eb)) + (dTier53 * (up (tierWidth53 * eb)))) + (32 * mb)) + dTier53)) / ((3 * dTier53) * (up (1 * eb)))) + (((1 / ((3 * degree53) * b)) * (1 + (((up (tierWidth53 * eb)) + 1) / ((nb / dTier53) - 2)))) / ceiling52)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth53 * eb))) - (up (ceiling53 * eb))) - (up ((j + xi) * ((dTier53 * mb) / degree53)))) : Q) ≥ ((xi * ((dTier53 * mb) / degree53)) : Q) ∧
    ((15 * ((nb / dTier53) + (dTier53 * ((up (tierWidth53 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier53) + (3 * (up (tierWidth53 * eb)))) + (up (ceiling53 * eb)))) + (32 * dTier53)) : Q) ∧
    ((up (tierWidth53 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth53 * eb))) : Q) > ((up (ceiling53 * eb)) : Q) ∧
    ((up (ceiling52 * eb)) : Q) < ((up (ceiling53 * eb)) : Q) ∧
    (((4 * sqTier53) * eb) : Q) > (((2 * (up (tierWidth53 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling53 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier54 : Q := 28687668770299001384844771791730889199130464181367646878414881324362140028512557
theorem dTier54Bracket :
    ((((dTier54 - 2) ^ 3) * mb) : Q) < (((degree54 ^ 3) * nb) : Q) ∧
    (((degree54 ^ 3) * nb) : Q) ≤ (((dTier54 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier54 / 2))) + 1) : Q) = (dTier54 : Q) := by decide +kernel

def sqTier54 : Q := 5356087076429863400587103267677213243386
theorem sqrtTier54 :
    ((sqTier54 ^ 2) : Q) ≤ (dTier54 : Q) ∧
    (dTier54 : Q) < (((sqTier54 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier54 :
    ((2 * (((((nb / dTier54) + ((4 * sqTier54) * eb)) + (dTier54 * (up (tierWidth54 * eb)))) + (32 * mb)) + dTier54)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling54 * eb)) + 2) : Q) < ((nb / dTier54) : Q) ∧
    (((4 * sqTier54) * eb) : Q) < ((nb / dTier54) : Q) ∧
    ((((degree54 * (((((nb / dTier54) + ((4 * sqTier54) * eb)) + (dTier54 * (up (tierWidth54 * eb)))) + (32 * mb)) + dTier54)) / ((3 * dTier54) * (up (1 * eb)))) + (((1 / ((3 * degree54) * b)) * (1 + (((up (tierWidth54 * eb)) + 1) / ((nb / dTier54) - 2)))) / ceiling53)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth54 * eb))) - (up (ceiling54 * eb))) - (up ((j + xi) * ((dTier54 * mb) / degree54)))) : Q) ≥ ((xi * ((dTier54 * mb) / degree54)) : Q) ∧
    ((15 * ((nb / dTier54) + (dTier54 * ((up (tierWidth54 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier54) + (3 * (up (tierWidth54 * eb)))) + (up (ceiling54 * eb)))) + (32 * dTier54)) : Q) ∧
    ((up (tierWidth54 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth54 * eb))) : Q) > ((up (ceiling54 * eb)) : Q) ∧
    ((up (ceiling53 * eb)) : Q) < ((up (ceiling54 * eb)) : Q) ∧
    (((4 * sqTier54) * eb) : Q) > (((2 * (up (tierWidth54 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling54 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier55 : Q := 28687668768016561739571158266603869209052868050234010195658699048522891535856339
theorem dTier55Bracket :
    ((((dTier55 - 2) ^ 3) * mb) : Q) < (((degree55 ^ 3) * nb) : Q) ∧
    (((degree55 ^ 3) * nb) : Q) ≤ (((dTier55 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier55 / 2))) + 1) : Q) = (dTier55 : Q) := by decide +kernel

def sqTier55 : Q := 5356087076216793708781384154109734418380
theorem sqrtTier55 :
    ((sqTier55 ^ 2) : Q) ≤ (dTier55 : Q) ∧
    (dTier55 : Q) < (((sqTier55 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier55 :
    ((2 * (((((nb / dTier55) + ((4 * sqTier55) * eb)) + (dTier55 * (up (tierWidth55 * eb)))) + (32 * mb)) + dTier55)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling55 * eb)) + 2) : Q) < ((nb / dTier55) : Q) ∧
    (((4 * sqTier55) * eb) : Q) < ((nb / dTier55) : Q) ∧
    ((((degree55 * (((((nb / dTier55) + ((4 * sqTier55) * eb)) + (dTier55 * (up (tierWidth55 * eb)))) + (32 * mb)) + dTier55)) / ((3 * dTier55) * (up (1 * eb)))) + (((1 / ((3 * degree55) * b)) * (1 + (((up (tierWidth55 * eb)) + 1) / ((nb / dTier55) - 2)))) / ceiling54)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth55 * eb))) - (up (ceiling55 * eb))) - (up ((j + xi) * ((dTier55 * mb) / degree55)))) : Q) ≥ ((xi * ((dTier55 * mb) / degree55)) : Q) ∧
    ((15 * ((nb / dTier55) + (dTier55 * ((up (tierWidth55 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier55) + (3 * (up (tierWidth55 * eb)))) + (up (ceiling55 * eb)))) + (32 * dTier55)) : Q) ∧
    ((up (tierWidth55 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth55 * eb))) : Q) > ((up (ceiling55 * eb)) : Q) ∧
    ((up (ceiling54 * eb)) : Q) < ((up (ceiling55 * eb)) : Q) ∧
    (((4 * sqTier55) * eb) : Q) > (((2 * (up (tierWidth55 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling55 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier56 : Q := 28687668765037899289645601076810602273511316474843134011782790933140366223935983
theorem dTier56Bracket :
    ((((dTier56 - 2) ^ 3) * mb) : Q) < (((degree56 ^ 3) * nb) : Q) ∧
    (((degree56 ^ 3) * nb) : Q) ≤ (((dTier56 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier56 / 2))) + 1) : Q) = (dTier56 : Q) := by decide +kernel

def sqTier56 : Q := 5356087075938730412981979600149917680277
theorem sqrtTier56 :
    ((sqTier56 ^ 2) : Q) ≤ (dTier56 : Q) ∧
    (dTier56 : Q) < (((sqTier56 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier56 :
    ((2 * (((((nb / dTier56) + ((4 * sqTier56) * eb)) + (dTier56 * (up (tierWidth56 * eb)))) + (32 * mb)) + dTier56)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling56 * eb)) + 2) : Q) < ((nb / dTier56) : Q) ∧
    (((4 * sqTier56) * eb) : Q) < ((nb / dTier56) : Q) ∧
    ((((degree56 * (((((nb / dTier56) + ((4 * sqTier56) * eb)) + (dTier56 * (up (tierWidth56 * eb)))) + (32 * mb)) + dTier56)) / ((3 * dTier56) * (up (1 * eb)))) + (((1 / ((3 * degree56) * b)) * (1 + (((up (tierWidth56 * eb)) + 1) / ((nb / dTier56) - 2)))) / ceiling55)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth56 * eb))) - (up (ceiling56 * eb))) - (up ((j + xi) * ((dTier56 * mb) / degree56)))) : Q) ≥ ((xi * ((dTier56 * mb) / degree56)) : Q) ∧
    ((15 * ((nb / dTier56) + (dTier56 * ((up (tierWidth56 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier56) + (3 * (up (tierWidth56 * eb)))) + (up (ceiling56 * eb)))) + (32 * dTier56)) : Q) ∧
    ((up (tierWidth56 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth56 * eb))) : Q) > ((up (ceiling56 * eb)) : Q) ∧
    ((up (ceiling55 * eb)) : Q) < ((up (ceiling56 * eb)) : Q) ∧
    (((4 * sqTier56) * eb) : Q) > (((2 * (up (tierWidth56 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling56 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier57 : Q := 28687668761150642070665287541669528234134233717265146104281500517932733682193367
theorem dTier57Bracket :
    ((((dTier57 - 2) ^ 3) * mb) : Q) < (((degree57 ^ 3) * nb) : Q) ∧
    (((degree57 ^ 3) * nb) : Q) ≤ (((dTier57 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier57 / 2))) + 1) : Q) = (dTier57 : Q) := by decide +kernel

def sqTier57 : Q := 5356087075575848222681638009600873308983
theorem sqrtTier57 :
    ((sqTier57 ^ 2) : Q) ≤ (dTier57 : Q) ∧
    (dTier57 : Q) < (((sqTier57 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier57 :
    ((2 * (((((nb / dTier57) + ((4 * sqTier57) * eb)) + (dTier57 * (up (tierWidth57 * eb)))) + (32 * mb)) + dTier57)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling57 * eb)) + 2) : Q) < ((nb / dTier57) : Q) ∧
    (((4 * sqTier57) * eb) : Q) < ((nb / dTier57) : Q) ∧
    ((((degree57 * (((((nb / dTier57) + ((4 * sqTier57) * eb)) + (dTier57 * (up (tierWidth57 * eb)))) + (32 * mb)) + dTier57)) / ((3 * dTier57) * (up (1 * eb)))) + (((1 / ((3 * degree57) * b)) * (1 + (((up (tierWidth57 * eb)) + 1) / ((nb / dTier57) - 2)))) / ceiling56)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth57 * eb))) - (up (ceiling57 * eb))) - (up ((j + xi) * ((dTier57 * mb) / degree57)))) : Q) ≥ ((xi * ((dTier57 * mb) / degree57)) : Q) ∧
    ((15 * ((nb / dTier57) + (dTier57 * ((up (tierWidth57 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier57) + (3 * (up (tierWidth57 * eb)))) + (up (ceiling57 * eb)))) + (32 * dTier57)) : Q) ∧
    ((up (tierWidth57 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth57 * eb))) : Q) > ((up (ceiling57 * eb)) : Q) ∧
    ((up (ceiling56 * eb)) : Q) < ((up (ceiling57 * eb)) : Q) ∧
    (((4 * sqTier57) * eb) : Q) > (((2 * (up (tierWidth57 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling57 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier58 : Q := 28687668756077637346323536553027774029181069268731246639684764191200127149479757
theorem dTier58Bracket :
    ((((dTier58 - 2) ^ 3) * mb) : Q) < (((degree58 ^ 3) * nb) : Q) ∧
    (((degree58 ^ 3) * nb) : Q) ≤ (((dTier58 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier58 / 2))) + 1) : Q) = (dTier58 : Q) := by decide +kernel

def sqTier58 : Q := 5356087075102274450169676945540533832395
theorem sqrtTier58 :
    ((sqTier58 ^ 2) : Q) ≤ (dTier58 : Q) ∧
    (dTier58 : Q) < (((sqTier58 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier58 :
    ((2 * (((((nb / dTier58) + ((4 * sqTier58) * eb)) + (dTier58 * (up (tierWidth58 * eb)))) + (32 * mb)) + dTier58)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling58 * eb)) + 2) : Q) < ((nb / dTier58) : Q) ∧
    (((4 * sqTier58) * eb) : Q) < ((nb / dTier58) : Q) ∧
    ((((degree58 * (((((nb / dTier58) + ((4 * sqTier58) * eb)) + (dTier58 * (up (tierWidth58 * eb)))) + (32 * mb)) + dTier58)) / ((3 * dTier58) * (up (1 * eb)))) + (((1 / ((3 * degree58) * b)) * (1 + (((up (tierWidth58 * eb)) + 1) / ((nb / dTier58) - 2)))) / ceiling57)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth58 * eb))) - (up (ceiling58 * eb))) - (up ((j + xi) * ((dTier58 * mb) / degree58)))) : Q) ≥ ((xi * ((dTier58 * mb) / degree58)) : Q) ∧
    ((15 * ((nb / dTier58) + (dTier58 * ((up (tierWidth58 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier58) + (3 * (up (tierWidth58 * eb)))) + (up (ceiling58 * eb)))) + (32 * dTier58)) : Q) ∧
    ((up (tierWidth58 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth58 * eb))) : Q) > ((up (ceiling58 * eb)) : Q) ∧
    ((up (ceiling57 * eb)) : Q) < ((up (ceiling58 * eb)) : Q) ∧
    (((4 * sqTier58) * eb) : Q) > (((2 * (up (tierWidth58 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling58 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier59 : Q := 28687668749457191239851958123982907962005388998909964054380233471183009493869265
theorem dTier59Bracket :
    ((((dTier59 - 2) ^ 3) * mb) : Q) < (((degree59 ^ 3) * nb) : Q) ∧
    (((degree59 ^ 3) * nb) : Q) ≤ (((dTier59 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier59 / 2))) + 1) : Q) = (dTier59 : Q) := by decide +kernel

def sqTier59 : Q := 5356087074484244345914218938389967839622
theorem sqrtTier59 :
    ((sqTier59 ^ 2) : Q) ≤ (dTier59 : Q) ∧
    (dTier59 : Q) < (((sqTier59 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier59 :
    ((2 * (((((nb / dTier59) + ((4 * sqTier59) * eb)) + (dTier59 * (up (tierWidth59 * eb)))) + (32 * mb)) + dTier59)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling59 * eb)) + 2) : Q) < ((nb / dTier59) : Q) ∧
    (((4 * sqTier59) * eb) : Q) < ((nb / dTier59) : Q) ∧
    ((((degree59 * (((((nb / dTier59) + ((4 * sqTier59) * eb)) + (dTier59 * (up (tierWidth59 * eb)))) + (32 * mb)) + dTier59)) / ((3 * dTier59) * (up (1 * eb)))) + (((1 / ((3 * degree59) * b)) * (1 + (((up (tierWidth59 * eb)) + 1) / ((nb / dTier59) - 2)))) / ceiling58)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth59 * eb))) - (up (ceiling59 * eb))) - (up ((j + xi) * ((dTier59 * mb) / degree59)))) : Q) ≥ ((xi * ((dTier59 * mb) / degree59)) : Q) ∧
    ((15 * ((nb / dTier59) + (dTier59 * ((up (tierWidth59 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier59) + (3 * (up (tierWidth59 * eb)))) + (up (ceiling59 * eb)))) + (32 * dTier59)) : Q) ∧
    ((up (tierWidth59 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth59 * eb))) : Q) > ((up (ceiling59 * eb)) : Q) ∧
    ((up (ceiling58 * eb)) : Q) < ((up (ceiling59 * eb)) : Q) ∧
    (((4 * sqTier59) * eb) : Q) > (((2 * (up (tierWidth59 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling59 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier60 : Q := 28687668740817280772270684660189474379076286782930652461802089991650357237865657
theorem dTier60Bracket :
    ((((dTier60 - 2) ^ 3) * mb) : Q) < (((degree60 ^ 3) * nb) : Q) ∧
    (((degree60 ^ 3) * nb) : Q) ≤ (((dTier60 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier60 / 2))) + 1) : Q) = (dTier60 : Q) := by decide +kernel

def sqTier60 : Q := 5356087073677693747680734898738259814053
theorem sqrtTier60 :
    ((sqTier60 ^ 2) : Q) ≤ (dTier60 : Q) ∧
    (dTier60 : Q) < (((sqTier60 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier60 :
    ((2 * (((((nb / dTier60) + ((4 * sqTier60) * eb)) + (dTier60 * (up (tierWidth60 * eb)))) + (32 * mb)) + dTier60)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling60 * eb)) + 2) : Q) < ((nb / dTier60) : Q) ∧
    (((4 * sqTier60) * eb) : Q) < ((nb / dTier60) : Q) ∧
    ((((degree60 * (((((nb / dTier60) + ((4 * sqTier60) * eb)) + (dTier60 * (up (tierWidth60 * eb)))) + (32 * mb)) + dTier60)) / ((3 * dTier60) * (up (1 * eb)))) + (((1 / ((3 * degree60) * b)) * (1 + (((up (tierWidth60 * eb)) + 1) / ((nb / dTier60) - 2)))) / ceiling59)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth60 * eb))) - (up (ceiling60 * eb))) - (up ((j + xi) * ((dTier60 * mb) / degree60)))) : Q) ≥ ((xi * ((dTier60 * mb) / degree60)) : Q) ∧
    ((15 * ((nb / dTier60) + (dTier60 * ((up (tierWidth60 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier60) + (3 * (up (tierWidth60 * eb)))) + (up (ceiling60 * eb)))) + (32 * dTier60)) : Q) ∧
    ((up (tierWidth60 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth60 * eb))) : Q) > ((up (ceiling60 * eb)) : Q) ∧
    ((up (ceiling59 * eb)) : Q) < ((up (ceiling60 * eb)) : Q) ∧
    (((4 * sqTier60) * eb) : Q) > (((2 * (up (tierWidth60 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling60 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier61 : Q := 28687668729541899684141763796229101505060856165546170539311050428219264183627833
theorem dTier61Bracket :
    ((((dTier61 - 2) ^ 3) * mb) : Q) < (((degree61 ^ 3) * nb) : Q) ∧
    (((degree61 ^ 3) * nb) : Q) ≤ (((dTier61 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier61 / 2))) + 1) : Q) = (dTier61 : Q) := by decide +kernel

def sqTier61 : Q := 5356087072625117404714867938815283089960
theorem sqrtTier61 :
    ((sqTier61 ^ 2) : Q) ≤ (dTier61 : Q) ∧
    (dTier61 : Q) < (((sqTier61 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier61 :
    ((2 * (((((nb / dTier61) + ((4 * sqTier61) * eb)) + (dTier61 * (up (tierWidth61 * eb)))) + (32 * mb)) + dTier61)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling61 * eb)) + 2) : Q) < ((nb / dTier61) : Q) ∧
    (((4 * sqTier61) * eb) : Q) < ((nb / dTier61) : Q) ∧
    ((((degree61 * (((((nb / dTier61) + ((4 * sqTier61) * eb)) + (dTier61 * (up (tierWidth61 * eb)))) + (32 * mb)) + dTier61)) / ((3 * dTier61) * (up (1 * eb)))) + (((1 / ((3 * degree61) * b)) * (1 + (((up (tierWidth61 * eb)) + 1) / ((nb / dTier61) - 2)))) / ceiling60)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth61 * eb))) - (up (ceiling61 * eb))) - (up ((j + xi) * ((dTier61 * mb) / degree61)))) : Q) ≥ ((xi * ((dTier61 * mb) / degree61)) : Q) ∧
    ((15 * ((nb / dTier61) + (dTier61 * ((up (tierWidth61 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier61) + (3 * (up (tierWidth61 * eb)))) + (up (ceiling61 * eb)))) + (32 * dTier61)) : Q) ∧
    ((up (tierWidth61 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth61 * eb))) : Q) > ((up (ceiling61 * eb)) : Q) ∧
    ((up (ceiling60 * eb)) : Q) < ((up (ceiling61 * eb)) : Q) ∧
    (((4 * sqTier61) * eb) : Q) > (((2 * (up (tierWidth61 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling61 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier62 : Q := 28687668714827138574351593239892484315927706674153421866961616350463567586230993
theorem dTier62Bracket :
    ((((dTier62 - 2) ^ 3) * mb) : Q) < (((degree62 ^ 3) * nb) : Q) ∧
    (((degree62 ^ 3) * nb) : Q) ≤ (((dTier62 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier62 / 2))) + 1) : Q) = (dTier62 : Q) := by decide +kernel

def sqTier62 : Q := 5356087071251468982634128334418318568266
theorem sqrtTier62 :
    ((sqTier62 ^ 2) : Q) ≤ (dTier62 : Q) ∧
    (dTier62 : Q) < (((sqTier62 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier62 :
    ((2 * (((((nb / dTier62) + ((4 * sqTier62) * eb)) + (dTier62 * (up (tierWidth62 * eb)))) + (32 * mb)) + dTier62)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling62 * eb)) + 2) : Q) < ((nb / dTier62) : Q) ∧
    (((4 * sqTier62) * eb) : Q) < ((nb / dTier62) : Q) ∧
    ((((degree62 * (((((nb / dTier62) + ((4 * sqTier62) * eb)) + (dTier62 * (up (tierWidth62 * eb)))) + (32 * mb)) + dTier62)) / ((3 * dTier62) * (up (1 * eb)))) + (((1 / ((3 * degree62) * b)) * (1 + (((up (tierWidth62 * eb)) + 1) / ((nb / dTier62) - 2)))) / ceiling61)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth62 * eb))) - (up (ceiling62 * eb))) - (up ((j + xi) * ((dTier62 * mb) / degree62)))) : Q) ≥ ((xi * ((dTier62 * mb) / degree62)) : Q) ∧
    ((15 * ((nb / dTier62) + (dTier62 * ((up (tierWidth62 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier62) + (3 * (up (tierWidth62 * eb)))) + (up (ceiling62 * eb)))) + (32 * dTier62)) : Q) ∧
    ((up (tierWidth62 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth62 * eb))) : Q) > ((up (ceiling62 * eb)) : Q) ∧
    ((up (ceiling61 * eb)) : Q) < ((up (ceiling62 * eb)) : Q) ∧
    (((4 * sqTier62) * eb) : Q) > (((2 * (up (tierWidth62 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling62 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier63 : Q := 28687668695623867970015315178438433041038660374850859360445998825396434379244003
theorem dTier63Bracket :
    ((((dTier63 - 2) ^ 3) * mb) : Q) < (((degree63 ^ 3) * nb) : Q) ∧
    (((degree63 ^ 3) * nb) : Q) ≤ (((dTier63 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier63 / 2))) + 1) : Q) = (dTier63 : Q) := by decide +kernel

def sqTier63 : Q := 5356087069458810428722402101127419015647
theorem sqrtTier63 :
    ((sqTier63 ^ 2) : Q) ≤ (dTier63 : Q) ∧
    (dTier63 : Q) < (((sqTier63 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier63 :
    ((2 * (((((nb / dTier63) + ((4 * sqTier63) * eb)) + (dTier63 * (up (tierWidth63 * eb)))) + (32 * mb)) + dTier63)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling63 * eb)) + 2) : Q) < ((nb / dTier63) : Q) ∧
    (((4 * sqTier63) * eb) : Q) < ((nb / dTier63) : Q) ∧
    ((((degree63 * (((((nb / dTier63) + ((4 * sqTier63) * eb)) + (dTier63 * (up (tierWidth63 * eb)))) + (32 * mb)) + dTier63)) / ((3 * dTier63) * (up (1 * eb)))) + (((1 / ((3 * degree63) * b)) * (1 + (((up (tierWidth63 * eb)) + 1) / ((nb / dTier63) - 2)))) / ceiling62)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth63 * eb))) - (up (ceiling63 * eb))) - (up ((j + xi) * ((dTier63 * mb) / degree63)))) : Q) ≥ ((xi * ((dTier63 * mb) / degree63)) : Q) ∧
    ((15 * ((nb / dTier63) + (dTier63 * ((up (tierWidth63 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier63) + (3 * (up (tierWidth63 * eb)))) + (up (ceiling63 * eb)))) + (32 * dTier63)) : Q) ∧
    ((up (tierWidth63 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth63 * eb))) : Q) > ((up (ceiling63 * eb)) : Q) ∧
    ((up (ceiling62 * eb)) : Q) < ((up (ceiling63 * eb)) : Q) ∧
    (((4 * sqTier63) * eb) : Q) > (((2 * (up (tierWidth63 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling63 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier64 : Q := 28687668670562937761911149177500873820716537047649208180330015692331918867609385
theorem dTier64Bracket :
    ((((dTier64 - 2) ^ 3) * mb) : Q) < (((degree64 ^ 3) * nb) : Q) ∧
    (((degree64 ^ 3) * nb) : Q) ≤ (((dTier64 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier64 / 2))) + 1) : Q) = (dTier64 : Q) := by decide +kernel

def sqTier64 : Q := 5356087067119329209636325513939637727216
theorem sqrtTier64 :
    ((sqTier64 ^ 2) : Q) ≤ (dTier64 : Q) ∧
    (dTier64 : Q) < (((sqTier64 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier64 :
    ((2 * (((((nb / dTier64) + ((4 * sqTier64) * eb)) + (dTier64 * (up (tierWidth64 * eb)))) + (32 * mb)) + dTier64)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling64 * eb)) + 2) : Q) < ((nb / dTier64) : Q) ∧
    (((4 * sqTier64) * eb) : Q) < ((nb / dTier64) : Q) ∧
    ((((degree64 * (((((nb / dTier64) + ((4 * sqTier64) * eb)) + (dTier64 * (up (tierWidth64 * eb)))) + (32 * mb)) + dTier64)) / ((3 * dTier64) * (up (1 * eb)))) + (((1 / ((3 * degree64) * b)) * (1 + (((up (tierWidth64 * eb)) + 1) / ((nb / dTier64) - 2)))) / ceiling63)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth64 * eb))) - (up (ceiling64 * eb))) - (up ((j + xi) * ((dTier64 * mb) / degree64)))) : Q) ≥ ((xi * ((dTier64 * mb) / degree64)) : Q) ∧
    ((15 * ((nb / dTier64) + (dTier64 * ((up (tierWidth64 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier64) + (3 * (up (tierWidth64 * eb)))) + (up (ceiling64 * eb)))) + (32 * dTier64)) : Q) ∧
    ((up (tierWidth64 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth64 * eb))) : Q) > ((up (ceiling64 * eb)) : Q) ∧
    ((up (ceiling63 * eb)) : Q) < ((up (ceiling64 * eb)) : Q) ∧
    (((4 * sqTier64) * eb) : Q) > (((2 * (up (tierWidth64 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling64 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier65 : Q := 28687668637857559898132517422947978608118418790621139712120431651124919104076845
theorem dTier65Bracket :
    ((((dTier65 - 2) ^ 3) * mb) : Q) < (((degree65 ^ 3) * nb) : Q) ∧
    (((degree65 ^ 3) * nb) : Q) ≤ (((dTier65 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier65 / 2))) + 1) : Q) = (dTier65 : Q) := by decide +kernel

def sqTier65 : Q := 5356087064066225566691808689880580272764
theorem sqrtTier65 :
    ((sqTier65 ^ 2) : Q) ≤ (dTier65 : Q) ∧
    (dTier65 : Q) < (((sqTier65 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier65 :
    ((2 * (((((nb / dTier65) + ((4 * sqTier65) * eb)) + (dTier65 * (up (tierWidth65 * eb)))) + (32 * mb)) + dTier65)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling65 * eb)) + 2) : Q) < ((nb / dTier65) : Q) ∧
    (((4 * sqTier65) * eb) : Q) < ((nb / dTier65) : Q) ∧
    ((((degree65 * (((((nb / dTier65) + ((4 * sqTier65) * eb)) + (dTier65 * (up (tierWidth65 * eb)))) + (32 * mb)) + dTier65)) / ((3 * dTier65) * (up (1 * eb)))) + (((1 / ((3 * degree65) * b)) * (1 + (((up (tierWidth65 * eb)) + 1) / ((nb / dTier65) - 2)))) / ceiling64)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth65 * eb))) - (up (ceiling65 * eb))) - (up ((j + xi) * ((dTier65 * mb) / degree65)))) : Q) ≥ ((xi * ((dTier65 * mb) / degree65)) : Q) ∧
    ((15 * ((nb / dTier65) + (dTier65 * ((up (tierWidth65 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier65) + (3 * (up (tierWidth65 * eb)))) + (up (ceiling65 * eb)))) + (32 * dTier65)) : Q) ∧
    ((up (tierWidth65 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth65 * eb))) : Q) > ((up (ceiling65 * eb)) : Q) ∧
    ((up (ceiling64 * eb)) : Q) < ((up (ceiling65 * eb)) : Q) ∧
    (((4 * sqTier65) * eb) : Q) > (((2 * (up (tierWidth65 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling65 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier66 : Q := 28687668595175914449920971477648467434795316212824876574798692028534627823869835
theorem dTier66Bracket :
    ((((dTier66 - 2) ^ 3) * mb) : Q) < (((degree66 ^ 3) * nb) : Q) ∧
    (((degree66 ^ 3) * nb) : Q) ≤ (((dTier66 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier66 / 2))) + 1) : Q) = (dTier66 : Q) := by decide +kernel

def sqTier66 : Q := 5356087060081820071266193809178529521604
theorem sqrtTier66 :
    ((sqTier66 ^ 2) : Q) ≤ (dTier66 : Q) ∧
    (dTier66 : Q) < (((sqTier66 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier66 :
    ((2 * (((((nb / dTier66) + ((4 * sqTier66) * eb)) + (dTier66 * (up (tierWidth66 * eb)))) + (32 * mb)) + dTier66)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling66 * eb)) + 2) : Q) < ((nb / dTier66) : Q) ∧
    (((4 * sqTier66) * eb) : Q) < ((nb / dTier66) : Q) ∧
    ((((degree66 * (((((nb / dTier66) + ((4 * sqTier66) * eb)) + (dTier66 * (up (tierWidth66 * eb)))) + (32 * mb)) + dTier66)) / ((3 * dTier66) * (up (1 * eb)))) + (((1 / ((3 * degree66) * b)) * (1 + (((up (tierWidth66 * eb)) + 1) / ((nb / dTier66) - 2)))) / ceiling65)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth66 * eb))) - (up (ceiling66 * eb))) - (up ((j + xi) * ((dTier66 * mb) / degree66)))) : Q) ≥ ((xi * ((dTier66 * mb) / degree66)) : Q) ∧
    ((15 * ((nb / dTier66) + (dTier66 * ((up (tierWidth66 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier66) + (3 * (up (tierWidth66 * eb)))) + (up (ceiling66 * eb)))) + (32 * dTier66)) : Q) ∧
    ((up (tierWidth66 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth66 * eb))) : Q) > ((up (ceiling66 * eb)) : Q) ∧
    ((up (ceiling65 * eb)) : Q) < ((up (ceiling66 * eb)) : Q) ∧
    (((4 * sqTier66) * eb) : Q) > (((2 * (up (tierWidth66 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling66 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier67 : Q := 28687668539474896163364326771202169108738912396275294624840117823280748636632745
theorem dTier67Bracket :
    ((((dTier67 - 2) ^ 3) * mb) : Q) < (((degree67 ^ 3) * nb) : Q) ∧
    (((degree67 ^ 3) * nb) : Q) ≤ (((dTier67 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier67 / 2))) + 1) : Q) = (dTier67 : Q) := by decide +kernel

def sqTier67 : Q := 5356087054882033577061641942847519450815
theorem sqrtTier67 :
    ((sqTier67 ^ 2) : Q) ≤ (dTier67 : Q) ∧
    (dTier67 : Q) < (((sqTier67 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier67 :
    ((2 * (((((nb / dTier67) + ((4 * sqTier67) * eb)) + (dTier67 * (up (tierWidth67 * eb)))) + (32 * mb)) + dTier67)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling67 * eb)) + 2) : Q) < ((nb / dTier67) : Q) ∧
    (((4 * sqTier67) * eb) : Q) < ((nb / dTier67) : Q) ∧
    ((((degree67 * (((((nb / dTier67) + ((4 * sqTier67) * eb)) + (dTier67 * (up (tierWidth67 * eb)))) + (32 * mb)) + dTier67)) / ((3 * dTier67) * (up (1 * eb)))) + (((1 / ((3 * degree67) * b)) * (1 + (((up (tierWidth67 * eb)) + 1) / ((nb / dTier67) - 2)))) / ceiling66)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth67 * eb))) - (up (ceiling67 * eb))) - (up ((j + xi) * ((dTier67 * mb) / degree67)))) : Q) ≥ ((xi * ((dTier67 * mb) / degree67)) : Q) ∧
    ((15 * ((nb / dTier67) + (dTier67 * ((up (tierWidth67 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier67) + (3 * (up (tierWidth67 * eb)))) + (up (ceiling67 * eb)))) + (32 * dTier67)) : Q) ∧
    ((up (tierWidth67 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth67 * eb))) : Q) > ((up (ceiling67 * eb)) : Q) ∧
    ((up (ceiling66 * eb)) : Q) < ((up (ceiling67 * eb)) : Q) ∧
    (((4 * sqTier67) * eb) : Q) > (((2 * (up (tierWidth67 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling67 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier68 : Q := 28687668466783148025573732109750618458566484355337150291525102971393437647590201
theorem dTier68Bracket :
    ((((dTier68 - 2) ^ 3) * mb) : Q) < (((degree68 ^ 3) * nb) : Q) ∧
    (((degree68 ^ 3) * nb) : Q) ≤ (((dTier68 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier68 / 2))) + 1) : Q) = (dTier68 : Q) := by decide +kernel

def sqTier68 : Q := 5356087048096133026996734739296106332470
theorem sqrtTier68 :
    ((sqTier68 ^ 2) : Q) ≤ (dTier68 : Q) ∧
    (dTier68 : Q) < (((sqTier68 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier68 :
    ((2 * (((((nb / dTier68) + ((4 * sqTier68) * eb)) + (dTier68 * (up (tierWidth68 * eb)))) + (32 * mb)) + dTier68)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling68 * eb)) + 2) : Q) < ((nb / dTier68) : Q) ∧
    (((4 * sqTier68) * eb) : Q) < ((nb / dTier68) : Q) ∧
    ((((degree68 * (((((nb / dTier68) + ((4 * sqTier68) * eb)) + (dTier68 * (up (tierWidth68 * eb)))) + (32 * mb)) + dTier68)) / ((3 * dTier68) * (up (1 * eb)))) + (((1 / ((3 * degree68) * b)) * (1 + (((up (tierWidth68 * eb)) + 1) / ((nb / dTier68) - 2)))) / ceiling67)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth68 * eb))) - (up (ceiling68 * eb))) - (up ((j + xi) * ((dTier68 * mb) / degree68)))) : Q) ≥ ((xi * ((dTier68 * mb) / degree68)) : Q) ∧
    ((15 * ((nb / dTier68) + (dTier68 * ((up (tierWidth68 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier68) + (3 * (up (tierWidth68 * eb)))) + (up (ceiling68 * eb)))) + (32 * dTier68)) : Q) ∧
    ((up (tierWidth68 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth68 * eb))) : Q) > ((up (ceiling68 * eb)) : Q) ∧
    ((up (ceiling67 * eb)) : Q) < ((up (ceiling68 * eb)) : Q) ∧
    (((4 * sqTier68) * eb) : Q) > (((2 * (up (tierWidth68 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling68 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier69 : Q := 28687668371917912670863378923808999280786430368026064768675396206441844361860717
theorem dTier69Bracket :
    ((((dTier69 - 2) ^ 3) * mb) : Q) < (((degree69 ^ 3) * nb) : Q) ∧
    (((degree69 ^ 3) * nb) : Q) ≤ (((dTier69 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier69 / 2))) + 1) : Q) = (dTier69 : Q) := by decide +kernel

def sqTier69 : Q := 5356087039240299040237986253444611166284
theorem sqrtTier69 :
    ((sqTier69 ^ 2) : Q) ≤ (dTier69 : Q) ∧
    (dTier69 : Q) < (((sqTier69 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier69 :
    ((2 * (((((nb / dTier69) + ((4 * sqTier69) * eb)) + (dTier69 * (up (tierWidth69 * eb)))) + (32 * mb)) + dTier69)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling69 * eb)) + 2) : Q) < ((nb / dTier69) : Q) ∧
    (((4 * sqTier69) * eb) : Q) < ((nb / dTier69) : Q) ∧
    ((((degree69 * (((((nb / dTier69) + ((4 * sqTier69) * eb)) + (dTier69 * (up (tierWidth69 * eb)))) + (32 * mb)) + dTier69)) / ((3 * dTier69) * (up (1 * eb)))) + (((1 / ((3 * degree69) * b)) * (1 + (((up (tierWidth69 * eb)) + 1) / ((nb / dTier69) - 2)))) / ceiling68)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth69 * eb))) - (up (ceiling69 * eb))) - (up ((j + xi) * ((dTier69 * mb) / degree69)))) : Q) ≥ ((xi * ((dTier69 * mb) / degree69)) : Q) ∧
    ((15 * ((nb / dTier69) + (dTier69 * ((up (tierWidth69 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier69) + (3 * (up (tierWidth69 * eb)))) + (up (ceiling69 * eb)))) + (32 * dTier69)) : Q) ∧
    ((up (tierWidth69 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth69 * eb))) : Q) > ((up (ceiling69 * eb)) : Q) ∧
    ((up (ceiling68 * eb)) : Q) < ((up (ceiling69 * eb)) : Q) ∧
    (((4 * sqTier69) * eb) : Q) > (((2 * (up (tierWidth69 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling69 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier70 : Q := 28687668248115513845408355789193240931829132156436865828055569185285461631482359
theorem dTier70Bracket :
    ((((dTier70 - 2) ^ 3) * mb) : Q) < (((degree70 ^ 3) * nb) : Q) ∧
    (((degree70 ^ 3) * nb) : Q) ≤ (((dTier70 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier70 / 2))) + 1) : Q) = (dTier70 : Q) := by decide +kernel

def sqTier70 : Q := 5356087027683130714554546036134210509001
theorem sqrtTier70 :
    ((sqTier70 ^ 2) : Q) ≤ (dTier70 : Q) ∧
    (dTier70 : Q) < (((sqTier70 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier70 :
    ((2 * (((((nb / dTier70) + ((4 * sqTier70) * eb)) + (dTier70 * (up (tierWidth70 * eb)))) + (32 * mb)) + dTier70)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling70 * eb)) + 2) : Q) < ((nb / dTier70) : Q) ∧
    (((4 * sqTier70) * eb) : Q) < ((nb / dTier70) : Q) ∧
    ((((degree70 * (((((nb / dTier70) + ((4 * sqTier70) * eb)) + (dTier70 * (up (tierWidth70 * eb)))) + (32 * mb)) + dTier70)) / ((3 * dTier70) * (up (1 * eb)))) + (((1 / ((3 * degree70) * b)) * (1 + (((up (tierWidth70 * eb)) + 1) / ((nb / dTier70) - 2)))) / ceiling69)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth70 * eb))) - (up (ceiling70 * eb))) - (up ((j + xi) * ((dTier70 * mb) / degree70)))) : Q) ≥ ((xi * ((dTier70 * mb) / degree70)) : Q) ∧
    ((15 * ((nb / dTier70) + (dTier70 * ((up (tierWidth70 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier70) + (3 * (up (tierWidth70 * eb)))) + (up (ceiling70 * eb)))) + (32 * dTier70)) : Q) ∧
    ((up (tierWidth70 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth70 * eb))) : Q) > ((up (ceiling70 * eb)) : Q) ∧
    ((up (ceiling69 * eb)) : Q) < ((up (ceiling70 * eb)) : Q) ∧
    (((4 * sqTier70) * eb) : Q) > (((2 * (up (tierWidth70 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling70 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier71 : Q := 28687668086549122221264501714127843355684282238650271624145979934267499069591115
theorem dTier71Bracket :
    ((((dTier71 - 2) ^ 3) * mb) : Q) < (((degree71 ^ 3) * nb) : Q) ∧
    (((degree71 ^ 3) * nb) : Q) ≤ (((dTier71 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier71 / 2))) + 1) : Q) = (dTier71 : Q) := by decide +kernel

def sqTier71 : Q := 5356087012600628225651363582503982109083
theorem sqrtTier71 :
    ((sqTier71 ^ 2) : Q) ≤ (dTier71 : Q) ∧
    (dTier71 : Q) < (((sqTier71 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier71 :
    ((2 * (((((nb / dTier71) + ((4 * sqTier71) * eb)) + (dTier71 * (up (tierWidth71 * eb)))) + (32 * mb)) + dTier71)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling71 * eb)) + 2) : Q) < ((nb / dTier71) : Q) ∧
    (((4 * sqTier71) * eb) : Q) < ((nb / dTier71) : Q) ∧
    ((((degree71 * (((((nb / dTier71) + ((4 * sqTier71) * eb)) + (dTier71 * (up (tierWidth71 * eb)))) + (32 * mb)) + dTier71)) / ((3 * dTier71) * (up (1 * eb)))) + (((1 / ((3 * degree71) * b)) * (1 + (((up (tierWidth71 * eb)) + 1) / ((nb / dTier71) - 2)))) / ceiling70)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth71 * eb))) - (up (ceiling71 * eb))) - (up ((j + xi) * ((dTier71 * mb) / degree71)))) : Q) ≥ ((xi * ((dTier71 * mb) / degree71)) : Q) ∧
    ((15 * ((nb / dTier71) + (dTier71 * ((up (tierWidth71 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier71) + (3 * (up (tierWidth71 * eb)))) + (up (ceiling71 * eb)))) + (32 * dTier71)) : Q) ∧
    ((up (tierWidth71 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth71 * eb))) : Q) > ((up (ceiling71 * eb)) : Q) ∧
    ((up (ceiling70 * eb)) : Q) < ((up (ceiling71 * eb)) : Q) ∧
    (((4 * sqTier71) * eb) : Q) > (((2 * (up (tierWidth71 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling71 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier72 : Q := 28687667875699423572286181295910978142882926560444483188913335507750873419666017
theorem dTier72Bracket :
    ((((dTier72 - 2) ^ 3) * mb) : Q) < (((degree72 ^ 3) * nb) : Q) ∧
    (((degree72 ^ 3) * nb) : Q) ≤ (((dTier72 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier72 / 2))) + 1) : Q) = (dTier72 : Q) := by decide +kernel

def sqTier72 : Q := 5356086992917443604082941165310173293357
theorem sqrtTier72 :
    ((sqTier72 ^ 2) : Q) ≤ (dTier72 : Q) ∧
    (dTier72 : Q) < (((sqTier72 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier72 :
    ((2 * (((((nb / dTier72) + ((4 * sqTier72) * eb)) + (dTier72 * (up (tierWidth72 * eb)))) + (32 * mb)) + dTier72)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling72 * eb)) + 2) : Q) < ((nb / dTier72) : Q) ∧
    (((4 * sqTier72) * eb) : Q) < ((nb / dTier72) : Q) ∧
    ((((degree72 * (((((nb / dTier72) + ((4 * sqTier72) * eb)) + (dTier72 * (up (tierWidth72 * eb)))) + (32 * mb)) + dTier72)) / ((3 * dTier72) * (up (1 * eb)))) + (((1 / ((3 * degree72) * b)) * (1 + (((up (tierWidth72 * eb)) + 1) / ((nb / dTier72) - 2)))) / ceiling71)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth72 * eb))) - (up (ceiling72 * eb))) - (up ((j + xi) * ((dTier72 * mb) / degree72)))) : Q) ≥ ((xi * ((dTier72 * mb) / degree72)) : Q) ∧
    ((15 * ((nb / dTier72) + (dTier72 * ((up (tierWidth72 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier72) + (3 * (up (tierWidth72 * eb)))) + (up (ceiling72 * eb)))) + (32 * dTier72)) : Q) ∧
    ((up (tierWidth72 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth72 * eb))) : Q) > ((up (ceiling72 * eb)) : Q) ∧
    ((up (ceiling71 * eb)) : Q) < ((up (ceiling72 * eb)) : Q) ∧
    (((4 * sqTier72) * eb) : Q) > (((2 * (up (tierWidth72 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling72 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier73 : Q := 28687667600533319754376959291837618986581330449729184428654762585701012526547259
theorem dTier73Bracket :
    ((((dTier73 - 2) ^ 3) * mb) : Q) < (((degree73 ^ 3) * nb) : Q) ∧
    (((degree73 ^ 3) * nb) : Q) ≤ (((dTier73 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier73 / 2))) + 1) : Q) = (dTier73 : Q) := by decide +kernel

def sqTier73 : Q := 5356086967230211036575571922605454930532
theorem sqrtTier73 :
    ((sqTier73 ^ 2) : Q) ≤ (dTier73 : Q) ∧
    (dTier73 : Q) < (((sqTier73 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier73 :
    ((2 * (((((nb / dTier73) + ((4 * sqTier73) * eb)) + (dTier73 * (up (tierWidth73 * eb)))) + (32 * mb)) + dTier73)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling73 * eb)) + 2) : Q) < ((nb / dTier73) : Q) ∧
    (((4 * sqTier73) * eb) : Q) < ((nb / dTier73) : Q) ∧
    ((((degree73 * (((((nb / dTier73) + ((4 * sqTier73) * eb)) + (dTier73 * (up (tierWidth73 * eb)))) + (32 * mb)) + dTier73)) / ((3 * dTier73) * (up (1 * eb)))) + (((1 / ((3 * degree73) * b)) * (1 + (((up (tierWidth73 * eb)) + 1) / ((nb / dTier73) - 2)))) / ceiling72)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth73 * eb))) - (up (ceiling73 * eb))) - (up ((j + xi) * ((dTier73 * mb) / degree73)))) : Q) ≥ ((xi * ((dTier73 * mb) / degree73)) : Q) ∧
    ((15 * ((nb / dTier73) + (dTier73 * ((up (tierWidth73 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier73) + (3 * (up (tierWidth73 * eb)))) + (up (ceiling73 * eb)))) + (32 * dTier73)) : Q) ∧
    ((up (tierWidth73 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth73 * eb))) : Q) > ((up (ceiling73 * eb)) : Q) ∧
    ((up (ceiling72 * eb)) : Q) < ((up (ceiling73 * eb)) : Q) ∧
    (((4 * sqTier73) * eb) : Q) > (((2 * (up (tierWidth73 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling73 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier74 : Q := 28687667241432106377493250835445651105897943032004519727208177508230564550739285
theorem dTier74Bracket :
    ((((dTier74 - 2) ^ 3) * mb) : Q) < (((degree74 ^ 3) * nb) : Q) ∧
    (((degree74 ^ 3) * nb) : Q) ≤ (((dTier74 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier74 / 2))) + 1) : Q) = (dTier74 : Q) := by decide +kernel

def sqTier74 : Q := 5356086933707490373363653189144699951783
theorem sqrtTier74 :
    ((sqTier74 ^ 2) : Q) ≤ (dTier74 : Q) ∧
    (dTier74 : Q) < (((sqTier74 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier74 :
    ((2 * (((((nb / dTier74) + ((4 * sqTier74) * eb)) + (dTier74 * (up (tierWidth74 * eb)))) + (32 * mb)) + dTier74)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling74 * eb)) + 2) : Q) < ((nb / dTier74) : Q) ∧
    (((4 * sqTier74) * eb) : Q) < ((nb / dTier74) : Q) ∧
    ((((degree74 * (((((nb / dTier74) + ((4 * sqTier74) * eb)) + (dTier74 * (up (tierWidth74 * eb)))) + (32 * mb)) + dTier74)) / ((3 * dTier74) * (up (1 * eb)))) + (((1 / ((3 * degree74) * b)) * (1 + (((up (tierWidth74 * eb)) + 1) / ((nb / dTier74) - 2)))) / ceiling73)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth74 * eb))) - (up (ceiling74 * eb))) - (up ((j + xi) * ((dTier74 * mb) / degree74)))) : Q) ≥ ((xi * ((dTier74 * mb) / degree74)) : Q) ∧
    ((15 * ((nb / dTier74) + (dTier74 * ((up (tierWidth74 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier74) + (3 * (up (tierWidth74 * eb)))) + (up (ceiling74 * eb)))) + (32 * dTier74)) : Q) ∧
    ((up (tierWidth74 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth74 * eb))) : Q) > ((up (ceiling74 * eb)) : Q) ∧
    ((up (ceiling73 * eb)) : Q) < ((up (ceiling74 * eb)) : Q) ∧
    (((4 * sqTier74) * eb) : Q) > (((2 * (up (tierWidth74 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling74 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier75 : Q := 28687666772792709776395030735183669662814803071907541989404290996958504487091121
theorem dTier75Bracket :
    ((((dTier75 - 2) ^ 3) * mb) : Q) < (((degree75 ^ 3) * nb) : Q) ∧
    (((degree75 ^ 3) * nb) : Q) ≤ (((dTier75 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier75 / 2))) + 1) : Q) = (dTier75 : Q) := by decide +kernel

def sqTier75 : Q := 5356086889959190138940535866700995294699
theorem sqrtTier75 :
    ((sqTier75 ^ 2) : Q) ≤ (dTier75 : Q) ∧
    (dTier75 : Q) < (((sqTier75 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier75 :
    ((2 * (((((nb / dTier75) + ((4 * sqTier75) * eb)) + (dTier75 * (up (tierWidth75 * eb)))) + (32 * mb)) + dTier75)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling75 * eb)) + 2) : Q) < ((nb / dTier75) : Q) ∧
    (((4 * sqTier75) * eb) : Q) < ((nb / dTier75) : Q) ∧
    ((((degree75 * (((((nb / dTier75) + ((4 * sqTier75) * eb)) + (dTier75 * (up (tierWidth75 * eb)))) + (32 * mb)) + dTier75)) / ((3 * dTier75) * (up (1 * eb)))) + (((1 / ((3 * degree75) * b)) * (1 + (((up (tierWidth75 * eb)) + 1) / ((nb / dTier75) - 2)))) / ceiling74)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth75 * eb))) - (up (ceiling75 * eb))) - (up ((j + xi) * ((dTier75 * mb) / degree75)))) : Q) ≥ ((xi * ((dTier75 * mb) / degree75)) : Q) ∧
    ((15 * ((nb / dTier75) + (dTier75 * ((up (tierWidth75 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier75) + (3 * (up (tierWidth75 * eb)))) + (up (ceiling75 * eb)))) + (32 * dTier75)) : Q) ∧
    ((up (tierWidth75 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth75 * eb))) : Q) > ((up (ceiling75 * eb)) : Q) ∧
    ((up (ceiling74 * eb)) : Q) < ((up (ceiling75 * eb)) : Q) ∧
    (((4 * sqTier75) * eb) : Q) > (((2 * (up (tierWidth75 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling75 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier76 : Q := 28687666161202256548646984766003514741255406124656031256113353712602392150199427
theorem dTier76Bracket :
    ((((dTier76 - 2) ^ 3) * mb) : Q) < (((degree76 ^ 3) * nb) : Q) ∧
    (((degree76 ^ 3) * nb) : Q) ≤ (((dTier76 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier76 / 2))) + 1) : Q) = (dTier76 : Q) := by decide +kernel

def sqTier76 : Q := 5356086832866160371828037512319986090716
theorem sqrtTier76 :
    ((sqTier76 ^ 2) : Q) ≤ (dTier76 : Q) ∧
    (dTier76 : Q) < (((sqTier76 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier76 :
    ((2 * (((((nb / dTier76) + ((4 * sqTier76) * eb)) + (dTier76 * (up (tierWidth76 * eb)))) + (32 * mb)) + dTier76)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling76 * eb)) + 2) : Q) < ((nb / dTier76) : Q) ∧
    (((4 * sqTier76) * eb) : Q) < ((nb / dTier76) : Q) ∧
    ((((degree76 * (((((nb / dTier76) + ((4 * sqTier76) * eb)) + (dTier76 * (up (tierWidth76 * eb)))) + (32 * mb)) + dTier76)) / ((3 * dTier76) * (up (1 * eb)))) + (((1 / ((3 * degree76) * b)) * (1 + (((up (tierWidth76 * eb)) + 1) / ((nb / dTier76) - 2)))) / ceiling75)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth76 * eb))) - (up (ceiling76 * eb))) - (up ((j + xi) * ((dTier76 * mb) / degree76)))) : Q) ≥ ((xi * ((dTier76 * mb) / degree76)) : Q) ∧
    ((15 * ((nb / dTier76) + (dTier76 * ((up (tierWidth76 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier76) + (3 * (up (tierWidth76 * eb)))) + (up (ceiling76 * eb)))) + (32 * dTier76)) : Q) ∧
    ((up (tierWidth76 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth76 * eb))) : Q) > ((up (ceiling76 * eb)) : Q) ∧
    ((up (ceiling75 * eb)) : Q) < ((up (ceiling76 * eb)) : Q) ∧
    (((4 * sqTier76) * eb) : Q) > (((2 * (up (tierWidth76 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling76 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier77 : Q := 28687665363055829860910867778018570928021695208355511844703203553324297456309333
theorem dTier77Bracket :
    ((((dTier77 - 2) ^ 3) * mb) : Q) < (((degree77 ^ 3) * nb) : Q) ∧
    (((degree77 ^ 3) * nb) : Q) ≤ (((dTier77 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier77 / 2))) + 1) : Q) = (dTier77 : Q) := by decide +kernel

def sqTier77 : Q := 5356086758357805938361430355353092586075
theorem sqrtTier77 :
    ((sqTier77 ^ 2) : Q) ≤ (dTier77 : Q) ∧
    (dTier77 : Q) < (((sqTier77 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier77 :
    ((2 * (((((nb / dTier77) + ((4 * sqTier77) * eb)) + (dTier77 * (up (tierWidth77 * eb)))) + (32 * mb)) + dTier77)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling77 * eb)) + 2) : Q) < ((nb / dTier77) : Q) ∧
    (((4 * sqTier77) * eb) : Q) < ((nb / dTier77) : Q) ∧
    ((((degree77 * (((((nb / dTier77) + ((4 * sqTier77) * eb)) + (dTier77 * (up (tierWidth77 * eb)))) + (32 * mb)) + dTier77)) / ((3 * dTier77) * (up (1 * eb)))) + (((1 / ((3 * degree77) * b)) * (1 + (((up (tierWidth77 * eb)) + 1) / ((nb / dTier77) - 2)))) / ceiling76)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth77 * eb))) - (up (ceiling77 * eb))) - (up ((j + xi) * ((dTier77 * mb) / degree77)))) : Q) ≥ ((xi * ((dTier77 * mb) / degree77)) : Q) ∧
    ((15 * ((nb / dTier77) + (dTier77 * ((up (tierWidth77 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier77) + (3 * (up (tierWidth77 * eb)))) + (up (ceiling77 * eb)))) + (32 * dTier77)) : Q) ∧
    ((up (tierWidth77 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth77 * eb))) : Q) > ((up (ceiling77 * eb)) : Q) ∧
    ((up (ceiling76 * eb)) : Q) < ((up (ceiling77 * eb)) : Q) ∧
    (((4 * sqTier77) * eb) : Q) > (((2 * (up (tierWidth77 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling77 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier78 : Q := 28687664321447569513122118049568182179507254176681582438542125323017419027370251
theorem dTier78Bracket :
    ((((dTier78 - 2) ^ 3) * mb) : Q) < (((degree78 ^ 3) * nb) : Q) ∧
    (((degree78 ^ 3) * nb) : Q) ≤ (((dTier78 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier78 / 2))) + 1) : Q) = (dTier78 : Q) := by decide +kernel

def sqTier78 : Q := 5356086661121865148449963339303169891095
theorem sqrtTier78 :
    ((sqTier78 ^ 2) : Q) ≤ (dTier78 : Q) ∧
    (dTier78 : Q) < (((sqTier78 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier78 :
    ((2 * (((((nb / dTier78) + ((4 * sqTier78) * eb)) + (dTier78 * (up (tierWidth78 * eb)))) + (32 * mb)) + dTier78)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling78 * eb)) + 2) : Q) < ((nb / dTier78) : Q) ∧
    (((4 * sqTier78) * eb) : Q) < ((nb / dTier78) : Q) ∧
    ((((degree78 * (((((nb / dTier78) + ((4 * sqTier78) * eb)) + (dTier78 * (up (tierWidth78 * eb)))) + (32 * mb)) + dTier78)) / ((3 * dTier78) * (up (1 * eb)))) + (((1 / ((3 * degree78) * b)) * (1 + (((up (tierWidth78 * eb)) + 1) / ((nb / dTier78) - 2)))) / ceiling77)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth78 * eb))) - (up (ceiling78 * eb))) - (up ((j + xi) * ((dTier78 * mb) / degree78)))) : Q) ≥ ((xi * ((dTier78 * mb) / degree78)) : Q) ∧
    ((15 * ((nb / dTier78) + (dTier78 * ((up (tierWidth78 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier78) + (3 * (up (tierWidth78 * eb)))) + (up (ceiling78 * eb)))) + (32 * dTier78)) : Q) ∧
    ((up (tierWidth78 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth78 * eb))) : Q) > ((up (ceiling78 * eb)) : Q) ∧
    ((up (ceiling77 * eb)) : Q) < ((up (ceiling78 * eb)) : Q) ∧
    (((4 * sqTier78) * eb) : Q) > (((2 * (up (tierWidth78 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling78 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier79 : Q := 28687662962113467747523533505788811140732926230151994220726015203582740453203373
theorem dTier79Bracket :
    ((((dTier79 - 2) ^ 3) * mb) : Q) < (((degree79 ^ 3) * nb) : Q) ∧
    (((degree79 ^ 3) * nb) : Q) ≤ (((dTier79 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier79 / 2))) + 1) : Q) = (dTier79 : Q) := by decide +kernel

def sqTier79 : Q := 5356086534225662391386655851862163630563
theorem sqrtTier79 :
    ((sqTier79 ^ 2) : Q) ≤ (dTier79 : Q) ∧
    (dTier79 : Q) < (((sqTier79 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier79 :
    ((2 * (((((nb / dTier79) + ((4 * sqTier79) * eb)) + (dTier79 * (up (tierWidth79 * eb)))) + (32 * mb)) + dTier79)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling79 * eb)) + 2) : Q) < ((nb / dTier79) : Q) ∧
    (((4 * sqTier79) * eb) : Q) < ((nb / dTier79) : Q) ∧
    ((((degree79 * (((((nb / dTier79) + ((4 * sqTier79) * eb)) + (dTier79 * (up (tierWidth79 * eb)))) + (32 * mb)) + dTier79)) / ((3 * dTier79) * (up (1 * eb)))) + (((1 / ((3 * degree79) * b)) * (1 + (((up (tierWidth79 * eb)) + 1) / ((nb / dTier79) - 2)))) / ceiling78)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth79 * eb))) - (up (ceiling79 * eb))) - (up ((j + xi) * ((dTier79 * mb) / degree79)))) : Q) ≥ ((xi * ((dTier79 * mb) / degree79)) : Q) ∧
    ((15 * ((nb / dTier79) + (dTier79 * ((up (tierWidth79 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier79) + (3 * (up (tierWidth79 * eb)))) + (up (ceiling79 * eb)))) + (32 * dTier79)) : Q) ∧
    ((up (tierWidth79 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth79 * eb))) : Q) > ((up (ceiling79 * eb)) : Q) ∧
    ((up (ceiling78 * eb)) : Q) < ((up (ceiling79 * eb)) : Q) ∧
    (((4 * sqTier79) * eb) : Q) > (((2 * (up (tierWidth79 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling79 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier80 : Q := 28687661188136607564836513748133273431982148149451746345134772885939237069632651
theorem dTier80Bracket :
    ((((dTier80 - 2) ^ 3) * mb) : Q) < (((degree80 ^ 3) * nb) : Q) ∧
    (((degree80 ^ 3) * nb) : Q) ≤ (((dTier80 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier80 / 2))) + 1) : Q) = (dTier80 : Q) := by decide +kernel

def sqTier80 : Q := 5356086368621832405489865899004857162390
theorem sqrtTier80 :
    ((sqTier80 ^ 2) : Q) ≤ (dTier80 : Q) ∧
    (dTier80 : Q) < (((sqTier80 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier80 :
    ((2 * (((((nb / dTier80) + ((4 * sqTier80) * eb)) + (dTier80 * (up (tierWidth80 * eb)))) + (32 * mb)) + dTier80)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling80 * eb)) + 2) : Q) < ((nb / dTier80) : Q) ∧
    (((4 * sqTier80) * eb) : Q) < ((nb / dTier80) : Q) ∧
    ((((degree80 * (((((nb / dTier80) + ((4 * sqTier80) * eb)) + (dTier80 * (up (tierWidth80 * eb)))) + (32 * mb)) + dTier80)) / ((3 * dTier80) * (up (1 * eb)))) + (((1 / ((3 * degree80) * b)) * (1 + (((up (tierWidth80 * eb)) + 1) / ((nb / dTier80) - 2)))) / ceiling79)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth80 * eb))) - (up (ceiling80 * eb))) - (up ((j + xi) * ((dTier80 * mb) / degree80)))) : Q) ≥ ((xi * ((dTier80 * mb) / degree80)) : Q) ∧
    ((15 * ((nb / dTier80) + (dTier80 * ((up (tierWidth80 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier80) + (3 * (up (tierWidth80 * eb)))) + (up (ceiling80 * eb)))) + (32 * dTier80)) : Q) ∧
    ((up (tierWidth80 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth80 * eb))) : Q) > ((up (ceiling80 * eb)) : Q) ∧
    ((up (ceiling79 * eb)) : Q) < ((up (ceiling80 * eb)) : Q) ∧
    (((4 * sqTier80) * eb) : Q) > (((2 * (up (tierWidth80 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling80 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier81 : Q := 28687658873037366720176079175814104455729350331900975354254084371059225190890059
theorem dTier81Bracket :
    ((((dTier81 - 2) ^ 3) * mb) : Q) < (((degree81 ^ 3) * nb) : Q) ∧
    (((degree81 ^ 3) * nb) : Q) ≤ (((dTier81 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier81 / 2))) + 1) : Q) = (dTier81 : Q) := by decide +kernel

def sqTier81 : Q := 5356086152503277903204532932609945184079
theorem sqrtTier81 :
    ((sqTier81 ^ 2) : Q) ≤ (dTier81 : Q) ∧
    (dTier81 : Q) < (((sqTier81 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier81 :
    ((2 * (((((nb / dTier81) + ((4 * sqTier81) * eb)) + (dTier81 * (up (tierWidth81 * eb)))) + (32 * mb)) + dTier81)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling81 * eb)) + 2) : Q) < ((nb / dTier81) : Q) ∧
    (((4 * sqTier81) * eb) : Q) < ((nb / dTier81) : Q) ∧
    ((((degree81 * (((((nb / dTier81) + ((4 * sqTier81) * eb)) + (dTier81 * (up (tierWidth81 * eb)))) + (32 * mb)) + dTier81)) / ((3 * dTier81) * (up (1 * eb)))) + (((1 / ((3 * degree81) * b)) * (1 + (((up (tierWidth81 * eb)) + 1) / ((nb / dTier81) - 2)))) / ceiling80)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth81 * eb))) - (up (ceiling81 * eb))) - (up ((j + xi) * ((dTier81 * mb) / degree81)))) : Q) ≥ ((xi * ((dTier81 * mb) / degree81)) : Q) ∧
    ((15 * ((nb / dTier81) + (dTier81 * ((up (tierWidth81 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier81) + (3 * (up (tierWidth81 * eb)))) + (up (ceiling81 * eb)))) + (32 * dTier81)) : Q) ∧
    ((up (tierWidth81 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth81 * eb))) : Q) > ((up (ceiling81 * eb)) : Q) ∧
    ((up (ceiling80 * eb)) : Q) < ((up (ceiling81 * eb)) : Q) ∧
    (((4 * sqTier81) * eb) : Q) > (((2 * (up (tierWidth81 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling81 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier82 : Q := 28687655851755981807354866622728158515828985253388681064918055332512869760634397
theorem dTier82Bracket :
    ((((dTier82 - 2) ^ 3) * mb) : Q) < (((degree82 ^ 3) * nb) : Q) ∧
    (((degree82 ^ 3) * nb) : Q) ≤ (((dTier82 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier82 / 2))) + 1) : Q) = (dTier82 : Q) := by decide +kernel

def sqTier82 : Q := 5356085870461374689194630109514909343891
theorem sqrtTier82 :
    ((sqTier82 ^ 2) : Q) ≤ (dTier82 : Q) ∧
    (dTier82 : Q) < (((sqTier82 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier82 :
    ((2 * (((((nb / dTier82) + ((4 * sqTier82) * eb)) + (dTier82 * (up (tierWidth82 * eb)))) + (32 * mb)) + dTier82)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling82 * eb)) + 2) : Q) < ((nb / dTier82) : Q) ∧
    (((4 * sqTier82) * eb) : Q) < ((nb / dTier82) : Q) ∧
    ((((degree82 * (((((nb / dTier82) + ((4 * sqTier82) * eb)) + (dTier82 * (up (tierWidth82 * eb)))) + (32 * mb)) + dTier82)) / ((3 * dTier82) * (up (1 * eb)))) + (((1 / ((3 * degree82) * b)) * (1 + (((up (tierWidth82 * eb)) + 1) / ((nb / dTier82) - 2)))) / ceiling81)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth82 * eb))) - (up (ceiling82 * eb))) - (up ((j + xi) * ((dTier82 * mb) / degree82)))) : Q) ≥ ((xi * ((dTier82 * mb) / degree82)) : Q) ∧
    ((15 * ((nb / dTier82) + (dTier82 * ((up (tierWidth82 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier82) + (3 * (up (tierWidth82 * eb)))) + (up (ceiling82 * eb)))) + (32 * dTier82)) : Q) ∧
    ((up (tierWidth82 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth82 * eb))) : Q) > ((up (ceiling82 * eb)) : Q) ∧
    ((up (ceiling81 * eb)) : Q) < ((up (ceiling82 * eb)) : Q) ∧
    (((4 * sqTier82) * eb) : Q) > (((2 * (up (tierWidth82 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling82 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier83 : Q := 28687651908884630158903233919870846233661977223326397331559453045104493378918205
theorem dTier83Bracket :
    ((((dTier83 - 2) ^ 3) * mb) : Q) < (((degree83 ^ 3) * nb) : Q) ∧
    (((degree83 ^ 3) * nb) : Q) ≤ (((dTier83 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier83 / 2))) + 1) : Q) = (dTier83 : Q) := by decide +kernel

def sqTier83 : Q := 5356085502387413359365108283969314396051
theorem sqrtTier83 :
    ((sqTier83 ^ 2) : Q) ≤ (dTier83 : Q) ∧
    (dTier83 : Q) < (((sqTier83 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier83 :
    ((2 * (((((nb / dTier83) + ((4 * sqTier83) * eb)) + (dTier83 * (up (tierWidth83 * eb)))) + (32 * mb)) + dTier83)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling83 * eb)) + 2) : Q) < ((nb / dTier83) : Q) ∧
    (((4 * sqTier83) * eb) : Q) < ((nb / dTier83) : Q) ∧
    ((((degree83 * (((((nb / dTier83) + ((4 * sqTier83) * eb)) + (dTier83 * (up (tierWidth83 * eb)))) + (32 * mb)) + dTier83)) / ((3 * dTier83) * (up (1 * eb)))) + (((1 / ((3 * degree83) * b)) * (1 + (((up (tierWidth83 * eb)) + 1) / ((nb / dTier83) - 2)))) / ceiling82)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth83 * eb))) - (up (ceiling83 * eb))) - (up ((j + xi) * ((dTier83 * mb) / degree83)))) : Q) ≥ ((xi * ((dTier83 * mb) / degree83)) : Q) ∧
    ((15 * ((nb / dTier83) + (dTier83 * ((up (tierWidth83 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier83) + (3 * (up (tierWidth83 * eb)))) + (up (ceiling83 * eb)))) + (32 * dTier83)) : Q) ∧
    ((up (tierWidth83 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth83 * eb))) : Q) > ((up (ceiling83 * eb)) : Q) ∧
    ((up (ceiling82 * eb)) : Q) < ((up (ceiling83 * eb)) : Q) ∧
    (((4 * sqTier83) * eb) : Q) > (((2 * (up (tierWidth83 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling83 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier84 : Q := 28687646763310140825063011405549360831440108001042465118039774689493037867519093
theorem dTier84Bracket :
    ((((dTier84 - 2) ^ 3) * mb) : Q) < (((degree84 ^ 3) * nb) : Q) ∧
    (((degree84 ^ 3) * nb) : Q) ≤ (((dTier84 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier84 / 2))) + 1) : Q) = (dTier84 : Q) := by decide +kernel

def sqTier84 : Q := 5356085022038965059306100493199250124113
theorem sqrtTier84 :
    ((sqTier84 ^ 2) : Q) ≤ (dTier84 : Q) ∧
    (dTier84 : Q) < (((sqTier84 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier84 :
    ((2 * (((((nb / dTier84) + ((4 * sqTier84) * eb)) + (dTier84 * (up (tierWidth84 * eb)))) + (32 * mb)) + dTier84)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling84 * eb)) + 2) : Q) < ((nb / dTier84) : Q) ∧
    (((4 * sqTier84) * eb) : Q) < ((nb / dTier84) : Q) ∧
    ((((degree84 * (((((nb / dTier84) + ((4 * sqTier84) * eb)) + (dTier84 * (up (tierWidth84 * eb)))) + (32 * mb)) + dTier84)) / ((3 * dTier84) * (up (1 * eb)))) + (((1 / ((3 * degree84) * b)) * (1 + (((up (tierWidth84 * eb)) + 1) / ((nb / dTier84) - 2)))) / ceiling83)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth84 * eb))) - (up (ceiling84 * eb))) - (up ((j + xi) * ((dTier84 * mb) / degree84)))) : Q) ≥ ((xi * ((dTier84 * mb) / degree84)) : Q) ∧
    ((15 * ((nb / dTier84) + (dTier84 * ((up (tierWidth84 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier84) + (3 * (up (tierWidth84 * eb)))) + (up (ceiling84 * eb)))) + (32 * dTier84)) : Q) ∧
    ((up (tierWidth84 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth84 * eb))) : Q) > ((up (ceiling84 * eb)) : Q) ∧
    ((up (ceiling83 * eb)) : Q) < ((up (ceiling84 * eb)) : Q) ∧
    (((4 * sqTier84) * eb) : Q) > (((2 * (up (tierWidth84 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling84 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier85 : Q := 28687640048172628449158507965208314875159134687161394393876338646066508820627421
theorem dTier85Bracket :
    ((((dTier85 - 2) ^ 3) * mb) : Q) < (((degree85 ^ 3) * nb) : Q) ∧
    (((degree85 ^ 3) * nb) : Q) ≤ (((dTier85 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier85 / 2))) + 1) : Q) = (dTier85 : Q) := by decide +kernel

def sqTier85 : Q := 5356084395168977212702223922555994587665
theorem sqrtTier85 :
    ((sqTier85 ^ 2) : Q) ≤ (dTier85 : Q) ∧
    (dTier85 : Q) < (((sqTier85 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier85 :
    ((2 * (((((nb / dTier85) + ((4 * sqTier85) * eb)) + (dTier85 * (up (tierWidth85 * eb)))) + (32 * mb)) + dTier85)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling85 * eb)) + 2) : Q) < ((nb / dTier85) : Q) ∧
    (((4 * sqTier85) * eb) : Q) < ((nb / dTier85) : Q) ∧
    ((((degree85 * (((((nb / dTier85) + ((4 * sqTier85) * eb)) + (dTier85 * (up (tierWidth85 * eb)))) + (32 * mb)) + dTier85)) / ((3 * dTier85) * (up (1 * eb)))) + (((1 / ((3 * degree85) * b)) * (1 + (((up (tierWidth85 * eb)) + 1) / ((nb / dTier85) - 2)))) / ceiling84)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth85 * eb))) - (up (ceiling85 * eb))) - (up ((j + xi) * ((dTier85 * mb) / degree85)))) : Q) ≥ ((xi * ((dTier85 * mb) / degree85)) : Q) ∧
    ((15 * ((nb / dTier85) + (dTier85 * ((up (tierWidth85 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier85) + (3 * (up (tierWidth85 * eb)))) + (up (ceiling85 * eb)))) + (32 * dTier85)) : Q) ∧
    ((up (tierWidth85 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth85 * eb))) : Q) > ((up (ceiling85 * eb)) : Q) ∧
    ((up (ceiling84 * eb)) : Q) < ((up (ceiling85 * eb)) : Q) ∧
    (((4 * sqTier85) * eb) : Q) > (((2 * (up (tierWidth85 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling85 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier86 : Q := 28687631284711544275807913148526147065545040622954352613307060344932278000617425
theorem dTier86Bracket :
    ((((dTier86 - 2) ^ 3) * mb) : Q) < (((degree86 ^ 3) * nb) : Q) ∧
    (((degree86 ^ 3) * nb) : Q) ≤ (((dTier86 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier86 / 2))) + 1) : Q) = (dTier86 : Q) := by decide +kernel

def sqTier86 : Q := 5356083577084243396674765536303621160664
theorem sqrtTier86 :
    ((sqTier86 ^ 2) : Q) ≤ (dTier86 : Q) ∧
    (dTier86 : Q) < (((sqTier86 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier86 :
    ((2 * (((((nb / dTier86) + ((4 * sqTier86) * eb)) + (dTier86 * (up (tierWidth86 * eb)))) + (32 * mb)) + dTier86)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling86 * eb)) + 2) : Q) < ((nb / dTier86) : Q) ∧
    (((4 * sqTier86) * eb) : Q) < ((nb / dTier86) : Q) ∧
    ((((degree86 * (((((nb / dTier86) + ((4 * sqTier86) * eb)) + (dTier86 * (up (tierWidth86 * eb)))) + (32 * mb)) + dTier86)) / ((3 * dTier86) * (up (1 * eb)))) + (((1 / ((3 * degree86) * b)) * (1 + (((up (tierWidth86 * eb)) + 1) / ((nb / dTier86) - 2)))) / ceiling85)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth86 * eb))) - (up (ceiling86 * eb))) - (up ((j + xi) * ((dTier86 * mb) / degree86)))) : Q) ≥ ((xi * ((dTier86 * mb) / degree86)) : Q) ∧
    ((15 * ((nb / dTier86) + (dTier86 * ((up (tierWidth86 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier86) + (3 * (up (tierWidth86 * eb)))) + (up (ceiling86 * eb)))) + (32 * dTier86)) : Q) ∧
    ((up (tierWidth86 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth86 * eb))) : Q) > ((up (ceiling86 * eb)) : Q) ∧
    ((up (ceiling85 * eb)) : Q) < ((up (ceiling86 * eb)) : Q) ∧
    (((4 * sqTier86) * eb) : Q) > (((2 * (up (tierWidth86 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling86 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier87 : Q := 28687619848135105433371138375657781005306384137936592843644475418573856816949677
theorem dTier87Bracket :
    ((((dTier87 - 2) ^ 3) * mb) : Q) < (((degree87 ^ 3) * nb) : Q) ∧
    (((degree87 ^ 3) * nb) : Q) ≤ (((dTier87 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier87 / 2))) + 1) : Q) = (dTier87 : Q) := by decide +kernel

def sqTier87 : Q := 5356082509459232129442933888431729666893
theorem sqrtTier87 :
    ((sqTier87 ^ 2) : Q) ≤ (dTier87 : Q) ∧
    (dTier87 : Q) < (((sqTier87 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier87 :
    ((2 * (((((nb / dTier87) + ((4 * sqTier87) * eb)) + (dTier87 * (up (tierWidth87 * eb)))) + (32 * mb)) + dTier87)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling87 * eb)) + 2) : Q) < ((nb / dTier87) : Q) ∧
    (((4 * sqTier87) * eb) : Q) < ((nb / dTier87) : Q) ∧
    ((((degree87 * (((((nb / dTier87) + ((4 * sqTier87) * eb)) + (dTier87 * (up (tierWidth87 * eb)))) + (32 * mb)) + dTier87)) / ((3 * dTier87) * (up (1 * eb)))) + (((1 / ((3 * degree87) * b)) * (1 + (((up (tierWidth87 * eb)) + 1) / ((nb / dTier87) - 2)))) / ceiling86)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth87 * eb))) - (up (ceiling87 * eb))) - (up ((j + xi) * ((dTier87 * mb) / degree87)))) : Q) ≥ ((xi * ((dTier87 * mb) / degree87)) : Q) ∧
    ((15 * ((nb / dTier87) + (dTier87 * ((up (tierWidth87 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier87) + (3 * (up (tierWidth87 * eb)))) + (up (ceiling87 * eb)))) + (32 * dTier87)) : Q) ∧
    ((up (tierWidth87 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth87 * eb))) : Q) > ((up (ceiling87 * eb)) : Q) ∧
    ((up (ceiling86 * eb)) : Q) < ((up (ceiling87 * eb)) : Q) ∧
    (((4 * sqTier87) * eb) : Q) > (((2 * (up (tierWidth87 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling87 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier88 : Q := 28687604923080825864951170444889365445003188907917607448831166584081616583288283
theorem dTier88Bracket :
    ((((dTier88 - 2) ^ 3) * mb) : Q) < (((degree88 ^ 3) * nb) : Q) ∧
    (((degree88 ^ 3) * nb) : Q) ≤ (((dTier88 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier88 / 2))) + 1) : Q) = (dTier88 : Q) := by decide +kernel

def sqTier88 : Q := 5356081116178210558015698603350007476555
theorem sqrtTier88 :
    ((sqTier88 ^ 2) : Q) ≤ (dTier88 : Q) ∧
    (dTier88 : Q) < (((sqTier88 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier88 :
    ((2 * (((((nb / dTier88) + ((4 * sqTier88) * eb)) + (dTier88 * (up (tierWidth88 * eb)))) + (32 * mb)) + dTier88)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling88 * eb)) + 2) : Q) < ((nb / dTier88) : Q) ∧
    (((4 * sqTier88) * eb) : Q) < ((nb / dTier88) : Q) ∧
    ((((degree88 * (((((nb / dTier88) + ((4 * sqTier88) * eb)) + (dTier88 * (up (tierWidth88 * eb)))) + (32 * mb)) + dTier88)) / ((3 * dTier88) * (up (1 * eb)))) + (((1 / ((3 * degree88) * b)) * (1 + (((up (tierWidth88 * eb)) + 1) / ((nb / dTier88) - 2)))) / ceiling87)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth88 * eb))) - (up (ceiling88 * eb))) - (up ((j + xi) * ((dTier88 * mb) / degree88)))) : Q) ≥ ((xi * ((dTier88 * mb) / degree88)) : Q) ∧
    ((15 * ((nb / dTier88) + (dTier88 * ((up (tierWidth88 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier88) + (3 * (up (tierWidth88 * eb)))) + (up (ceiling88 * eb)))) + (32 * dTier88)) : Q) ∧
    ((up (tierWidth88 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth88 * eb))) : Q) > ((up (ceiling88 * eb)) : Q) ∧
    ((up (ceiling87 * eb)) : Q) < ((up (ceiling88 * eb)) : Q) ∧
    (((4 * sqTier88) * eb) : Q) > (((2 * (up (tierWidth88 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling88 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier89 : Q := 28687585445493554346264473292634802508400271581841236852036760438618689304486597
theorem dTier89Bracket :
    ((((dTier89 - 2) ^ 3) * mb) : Q) < (((degree89 ^ 3) * nb) : Q) ∧
    (((degree89 ^ 3) * nb) : Q) ≤ (((dTier89 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier89 / 2))) + 1) : Q) = (dTier89 : Q) := by decide +kernel

def sqTier89 : Q := 5356079297909390955236027509393473036831
theorem sqrtTier89 :
    ((sqTier89 ^ 2) : Q) ≤ (dTier89 : Q) ∧
    (dTier89 : Q) < (((sqTier89 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier89 :
    ((2 * (((((nb / dTier89) + ((4 * sqTier89) * eb)) + (dTier89 * (up (tierWidth89 * eb)))) + (32 * mb)) + dTier89)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling89 * eb)) + 2) : Q) < ((nb / dTier89) : Q) ∧
    (((4 * sqTier89) * eb) : Q) < ((nb / dTier89) : Q) ∧
    ((((degree89 * (((((nb / dTier89) + ((4 * sqTier89) * eb)) + (dTier89 * (up (tierWidth89 * eb)))) + (32 * mb)) + dTier89)) / ((3 * dTier89) * (up (1 * eb)))) + (((1 / ((3 * degree89) * b)) * (1 + (((up (tierWidth89 * eb)) + 1) / ((nb / dTier89) - 2)))) / ceiling88)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth89 * eb))) - (up (ceiling89 * eb))) - (up ((j + xi) * ((dTier89 * mb) / degree89)))) : Q) ≥ ((xi * ((dTier89 * mb) / degree89)) : Q) ∧
    ((15 * ((nb / dTier89) + (dTier89 * ((up (tierWidth89 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier89) + (3 * (up (tierWidth89 * eb)))) + (up (ceiling89 * eb)))) + (32 * dTier89)) : Q) ∧
    ((up (tierWidth89 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth89 * eb))) : Q) > ((up (ceiling89 * eb)) : Q) ∧
    ((up (ceiling88 * eb)) : Q) < ((up (ceiling89 * eb)) : Q) ∧
    (((4 * sqTier89) * eb) : Q) > (((2 * (up (tierWidth89 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling89 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier90 : Q := 28687560026780408615753105290945267773130835687958088737087097379947530485539229
theorem dTier90Bracket :
    ((((dTier90 - 2) ^ 3) * mb) : Q) < (((degree90 ^ 3) * nb) : Q) ∧
    (((degree90 ^ 3) * nb) : Q) ≤ (((dTier90 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier90 / 2))) + 1) : Q) = (dTier90 : Q) := by decide +kernel

def sqTier90 : Q := 5356076925024547163384187459902385343315
theorem sqrtTier90 :
    ((sqTier90 ^ 2) : Q) ≤ (dTier90 : Q) ∧
    (dTier90 : Q) < (((sqTier90 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier90 :
    ((2 * (((((nb / dTier90) + ((4 * sqTier90) * eb)) + (dTier90 * (up (tierWidth90 * eb)))) + (32 * mb)) + dTier90)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling90 * eb)) + 2) : Q) < ((nb / dTier90) : Q) ∧
    (((4 * sqTier90) * eb) : Q) < ((nb / dTier90) : Q) ∧
    ((((degree90 * (((((nb / dTier90) + ((4 * sqTier90) * eb)) + (dTier90 * (up (tierWidth90 * eb)))) + (32 * mb)) + dTier90)) / ((3 * dTier90) * (up (1 * eb)))) + (((1 / ((3 * degree90) * b)) * (1 + (((up (tierWidth90 * eb)) + 1) / ((nb / dTier90) - 2)))) / ceiling89)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth90 * eb))) - (up (ceiling90 * eb))) - (up ((j + xi) * ((dTier90 * mb) / degree90)))) : Q) ≥ ((xi * ((dTier90 * mb) / degree90)) : Q) ∧
    ((15 * ((nb / dTier90) + (dTier90 * ((up (tierWidth90 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier90) + (3 * (up (tierWidth90 * eb)))) + (up (ceiling90 * eb)))) + (32 * dTier90)) : Q) ∧
    ((up (tierWidth90 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth90 * eb))) : Q) > ((up (ceiling90 * eb)) : Q) ∧
    ((up (ceiling89 * eb)) : Q) < ((up (ceiling90 * eb)) : Q) ∧
    (((4 * sqTier90) * eb) : Q) > (((2 * (up (tierWidth90 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling90 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier91 : Q := 28687526854840735533268866462085308733335392295950782288926638225038827707900975
theorem dTier91Bracket :
    ((((dTier91 - 2) ^ 3) * mb) : Q) < (((degree91 ^ 3) * nb) : Q) ∧
    (((degree91 ^ 3) * nb) : Q) ≤ (((dTier91 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier91 / 2))) + 1) : Q) = (dTier91 : Q) := by decide +kernel

def sqTier91 : Q := 5356073828359793579486430395246378820678
theorem sqrtTier91 :
    ((sqTier91 ^ 2) : Q) ≤ (dTier91 : Q) ∧
    (dTier91 : Q) < (((sqTier91 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier91 :
    ((2 * (((((nb / dTier91) + ((4 * sqTier91) * eb)) + (dTier91 * (up (tierWidth91 * eb)))) + (32 * mb)) + dTier91)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling91 * eb)) + 2) : Q) < ((nb / dTier91) : Q) ∧
    (((4 * sqTier91) * eb) : Q) < ((nb / dTier91) : Q) ∧
    ((((degree91 * (((((nb / dTier91) + ((4 * sqTier91) * eb)) + (dTier91 * (up (tierWidth91 * eb)))) + (32 * mb)) + dTier91)) / ((3 * dTier91) * (up (1 * eb)))) + (((1 / ((3 * degree91) * b)) * (1 + (((up (tierWidth91 * eb)) + 1) / ((nb / dTier91) - 2)))) / ceiling90)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth91 * eb))) - (up (ceiling91 * eb))) - (up ((j + xi) * ((dTier91 * mb) / degree91)))) : Q) ≥ ((xi * ((dTier91 * mb) / degree91)) : Q) ∧
    ((15 * ((nb / dTier91) + (dTier91 * ((up (tierWidth91 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier91) + (3 * (up (tierWidth91 * eb)))) + (up (ceiling91 * eb)))) + (32 * dTier91)) : Q) ∧
    ((up (tierWidth91 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth91 * eb))) : Q) > ((up (ceiling91 * eb)) : Q) ∧
    ((up (ceiling90 * eb)) : Q) < ((up (ceiling91 * eb)) : Q) ∧
    (((4 * sqTier91) * eb) : Q) > (((2 * (up (tierWidth91 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling91 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier92 : Q := 28687483564924484772464859472281391839733659838561109741329671732554799498813671
theorem dTier92Bracket :
    ((((dTier92 - 2) ^ 3) * mb) : Q) < (((degree92 ^ 3) * nb) : Q) ∧
    (((degree92 ^ 3) * nb) : Q) ≤ (((dTier92 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier92 / 2))) + 1) : Q) = (dTier92 : Q) := by decide +kernel

def sqTier92 : Q := 5356069787159656191148818704974544024134
theorem sqrtTier92 :
    ((sqTier92 ^ 2) : Q) ≤ (dTier92 : Q) ∧
    (dTier92 : Q) < (((sqTier92 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier92 :
    ((2 * (((((nb / dTier92) + ((4 * sqTier92) * eb)) + (dTier92 * (up (tierWidth92 * eb)))) + (32 * mb)) + dTier92)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling92 * eb)) + 2) : Q) < ((nb / dTier92) : Q) ∧
    (((4 * sqTier92) * eb) : Q) < ((nb / dTier92) : Q) ∧
    ((((degree92 * (((((nb / dTier92) + ((4 * sqTier92) * eb)) + (dTier92 * (up (tierWidth92 * eb)))) + (32 * mb)) + dTier92)) / ((3 * dTier92) * (up (1 * eb)))) + (((1 / ((3 * degree92) * b)) * (1 + (((up (tierWidth92 * eb)) + 1) / ((nb / dTier92) - 2)))) / ceiling91)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth92 * eb))) - (up (ceiling92 * eb))) - (up ((j + xi) * ((dTier92 * mb) / degree92)))) : Q) ≥ ((xi * ((dTier92 * mb) / degree92)) : Q) ∧
    ((15 * ((nb / dTier92) + (dTier92 * ((up (tierWidth92 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier92) + (3 * (up (tierWidth92 * eb)))) + (up (ceiling92 * eb)))) + (32 * dTier92)) : Q) ∧
    ((up (tierWidth92 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth92 * eb))) : Q) > ((up (ceiling92 * eb)) : Q) ∧
    ((up (ceiling91 * eb)) : Q) < ((up (ceiling92 * eb)) : Q) ∧
    (((4 * sqTier92) * eb) : Q) > (((2 * (up (tierWidth92 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling92 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier93 : Q := 28687427071128056651982069674952609253998480887756435128688474257049851924066565
theorem dTier93Bracket :
    ((((dTier93 - 2) ^ 3) * mb) : Q) < (((degree93 ^ 3) * nb) : Q) ∧
    (((degree93 ^ 3) * nb) : Q) ≤ (((dTier93 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier93 / 2))) + 1) : Q) = (dTier93 : Q) := by decide +kernel

def sqTier93 : Q := 5356064513346348468531050385174739329642
theorem sqrtTier93 :
    ((sqTier93 ^ 2) : Q) ≤ (dTier93 : Q) ∧
    (dTier93 : Q) < (((sqTier93 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier93 :
    ((2 * (((((nb / dTier93) + ((4 * sqTier93) * eb)) + (dTier93 * (up (tierWidth93 * eb)))) + (32 * mb)) + dTier93)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling93 * eb)) + 2) : Q) < ((nb / dTier93) : Q) ∧
    (((4 * sqTier93) * eb) : Q) < ((nb / dTier93) : Q) ∧
    ((((degree93 * (((((nb / dTier93) + ((4 * sqTier93) * eb)) + (dTier93 * (up (tierWidth93 * eb)))) + (32 * mb)) + dTier93)) / ((3 * dTier93) * (up (1 * eb)))) + (((1 / ((3 * degree93) * b)) * (1 + (((up (tierWidth93 * eb)) + 1) / ((nb / dTier93) - 2)))) / ceiling92)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth93 * eb))) - (up (ceiling93 * eb))) - (up ((j + xi) * ((dTier93 * mb) / degree93)))) : Q) ≥ ((xi * ((dTier93 * mb) / degree93)) : Q) ∧
    ((15 * ((nb / dTier93) + (dTier93 * ((up (tierWidth93 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier93) + (3 * (up (tierWidth93 * eb)))) + (up (ceiling93 * eb)))) + (32 * dTier93)) : Q) ∧
    ((up (tierWidth93 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth93 * eb))) : Q) > ((up (ceiling93 * eb)) : Q) ∧
    ((up (ceiling92 * eb)) : Q) < ((up (ceiling93 * eb)) : Q) ∧
    (((4 * sqTier93) * eb) : Q) > (((2 * (up (tierWidth93 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling93 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier94 : Q := 28687353346541871632378727416600745352137171484564618837854454413170979734940827
theorem dTier94Bracket :
    ((((dTier94 - 2) ^ 3) * mb) : Q) < (((degree94 ^ 3) * nb) : Q) ∧
    (((degree94 ^ 3) * nb) : Q) ≤ (((dTier94 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier94 / 2))) + 1) : Q) = (dTier94 : Q) := by decide +kernel

def sqTier94 : Q := 5356057630995196044164699573096236334645
theorem sqrtTier94 :
    ((sqTier94 ^ 2) : Q) ≤ (dTier94 : Q) ∧
    (dTier94 : Q) < (((sqTier94 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier94 :
    ((2 * (((((nb / dTier94) + ((4 * sqTier94) * eb)) + (dTier94 * (up (tierWidth94 * eb)))) + (32 * mb)) + dTier94)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling94 * eb)) + 2) : Q) < ((nb / dTier94) : Q) ∧
    (((4 * sqTier94) * eb) : Q) < ((nb / dTier94) : Q) ∧
    ((((degree94 * (((((nb / dTier94) + ((4 * sqTier94) * eb)) + (dTier94 * (up (tierWidth94 * eb)))) + (32 * mb)) + dTier94)) / ((3 * dTier94) * (up (1 * eb)))) + (((1 / ((3 * degree94) * b)) * (1 + (((up (tierWidth94 * eb)) + 1) / ((nb / dTier94) - 2)))) / ceiling93)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth94 * eb))) - (up (ceiling94 * eb))) - (up ((j + xi) * ((dTier94 * mb) / degree94)))) : Q) ≥ ((xi * ((dTier94 * mb) / degree94)) : Q) ∧
    ((15 * ((nb / dTier94) + (dTier94 * ((up (tierWidth94 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier94) + (3 * (up (tierWidth94 * eb)))) + (up (ceiling94 * eb)))) + (32 * dTier94)) : Q) ∧
    ((up (tierWidth94 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth94 * eb))) : Q) > ((up (ceiling94 * eb)) : Q) ∧
    ((up (ceiling93 * eb)) : Q) < ((up (ceiling94 * eb)) : Q) ∧
    (((4 * sqTier94) * eb) : Q) > (((2 * (up (tierWidth94 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling94 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier95 : Q := 28687257136422723594897343280027876412706822231060599411852073118215038142054583
theorem dTier95Bracket :
    ((((dTier95 - 2) ^ 3) * mb) : Q) < (((degree95 ^ 3) * nb) : Q) ∧
    (((degree95 ^ 3) * nb) : Q) ≤ (((dTier95 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier95 / 2))) + 1) : Q) = (dTier95 : Q) := by decide +kernel

def sqTier95 : Q := 5356048649557126977804916574669245167931
theorem sqrtTier95 :
    ((sqTier95 ^ 2) : Q) ≤ (dTier95 : Q) ∧
    (dTier95 : Q) < (((sqTier95 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier95 :
    ((2 * (((((nb / dTier95) + ((4 * sqTier95) * eb)) + (dTier95 * (up (tierWidth95 * eb)))) + (32 * mb)) + dTier95)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling95 * eb)) + 2) : Q) < ((nb / dTier95) : Q) ∧
    (((4 * sqTier95) * eb) : Q) < ((nb / dTier95) : Q) ∧
    ((((degree95 * (((((nb / dTier95) + ((4 * sqTier95) * eb)) + (dTier95 * (up (tierWidth95 * eb)))) + (32 * mb)) + dTier95)) / ((3 * dTier95) * (up (1 * eb)))) + (((1 / ((3 * degree95) * b)) * (1 + (((up (tierWidth95 * eb)) + 1) / ((nb / dTier95) - 2)))) / ceiling94)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth95 * eb))) - (up (ceiling95 * eb))) - (up ((j + xi) * ((dTier95 * mb) / degree95)))) : Q) ≥ ((xi * ((dTier95 * mb) / degree95)) : Q) ∧
    ((15 * ((nb / dTier95) + (dTier95 * ((up (tierWidth95 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier95) + (3 * (up (tierWidth95 * eb)))) + (up (ceiling95 * eb)))) + (32 * dTier95)) : Q) ∧
    ((up (tierWidth95 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth95 * eb))) : Q) > ((up (ceiling95 * eb)) : Q) ∧
    ((up (ceiling94 * eb)) : Q) < ((up (ceiling95 * eb)) : Q) ∧
    (((4 * sqTier95) * eb) : Q) > (((2 * (up (tierWidth95 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling95 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier96 : Q := 28687131584022562843360102410737575609281820122834018641849078620166318225759989
theorem dTier96Bracket :
    ((((dTier96 - 2) ^ 3) * mb) : Q) < (((degree96 ^ 3) * nb) : Q) ∧
    (((degree96 ^ 3) * nb) : Q) ≤ (((dTier96 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier96 / 2))) + 1) : Q) = (dTier96 : Q) := by decide +kernel

def sqTier96 : Q := 5356036928926327225884841797091701165598
theorem sqrtTier96 :
    ((sqTier96 ^ 2) : Q) ≤ (dTier96 : Q) ∧
    (dTier96 : Q) < (((sqTier96 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier96 :
    ((2 * (((((nb / dTier96) + ((4 * sqTier96) * eb)) + (dTier96 * (up (tierWidth96 * eb)))) + (32 * mb)) + dTier96)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling96 * eb)) + 2) : Q) < ((nb / dTier96) : Q) ∧
    (((4 * sqTier96) * eb) : Q) < ((nb / dTier96) : Q) ∧
    ((((degree96 * (((((nb / dTier96) + ((4 * sqTier96) * eb)) + (dTier96 * (up (tierWidth96 * eb)))) + (32 * mb)) + dTier96)) / ((3 * dTier96) * (up (1 * eb)))) + (((1 / ((3 * degree96) * b)) * (1 + (((up (tierWidth96 * eb)) + 1) / ((nb / dTier96) - 2)))) / ceiling95)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth96 * eb))) - (up (ceiling96 * eb))) - (up ((j + xi) * ((dTier96 * mb) / degree96)))) : Q) ≥ ((xi * ((dTier96 * mb) / degree96)) : Q) ∧
    ((15 * ((nb / dTier96) + (dTier96 * ((up (tierWidth96 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier96) + (3 * (up (tierWidth96 * eb)))) + (up (ceiling96 * eb)))) + (32 * dTier96)) : Q) ∧
    ((up (tierWidth96 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth96 * eb))) : Q) > ((up (ceiling96 * eb)) : Q) ∧
    ((up (ceiling95 * eb)) : Q) < ((up (ceiling96 * eb)) : Q) ∧
    (((4 * sqTier96) * eb) : Q) > (((2 * (up (tierWidth96 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling96 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier97 : Q := 28686967742535442102398345005231841477042135790976987090570089363678267145631355
theorem dTier97Bracket :
    ((((dTier97 - 2) ^ 3) * mb) : Q) < (((degree97 ^ 3) * nb) : Q) ∧
    (((degree97 ^ 3) * nb) : Q) ≤ (((dTier97 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier97 / 2))) + 1) : Q) = (dTier97 : Q) := by decide +kernel

def sqTier97 : Q := 5356021633874852274204115271499289795917
theorem sqrtTier97 :
    ((sqTier97 ^ 2) : Q) ≤ (dTier97 : Q) ∧
    (dTier97 : Q) < (((sqTier97 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier97 :
    ((2 * (((((nb / dTier97) + ((4 * sqTier97) * eb)) + (dTier97 * (up (tierWidth97 * eb)))) + (32 * mb)) + dTier97)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling97 * eb)) + 2) : Q) < ((nb / dTier97) : Q) ∧
    (((4 * sqTier97) * eb) : Q) < ((nb / dTier97) : Q) ∧
    ((((degree97 * (((((nb / dTier97) + ((4 * sqTier97) * eb)) + (dTier97 * (up (tierWidth97 * eb)))) + (32 * mb)) + dTier97)) / ((3 * dTier97) * (up (1 * eb)))) + (((1 / ((3 * degree97) * b)) * (1 + (((up (tierWidth97 * eb)) + 1) / ((nb / dTier97) - 2)))) / ceiling96)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth97 * eb))) - (up (ceiling97 * eb))) - (up ((j + xi) * ((dTier97 * mb) / degree97)))) : Q) ≥ ((xi * ((dTier97 * mb) / degree97)) : Q) ∧
    ((15 * ((nb / dTier97) + (dTier97 * ((up (tierWidth97 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier97) + (3 * (up (tierWidth97 * eb)))) + (up (ceiling97 * eb)))) + (32 * dTier97)) : Q) ∧
    ((up (tierWidth97 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth97 * eb))) : Q) > ((up (ceiling97 * eb)) : Q) ∧
    ((up (ceiling96 * eb)) : Q) < ((up (ceiling97 * eb)) : Q) ∧
    (((4 * sqTier97) * eb) : Q) > (((2 * (up (tierWidth97 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling97 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier98 : Q := 28686753938602702698912761908997421024735892294296805995294873547364566211807953
theorem dTier98Bracket :
    ((((dTier98 - 2) ^ 3) * mb) : Q) < (((degree98 ^ 3) * nb) : Q) ∧
    (((degree98 ^ 3) * nb) : Q) ≤ (((dTier98 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier98 / 2))) + 1) : Q) = (dTier98 : Q) := by decide +kernel

def sqTier98 : Q := 5356001674626577513511822936050744256240
theorem sqrtTier98 :
    ((sqTier98 ^ 2) : Q) ≤ (dTier98 : Q) ∧
    (dTier98 : Q) < (((sqTier98 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier98 :
    ((2 * (((((nb / dTier98) + ((4 * sqTier98) * eb)) + (dTier98 * (up (tierWidth98 * eb)))) + (32 * mb)) + dTier98)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling98 * eb)) + 2) : Q) < ((nb / dTier98) : Q) ∧
    (((4 * sqTier98) * eb) : Q) < ((nb / dTier98) : Q) ∧
    ((((degree98 * (((((nb / dTier98) + ((4 * sqTier98) * eb)) + (dTier98 * (up (tierWidth98 * eb)))) + (32 * mb)) + dTier98)) / ((3 * dTier98) * (up (1 * eb)))) + (((1 / ((3 * degree98) * b)) * (1 + (((up (tierWidth98 * eb)) + 1) / ((nb / dTier98) - 2)))) / ceiling97)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth98 * eb))) - (up (ceiling98 * eb))) - (up ((j + xi) * ((dTier98 * mb) / degree98)))) : Q) ≥ ((xi * ((dTier98 * mb) / degree98)) : Q) ∧
    ((15 * ((nb / dTier98) + (dTier98 * ((up (tierWidth98 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier98) + (3 * (up (tierWidth98 * eb)))) + (up (ceiling98 * eb)))) + (32 * dTier98)) : Q) ∧
    ((up (tierWidth98 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth98 * eb))) : Q) > ((up (ceiling98 * eb)) : Q) ∧
    ((up (ceiling97 * eb)) : Q) < ((up (ceiling98 * eb)) : Q) ∧
    (((4 * sqTier98) * eb) : Q) > (((2 * (up (tierWidth98 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling98 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier99 : Q := 28686474942399485748091057197813133098793229374576362240128101614642295250873869
theorem dTier99Bracket :
    ((((dTier99 - 2) ^ 3) * mb) : Q) < (((degree99 ^ 3) * nb) : Q) ∧
    (((degree99 ^ 3) * nb) : Q) ≤ (((dTier99 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier99 / 2))) + 1) : Q) = (dTier99 : Q) := by decide +kernel

def sqTier99 : Q := 5355975629369450906901667982291211817988
theorem sqrtTier99 :
    ((sqTier99 ^ 2) : Q) ≤ (dTier99 : Q) ∧
    (dTier99 : Q) < (((sqTier99 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier99 :
    ((2 * (((((nb / dTier99) + ((4 * sqTier99) * eb)) + (dTier99 * (up (tierWidth99 * eb)))) + (32 * mb)) + dTier99)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling99 * eb)) + 2) : Q) < ((nb / dTier99) : Q) ∧
    (((4 * sqTier99) * eb) : Q) < ((nb / dTier99) : Q) ∧
    ((((degree99 * (((((nb / dTier99) + ((4 * sqTier99) * eb)) + (dTier99 * (up (tierWidth99 * eb)))) + (32 * mb)) + dTier99)) / ((3 * dTier99) * (up (1 * eb)))) + (((1 / ((3 * degree99) * b)) * (1 + (((up (tierWidth99 * eb)) + 1) / ((nb / dTier99) - 2)))) / ceiling98)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth99 * eb))) - (up (ceiling99 * eb))) - (up ((j + xi) * ((dTier99 * mb) / degree99)))) : Q) ≥ ((xi * ((dTier99 * mb) / degree99)) : Q) ∧
    ((15 * ((nb / dTier99) + (dTier99 * ((up (tierWidth99 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier99) + (3 * (up (tierWidth99 * eb)))) + (up (ceiling99 * eb)))) + (32 * dTier99)) : Q) ∧
    ((up (tierWidth99 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth99 * eb))) : Q) > ((up (ceiling99 * eb)) : Q) ∧
    ((up (ceiling98 * eb)) : Q) < ((up (ceiling99 * eb)) : Q) ∧
    (((4 * sqTier99) * eb) : Q) > (((2 * (up (tierWidth99 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling99 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier100 : Q := 28686110885818803390026229131726386274722436329113890860420222612843981660398945
theorem dTier100Bracket :
    ((((dTier100 - 2) ^ 3) * mb) : Q) < (((degree100 ^ 3) * nb) : Q) ∧
    (((degree100 ^ 3) * nb) : Q) ≤ (((dTier100 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier100 / 2))) + 1) : Q) = (dTier100 : Q) := by decide +kernel

def sqTier100 : Q := 5355941643242465668419105993176003544196
theorem sqrtTier100 :
    ((sqTier100 ^ 2) : Q) ≤ (dTier100 : Q) ∧
    (dTier100 : Q) < (((sqTier100 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier100 :
    ((2 * (((((nb / dTier100) + ((4 * sqTier100) * eb)) + (dTier100 * (up (tierWidth100 * eb)))) + (32 * mb)) + dTier100)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling100 * eb)) + 2) : Q) < ((nb / dTier100) : Q) ∧
    (((4 * sqTier100) * eb) : Q) < ((nb / dTier100) : Q) ∧
    ((((degree100 * (((((nb / dTier100) + ((4 * sqTier100) * eb)) + (dTier100 * (up (tierWidth100 * eb)))) + (32 * mb)) + dTier100)) / ((3 * dTier100) * (up (1 * eb)))) + (((1 / ((3 * degree100) * b)) * (1 + (((up (tierWidth100 * eb)) + 1) / ((nb / dTier100) - 2)))) / ceiling99)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth100 * eb))) - (up (ceiling100 * eb))) - (up ((j + xi) * ((dTier100 * mb) / degree100)))) : Q) ≥ ((xi * ((dTier100 * mb) / degree100)) : Q) ∧
    ((15 * ((nb / dTier100) + (dTier100 * ((up (tierWidth100 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier100) + (3 * (up (tierWidth100 * eb)))) + (up (ceiling100 * eb)))) + (32 * dTier100)) : Q) ∧
    ((up (tierWidth100 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth100 * eb))) : Q) > ((up (ceiling100 * eb)) : Q) ∧
    ((up (ceiling99 * eb)) : Q) < ((up (ceiling100 * eb)) : Q) ∧
    (((4 * sqTier100) * eb) : Q) > (((2 * (up (tierWidth100 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling100 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier101 : Q := 28685635852791607644821103835284172153403401458379458306932115150346409917738679
theorem dTier101Bracket :
    ((((dTier101 - 2) ^ 3) * mb) : Q) < (((degree101 ^ 3) * nb) : Q) ∧
    (((degree101 ^ 3) * nb) : Q) ≤ (((dTier101 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier101 / 2))) + 1) : Q) = (dTier101 : Q) := by decide +kernel

def sqTier101 : Q := 5355897296699368902567170042071524103581
theorem sqrtTier101 :
    ((sqTier101 ^ 2) : Q) ≤ (dTier101 : Q) ∧
    (dTier101 : Q) < (((sqTier101 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier101 :
    ((2 * (((((nb / dTier101) + ((4 * sqTier101) * eb)) + (dTier101 * (up (tierWidth101 * eb)))) + (32 * mb)) + dTier101)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling101 * eb)) + 2) : Q) < ((nb / dTier101) : Q) ∧
    (((4 * sqTier101) * eb) : Q) < ((nb / dTier101) : Q) ∧
    ((((degree101 * (((((nb / dTier101) + ((4 * sqTier101) * eb)) + (dTier101 * (up (tierWidth101 * eb)))) + (32 * mb)) + dTier101)) / ((3 * dTier101) * (up (1 * eb)))) + (((1 / ((3 * degree101) * b)) * (1 + (((up (tierWidth101 * eb)) + 1) / ((nb / dTier101) - 2)))) / ceiling100)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth101 * eb))) - (up (ceiling101 * eb))) - (up ((j + xi) * ((dTier101 * mb) / degree101)))) : Q) ≥ ((xi * ((dTier101 * mb) / degree101)) : Q) ∧
    ((15 * ((nb / dTier101) + (dTier101 * ((up (tierWidth101 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier101) + (3 * (up (tierWidth101 * eb)))) + (up (ceiling101 * eb)))) + (32 * dTier101)) : Q) ∧
    ((up (tierWidth101 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth101 * eb))) : Q) > ((up (ceiling101 * eb)) : Q) ∧
    ((up (ceiling100 * eb)) : Q) < ((up (ceiling101 * eb)) : Q) ∧
    (((4 * sqTier101) * eb) : Q) > (((2 * (up (tierWidth101 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling101 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier102 : Q := 28685016043225603266880570289060793254059583852488758129506711896046599003922319
theorem dTier102Bracket :
    ((((dTier102 - 2) ^ 3) * mb) : Q) < (((degree102 ^ 3) * nb) : Q) ∧
    (((degree102 ^ 3) * nb) : Q) ≤ (((dTier102 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier102 / 2))) + 1) : Q) = (dTier102 : Q) := by decide +kernel

def sqTier102 : Q := 5355839434040718445376653565420059018701
theorem sqrtTier102 :
    ((sqTier102 ^ 2) : Q) ≤ (dTier102 : Q) ∧
    (dTier102 : Q) < (((sqTier102 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier102 :
    ((2 * (((((nb / dTier102) + ((4 * sqTier102) * eb)) + (dTier102 * (up (tierWidth102 * eb)))) + (32 * mb)) + dTier102)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling102 * eb)) + 2) : Q) < ((nb / dTier102) : Q) ∧
    (((4 * sqTier102) * eb) : Q) < ((nb / dTier102) : Q) ∧
    ((((degree102 * (((((nb / dTier102) + ((4 * sqTier102) * eb)) + (dTier102 * (up (tierWidth102 * eb)))) + (32 * mb)) + dTier102)) / ((3 * dTier102) * (up (1 * eb)))) + (((1 / ((3 * degree102) * b)) * (1 + (((up (tierWidth102 * eb)) + 1) / ((nb / dTier102) - 2)))) / ceiling101)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth102 * eb))) - (up (ceiling102 * eb))) - (up ((j + xi) * ((dTier102 * mb) / degree102)))) : Q) ≥ ((xi * ((dTier102 * mb) / degree102)) : Q) ∧
    ((15 * ((nb / dTier102) + (dTier102 * ((up (tierWidth102 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier102) + (3 * (up (tierWidth102 * eb)))) + (up (ceiling102 * eb)))) + (32 * dTier102)) : Q) ∧
    ((up (tierWidth102 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth102 * eb))) : Q) > ((up (ceiling102 * eb)) : Q) ∧
    ((up (ceiling101 * eb)) : Q) < ((up (ceiling102 * eb)) : Q) ∧
    (((4 * sqTier102) * eb) : Q) > (((2 * (up (tierWidth102 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling102 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier103 : Q := 28684207383040097928176626400916045005926074497202720774288303978681695225414769
theorem dTier103Bracket :
    ((((dTier103 - 2) ^ 3) * mb) : Q) < (((degree103 ^ 3) * nb) : Q) ∧
    (((degree103 ^ 3) * nb) : Q) ≤ (((dTier103 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier103 / 2))) + 1) : Q) = (dTier103 : Q) := by decide +kernel

def sqTier103 : Q := 5355763940190054523588702611767791644719
theorem sqrtTier103 :
    ((sqTier103 ^ 2) : Q) ≤ (dTier103 : Q) ∧
    (dTier103 : Q) < (((sqTier103 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier103 :
    ((2 * (((((nb / dTier103) + ((4 * sqTier103) * eb)) + (dTier103 * (up (tierWidth103 * eb)))) + (32 * mb)) + dTier103)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling103 * eb)) + 2) : Q) < ((nb / dTier103) : Q) ∧
    (((4 * sqTier103) * eb) : Q) < ((nb / dTier103) : Q) ∧
    ((((degree103 * (((((nb / dTier103) + ((4 * sqTier103) * eb)) + (dTier103 * (up (tierWidth103 * eb)))) + (32 * mb)) + dTier103)) / ((3 * dTier103) * (up (1 * eb)))) + (((1 / ((3 * degree103) * b)) * (1 + (((up (tierWidth103 * eb)) + 1) / ((nb / dTier103) - 2)))) / ceiling102)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth103 * eb))) - (up (ceiling103 * eb))) - (up ((j + xi) * ((dTier103 * mb) / degree103)))) : Q) ≥ ((xi * ((dTier103 * mb) / degree103)) : Q) ∧
    ((15 * ((nb / dTier103) + (dTier103 * ((up (tierWidth103 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier103) + (3 * (up (tierWidth103 * eb)))) + (up (ceiling103 * eb)))) + (32 * dTier103)) : Q) ∧
    ((up (tierWidth103 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth103 * eb))) : Q) > ((up (ceiling103 * eb)) : Q) ∧
    ((up (ceiling102 * eb)) : Q) < ((up (ceiling103 * eb)) : Q) ∧
    (((4 * sqTier103) * eb) : Q) > (((2 * (up (tierWidth103 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling103 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier104 : Q := 28683152415651751495800041000566376382320056669281792915230662004878958750693891
theorem dTier104Bracket :
    ((((dTier104 - 2) ^ 3) * mb) : Q) < (((degree104 ^ 3) * nb) : Q) ∧
    (((degree104 ^ 3) * nb) : Q) ≤ (((dTier104 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier104 / 2))) + 1) : Q) = (dTier104 : Q) := by decide +kernel

def sqTier104 : Q := 5355665450310703592931061841988851768186
theorem sqrtTier104 :
    ((sqTier104 ^ 2) : Q) ≤ (dTier104 : Q) ∧
    (dTier104 : Q) < (((sqTier104 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier104 :
    ((2 * (((((nb / dTier104) + ((4 * sqTier104) * eb)) + (dTier104 * (up (tierWidth104 * eb)))) + (32 * mb)) + dTier104)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling104 * eb)) + 2) : Q) < ((nb / dTier104) : Q) ∧
    (((4 * sqTier104) * eb) : Q) < ((nb / dTier104) : Q) ∧
    ((((degree104 * (((((nb / dTier104) + ((4 * sqTier104) * eb)) + (dTier104 * (up (tierWidth104 * eb)))) + (32 * mb)) + dTier104)) / ((3 * dTier104) * (up (1 * eb)))) + (((1 / ((3 * degree104) * b)) * (1 + (((up (tierWidth104 * eb)) + 1) / ((nb / dTier104) - 2)))) / ceiling103)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth104 * eb))) - (up (ceiling104 * eb))) - (up ((j + xi) * ((dTier104 * mb) / degree104)))) : Q) ≥ ((xi * ((dTier104 * mb) / degree104)) : Q) ∧
    ((15 * ((nb / dTier104) + (dTier104 * ((up (tierWidth104 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier104) + (3 * (up (tierWidth104 * eb)))) + (up (ceiling104 * eb)))) + (32 * dTier104)) : Q) ∧
    ((up (tierWidth104 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth104 * eb))) : Q) > ((up (ceiling104 * eb)) : Q) ∧
    ((up (ceiling103 * eb)) : Q) < ((up (ceiling104 * eb)) : Q) ∧
    (((4 * sqTier104) * eb) : Q) > (((2 * (up (tierWidth104 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling104 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier105 : Q := 28681776263058909899167755037989866512403796014082557161173250036301501023333541
theorem dTier105Bracket :
    ((((dTier105 - 2) ^ 3) * mb) : Q) < (((degree105 ^ 3) * nb) : Q) ∧
    (((degree105 ^ 3) * nb) : Q) ≤ (((dTier105 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier105 / 2))) + 1) : Q) = (dTier105 : Q) := by decide +kernel

def sqTier105 : Q := 5355536972429460307998347890207024293843
theorem sqrtTier105 :
    ((sqTier105 ^ 2) : Q) ≤ (dTier105 : Q) ∧
    (dTier105 : Q) < (((sqTier105 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier105 :
    ((2 * (((((nb / dTier105) + ((4 * sqTier105) * eb)) + (dTier105 * (up (tierWidth105 * eb)))) + (32 * mb)) + dTier105)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling105 * eb)) + 2) : Q) < ((nb / dTier105) : Q) ∧
    (((4 * sqTier105) * eb) : Q) < ((nb / dTier105) : Q) ∧
    ((((degree105 * (((((nb / dTier105) + ((4 * sqTier105) * eb)) + (dTier105 * (up (tierWidth105 * eb)))) + (32 * mb)) + dTier105)) / ((3 * dTier105) * (up (1 * eb)))) + (((1 / ((3 * degree105) * b)) * (1 + (((up (tierWidth105 * eb)) + 1) / ((nb / dTier105) - 2)))) / ceiling104)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth105 * eb))) - (up (ceiling105 * eb))) - (up ((j + xi) * ((dTier105 * mb) / degree105)))) : Q) ≥ ((xi * ((dTier105 * mb) / degree105)) : Q) ∧
    ((15 * ((nb / dTier105) + (dTier105 * ((up (tierWidth105 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier105) + (3 * (up (tierWidth105 * eb)))) + (up (ceiling105 * eb)))) + (32 * dTier105)) : Q) ∧
    ((up (tierWidth105 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth105 * eb))) : Q) > ((up (ceiling105 * eb)) : Q) ∧
    ((up (ceiling104 * eb)) : Q) < ((up (ceiling105 * eb)) : Q) ∧
    (((4 * sqTier105) * eb) : Q) > (((2 * (up (tierWidth105 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling105 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier106 : Q := 28679981385162840039421191171832059940321299801611461188394504354705340866525109
theorem dTier106Bracket :
    ((((dTier106 - 2) ^ 3) * mb) : Q) < (((degree106 ^ 3) * nb) : Q) ∧
    (((degree106 ^ 3) * nb) : Q) ≤ (((dTier106 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier106 / 2))) + 1) : Q) = (dTier106 : Q) := by decide +kernel

def sqTier106 : Q := 5355369397638489702861996810933643515543
theorem sqrtTier106 :
    ((sqTier106 ^ 2) : Q) ≤ (dTier106 : Q) ∧
    (dTier106 : Q) < (((sqTier106 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier106 :
    ((2 * (((((nb / dTier106) + ((4 * sqTier106) * eb)) + (dTier106 * (up (tierWidth106 * eb)))) + (32 * mb)) + dTier106)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling106 * eb)) + 2) : Q) < ((nb / dTier106) : Q) ∧
    (((4 * sqTier106) * eb) : Q) < ((nb / dTier106) : Q) ∧
    ((((degree106 * (((((nb / dTier106) + ((4 * sqTier106) * eb)) + (dTier106 * (up (tierWidth106 * eb)))) + (32 * mb)) + dTier106)) / ((3 * dTier106) * (up (1 * eb)))) + (((1 / ((3 * degree106) * b)) * (1 + (((up (tierWidth106 * eb)) + 1) / ((nb / dTier106) - 2)))) / ceiling105)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth106 * eb))) - (up (ceiling106 * eb))) - (up ((j + xi) * ((dTier106 * mb) / degree106)))) : Q) ≥ ((xi * ((dTier106 * mb) / degree106)) : Q) ∧
    ((15 * ((nb / dTier106) + (dTier106 * ((up (tierWidth106 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier106) + (3 * (up (tierWidth106 * eb)))) + (up (ceiling106 * eb)))) + (32 * dTier106)) : Q) ∧
    ((up (tierWidth106 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth106 * eb))) : Q) > ((up (ceiling106 * eb)) : Q) ∧
    ((up (ceiling105 * eb)) : Q) < ((up (ceiling106 * eb)) : Q) ∧
    (((4 * sqTier106) * eb) : Q) > (((2 * (up (tierWidth106 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling106 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier107 : Q := 28677640791847614545530067739496939029794707233120971466505090722621765171443975
theorem dTier107Bracket :
    ((((dTier107 - 2) ^ 3) * mb) : Q) < (((degree107 ^ 3) * nb) : Q) ∧
    (((degree107 ^ 3) * nb) : Q) ≤ (((dTier107 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier107 / 2))) + 1) : Q) = (dTier107 : Q) := by decide +kernel

def sqTier107 : Q := 5355150865460992271252992408958206492883
theorem sqrtTier107 :
    ((sqTier107 ^ 2) : Q) ≤ (dTier107 : Q) ∧
    (dTier107 : Q) < (((sqTier107 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier107 :
    ((2 * (((((nb / dTier107) + ((4 * sqTier107) * eb)) + (dTier107 * (up (tierWidth107 * eb)))) + (32 * mb)) + dTier107)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling107 * eb)) + 2) : Q) < ((nb / dTier107) : Q) ∧
    (((4 * sqTier107) * eb) : Q) < ((nb / dTier107) : Q) ∧
    ((((degree107 * (((((nb / dTier107) + ((4 * sqTier107) * eb)) + (dTier107 * (up (tierWidth107 * eb)))) + (32 * mb)) + dTier107)) / ((3 * dTier107) * (up (1 * eb)))) + (((1 / ((3 * degree107) * b)) * (1 + (((up (tierWidth107 * eb)) + 1) / ((nb / dTier107) - 2)))) / ceiling106)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth107 * eb))) - (up (ceiling107 * eb))) - (up ((j + xi) * ((dTier107 * mb) / degree107)))) : Q) ≥ ((xi * ((dTier107 * mb) / degree107)) : Q) ∧
    ((15 * ((nb / dTier107) + (dTier107 * ((up (tierWidth107 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier107) + (3 * (up (tierWidth107 * eb)))) + (up (ceiling107 * eb)))) + (32 * dTier107)) : Q) ∧
    ((up (tierWidth107 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth107 * eb))) : Q) > ((up (ceiling107 * eb)) : Q) ∧
    ((up (ceiling106 * eb)) : Q) < ((up (ceiling107 * eb)) : Q) ∧
    (((4 * sqTier107) * eb) : Q) > (((2 * (up (tierWidth107 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling107 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier108 : Q := 28674589271593305756796871485554326900446291218270758228140516151051149237697771
theorem dTier108Bracket :
    ((((dTier108 - 2) ^ 3) * mb) : Q) < (((degree108 ^ 3) * nb) : Q) ∧
    (((degree108 ^ 3) * nb) : Q) ≤ (((dTier108 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier108 / 2))) + 1) : Q) = (dTier108 : Q) := by decide +kernel

def sqTier108 : Q := 5354865943382084869276706245848975607116
theorem sqrtTier108 :
    ((sqTier108 ^ 2) : Q) ≤ (dTier108 : Q) ∧
    (dTier108 : Q) < (((sqTier108 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier108 :
    ((2 * (((((nb / dTier108) + ((4 * sqTier108) * eb)) + (dTier108 * (up (tierWidth108 * eb)))) + (32 * mb)) + dTier108)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling108 * eb)) + 2) : Q) < ((nb / dTier108) : Q) ∧
    (((4 * sqTier108) * eb) : Q) < ((nb / dTier108) : Q) ∧
    ((((degree108 * (((((nb / dTier108) + ((4 * sqTier108) * eb)) + (dTier108 * (up (tierWidth108 * eb)))) + (32 * mb)) + dTier108)) / ((3 * dTier108) * (up (1 * eb)))) + (((1 / ((3 * degree108) * b)) * (1 + (((up (tierWidth108 * eb)) + 1) / ((nb / dTier108) - 2)))) / ceiling107)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth108 * eb))) - (up (ceiling108 * eb))) - (up ((j + xi) * ((dTier108 * mb) / degree108)))) : Q) ≥ ((xi * ((dTier108 * mb) / degree108)) : Q) ∧
    ((15 * ((nb / dTier108) + (dTier108 * ((up (tierWidth108 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier108) + (3 * (up (tierWidth108 * eb)))) + (up (ceiling108 * eb)))) + (32 * dTier108)) : Q) ∧
    ((up (tierWidth108 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth108 * eb))) : Q) > ((up (ceiling108 * eb)) : Q) ∧
    ((up (ceiling107 * eb)) : Q) < ((up (ceiling108 * eb)) : Q) ∧
    (((4 * sqTier108) * eb) : Q) > (((2 * (up (tierWidth108 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling108 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier109 : Q := 28670612092016469777486000672622464588593387514466621088848270811489331695799601
theorem dTier109Bracket :
    ((((dTier109 - 2) ^ 3) * mb) : Q) < (((degree109 ^ 3) * nb) : Q) ∧
    (((degree109 ^ 3) * nb) : Q) ≤ (((dTier109 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier109 / 2))) + 1) : Q) = (dTier109 : Q) := by decide +kernel

def sqTier109 : Q := 5354494569239609358396249783178312353623
theorem sqrtTier109 :
    ((sqTier109 ^ 2) : Q) ≤ (dTier109 : Q) ∧
    (dTier109 : Q) < (((sqTier109 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier109 :
    ((2 * (((((nb / dTier109) + ((4 * sqTier109) * eb)) + (dTier109 * (up (tierWidth109 * eb)))) + (32 * mb)) + dTier109)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling109 * eb)) + 2) : Q) < ((nb / dTier109) : Q) ∧
    (((4 * sqTier109) * eb) : Q) < ((nb / dTier109) : Q) ∧
    ((((degree109 * (((((nb / dTier109) + ((4 * sqTier109) * eb)) + (dTier109 * (up (tierWidth109 * eb)))) + (32 * mb)) + dTier109)) / ((3 * dTier109) * (up (1 * eb)))) + (((1 / ((3 * degree109) * b)) * (1 + (((up (tierWidth109 * eb)) + 1) / ((nb / dTier109) - 2)))) / ceiling108)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth109 * eb))) - (up (ceiling109 * eb))) - (up ((j + xi) * ((dTier109 * mb) / degree109)))) : Q) ≥ ((xi * ((dTier109 * mb) / degree109)) : Q) ∧
    ((15 * ((nb / dTier109) + (dTier109 * ((up (tierWidth109 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier109) + (3 * (up (tierWidth109 * eb)))) + (up (ceiling109 * eb)))) + (32 * dTier109)) : Q) ∧
    ((up (tierWidth109 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth109 * eb))) : Q) > ((up (ceiling109 * eb)) : Q) ∧
    ((up (ceiling108 * eb)) : Q) < ((up (ceiling109 * eb)) : Q) ∧
    (((4 * sqTier109) * eb) : Q) > (((2 * (up (tierWidth109 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling109 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier110 : Q := 28665430503110106540916784993947335195876206873647858224624548500970626423042151
theorem dTier110Bracket :
    ((((dTier110 - 2) ^ 3) * mb) : Q) < (((degree110 ^ 3) * nb) : Q) ∧
    (((degree110 ^ 3) * nb) : Q) ≤ (((dTier110 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier110 / 2))) + 1) : Q) = (dTier110 : Q) := by decide +kernel

def sqTier110 : Q := 5354010693219626596463780087567437278539
theorem sqrtTier110 :
    ((sqTier110 ^ 2) : Q) ≤ (dTier110 : Q) ∧
    (dTier110 : Q) < (((sqTier110 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier110 :
    ((2 * (((((nb / dTier110) + ((4 * sqTier110) * eb)) + (dTier110 * (up (tierWidth110 * eb)))) + (32 * mb)) + dTier110)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling110 * eb)) + 2) : Q) < ((nb / dTier110) : Q) ∧
    (((4 * sqTier110) * eb) : Q) < ((nb / dTier110) : Q) ∧
    ((((degree110 * (((((nb / dTier110) + ((4 * sqTier110) * eb)) + (dTier110 * (up (tierWidth110 * eb)))) + (32 * mb)) + dTier110)) / ((3 * dTier110) * (up (1 * eb)))) + (((1 / ((3 * degree110) * b)) * (1 + (((up (tierWidth110 * eb)) + 1) / ((nb / dTier110) - 2)))) / ceiling109)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth110 * eb))) - (up (ceiling110 * eb))) - (up ((j + xi) * ((dTier110 * mb) / degree110)))) : Q) ≥ ((xi * ((dTier110 * mb) / degree110)) : Q) ∧
    ((15 * ((nb / dTier110) + (dTier110 * ((up (tierWidth110 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier110) + (3 * (up (tierWidth110 * eb)))) + (up (ceiling110 * eb)))) + (32 * dTier110)) : Q) ∧
    ((up (tierWidth110 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth110 * eb))) : Q) > ((up (ceiling110 * eb)) : Q) ∧
    ((up (ceiling109 * eb)) : Q) < ((up (ceiling110 * eb)) : Q) ∧
    (((4 * sqTier110) * eb) : Q) > (((2 * (up (tierWidth110 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling110 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier111 : Q := 28658683239319998052224100467428652784946732350359950265630218832643765341489401
theorem dTier111Bracket :
    ((((dTier111 - 2) ^ 3) * mb) : Q) < (((degree111 ^ 3) * nb) : Q) ∧
    (((degree111 ^ 3) * nb) : Q) ≤ (((dTier111 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier111 / 2))) + 1) : Q) = (dTier111 : Q) := by decide +kernel

def sqTier111 : Q := 5353380543107317534591766402491461908255
theorem sqrtTier111 :
    ((sqTier111 ^ 2) : Q) ≤ (dTier111 : Q) ∧
    (dTier111 : Q) < (((sqTier111 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier111 :
    ((2 * (((((nb / dTier111) + ((4 * sqTier111) * eb)) + (dTier111 * (up (tierWidth111 * eb)))) + (32 * mb)) + dTier111)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling111 * eb)) + 2) : Q) < ((nb / dTier111) : Q) ∧
    (((4 * sqTier111) * eb) : Q) < ((nb / dTier111) : Q) ∧
    ((((degree111 * (((((nb / dTier111) + ((4 * sqTier111) * eb)) + (dTier111 * (up (tierWidth111 * eb)))) + (32 * mb)) + dTier111)) / ((3 * dTier111) * (up (1 * eb)))) + (((1 / ((3 * degree111) * b)) * (1 + (((up (tierWidth111 * eb)) + 1) / ((nb / dTier111) - 2)))) / ceiling110)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth111 * eb))) - (up (ceiling111 * eb))) - (up ((j + xi) * ((dTier111 * mb) / degree111)))) : Q) ≥ ((xi * ((dTier111 * mb) / degree111)) : Q) ∧
    ((15 * ((nb / dTier111) + (dTier111 * ((up (tierWidth111 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier111) + (3 * (up (tierWidth111 * eb)))) + (up (ceiling111 * eb)))) + (32 * dTier111)) : Q) ∧
    ((up (tierWidth111 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth111 * eb))) : Q) > ((up (ceiling111 * eb)) : Q) ∧
    ((up (ceiling110 * eb)) : Q) < ((up (ceiling111 * eb)) : Q) ∧
    (((4 * sqTier111) * eb) : Q) > (((2 * (up (tierWidth111 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling111 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier112 : Q := 28649903087170133778614005409319912682139200711602521296927206378891496847649709
theorem dTier112Bracket :
    ((((dTier112 - 2) ^ 3) * mb) : Q) < (((degree112 ^ 3) * nb) : Q) ∧
    (((degree112 ^ 3) * nb) : Q) ≤ (((dTier112 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier112 / 2))) + 1) : Q) = (dTier112 : Q) := by decide +kernel

def sqTier112 : Q := 5352560423495482015165707451367078414511
theorem sqrtTier112 :
    ((sqTier112 ^ 2) : Q) ≤ (dTier112 : Q) ∧
    (dTier112 : Q) < (((sqTier112 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier112 :
    ((2 * (((((nb / dTier112) + ((4 * sqTier112) * eb)) + (dTier112 * (up (tierWidth112 * eb)))) + (32 * mb)) + dTier112)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling112 * eb)) + 2) : Q) < ((nb / dTier112) : Q) ∧
    (((4 * sqTier112) * eb) : Q) < ((nb / dTier112) : Q) ∧
    ((((degree112 * (((((nb / dTier112) + ((4 * sqTier112) * eb)) + (dTier112 * (up (tierWidth112 * eb)))) + (32 * mb)) + dTier112)) / ((3 * dTier112) * (up (1 * eb)))) + (((1 / ((3 * degree112) * b)) * (1 + (((up (tierWidth112 * eb)) + 1) / ((nb / dTier112) - 2)))) / ceiling111)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth112 * eb))) - (up (ceiling112 * eb))) - (up ((j + xi) * ((dTier112 * mb) / degree112)))) : Q) ≥ ((xi * ((dTier112 * mb) / degree112)) : Q) ∧
    ((15 * ((nb / dTier112) + (dTier112 * ((up (tierWidth112 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier112) + (3 * (up (tierWidth112 * eb)))) + (up (ceiling112 * eb)))) + (32 * dTier112)) : Q) ∧
    ((up (tierWidth112 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth112 * eb))) : Q) > ((up (ceiling112 * eb)) : Q) ∧
    ((up (ceiling111 * eb)) : Q) < ((up (ceiling112 * eb)) : Q) ∧
    (((4 * sqTier112) * eb) : Q) > (((2 * (up (tierWidth112 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling112 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier113 : Q := 28638487491999512967379130412709065154928262246368193477229514054341046656157747
theorem dTier113Bracket :
    ((((dTier113 - 2) ^ 3) * mb) : Q) < (((degree113 ^ 3) * nb) : Q) ∧
    (((degree113 ^ 3) * nb) : Q) ≤ (((dTier113 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier113 / 2))) + 1) : Q) = (dTier113 : Q) := by decide +kernel

def sqTier113 : Q := 5351493949543390165578963036276912764007
theorem sqrtTier113 :
    ((sqTier113 ^ 2) : Q) ≤ (dTier113 : Q) ∧
    (dTier113 : Q) < (((sqTier113 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier113 :
    ((2 * (((((nb / dTier113) + ((4 * sqTier113) * eb)) + (dTier113 * (up (tierWidth113 * eb)))) + (32 * mb)) + dTier113)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling113 * eb)) + 2) : Q) < ((nb / dTier113) : Q) ∧
    (((4 * sqTier113) * eb) : Q) < ((nb / dTier113) : Q) ∧
    ((((degree113 * (((((nb / dTier113) + ((4 * sqTier113) * eb)) + (dTier113 * (up (tierWidth113 * eb)))) + (32 * mb)) + dTier113)) / ((3 * dTier113) * (up (1 * eb)))) + (((1 / ((3 * degree113) * b)) * (1 + (((up (tierWidth113 * eb)) + 1) / ((nb / dTier113) - 2)))) / ceiling112)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth113 * eb))) - (up (ceiling113 * eb))) - (up ((j + xi) * ((dTier113 * mb) / degree113)))) : Q) ≥ ((xi * ((dTier113 * mb) / degree113)) : Q) ∧
    ((15 * ((nb / dTier113) + (dTier113 * ((up (tierWidth113 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier113) + (3 * (up (tierWidth113 * eb)))) + (up (ceiling113 * eb)))) + (32 * dTier113)) : Q) ∧
    ((up (tierWidth113 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth113 * eb))) : Q) > ((up (ceiling113 * eb)) : Q) ∧
    ((up (ceiling112 * eb)) : Q) < ((up (ceiling113 * eb)) : Q) ∧
    (((4 * sqTier113) * eb) : Q) > (((2 * (up (tierWidth113 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling113 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier114 : Q := 28623662178189098300880934275246199726590049158094966637019409629515562381997459
theorem dTier114Bracket :
    ((((dTier114 - 2) ^ 3) * mb) : Q) < (((degree114 ^ 3) * nb) : Q) ∧
    (((degree114 ^ 3) * nb) : Q) ≤ (((dTier114 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier114 / 2))) + 1) : Q) = (dTier114 : Q) := by decide +kernel

def sqTier114 : Q := 5350108613681510886872202381802455558283
theorem sqrtTier114 :
    ((sqTier114 ^ 2) : Q) ≤ (dTier114 : Q) ∧
    (dTier114 : Q) < (((sqTier114 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier114 :
    ((2 * (((((nb / dTier114) + ((4 * sqTier114) * eb)) + (dTier114 * (up (tierWidth114 * eb)))) + (32 * mb)) + dTier114)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling114 * eb)) + 2) : Q) < ((nb / dTier114) : Q) ∧
    (((4 * sqTier114) * eb) : Q) < ((nb / dTier114) : Q) ∧
    ((((degree114 * (((((nb / dTier114) + ((4 * sqTier114) * eb)) + (dTier114 * (up (tierWidth114 * eb)))) + (32 * mb)) + dTier114)) / ((3 * dTier114) * (up (1 * eb)))) + (((1 / ((3 * degree114) * b)) * (1 + (((up (tierWidth114 * eb)) + 1) / ((nb / dTier114) - 2)))) / ceiling113)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth114 * eb))) - (up (ceiling114 * eb))) - (up ((j + xi) * ((dTier114 * mb) / degree114)))) : Q) ≥ ((xi * ((dTier114 * mb) / degree114)) : Q) ∧
    ((15 * ((nb / dTier114) + (dTier114 * ((up (tierWidth114 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier114) + (3 * (up (tierWidth114 * eb)))) + (up (ceiling114 * eb)))) + (32 * dTier114)) : Q) ∧
    ((up (tierWidth114 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth114 * eb))) : Q) > ((up (ceiling114 * eb)) : Q) ∧
    ((up (ceiling113 * eb)) : Q) < ((up (ceiling114 * eb)) : Q) ∧
    (((4 * sqTier114) * eb) : Q) > (((2 * (up (tierWidth114 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling114 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier115 : Q := 28604436952519793485803228092757895532986642900609279701855281446348293906107733
theorem dTier115Bracket :
    ((((dTier115 - 2) ^ 3) * mb) : Q) < (((degree115 ^ 3) * nb) : Q) ∧
    (((degree115 ^ 3) * nb) : Q) ≤ (((dTier115 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier115 / 2))) + 1) : Q) = (dTier115 : Q) := by decide +kernel

def sqTier115 : Q := 5348311598300887469132898380510242538908
theorem sqrtTier115 :
    ((sqTier115 ^ 2) : Q) ≤ (dTier115 : Q) ∧
    (dTier115 : Q) < (((sqTier115 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier115 :
    ((2 * (((((nb / dTier115) + ((4 * sqTier115) * eb)) + (dTier115 * (up (tierWidth115 * eb)))) + (32 * mb)) + dTier115)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling115 * eb)) + 2) : Q) < ((nb / dTier115) : Q) ∧
    (((4 * sqTier115) * eb) : Q) < ((nb / dTier115) : Q) ∧
    ((((degree115 * (((((nb / dTier115) + ((4 * sqTier115) * eb)) + (dTier115 * (up (tierWidth115 * eb)))) + (32 * mb)) + dTier115)) / ((3 * dTier115) * (up (1 * eb)))) + (((1 / ((3 * degree115) * b)) * (1 + (((up (tierWidth115 * eb)) + 1) / ((nb / dTier115) - 2)))) / ceiling114)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth115 * eb))) - (up (ceiling115 * eb))) - (up ((j + xi) * ((dTier115 * mb) / degree115)))) : Q) ≥ ((xi * ((dTier115 * mb) / degree115)) : Q) ∧
    ((15 * ((nb / dTier115) + (dTier115 * ((up (tierWidth115 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier115) + (3 * (up (tierWidth115 * eb)))) + (up (ceiling115 * eb)))) + (32 * dTier115)) : Q) ∧
    ((up (tierWidth115 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth115 * eb))) : Q) > ((up (ceiling115 * eb)) : Q) ∧
    ((up (ceiling114 * eb)) : Q) < ((up (ceiling115 * eb)) : Q) ∧
    (((4 * sqTier115) * eb) : Q) > (((2 * (up (tierWidth115 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling115 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier116 : Q := 28579553415671850077626664201313531800937641925130554977401165601708542783840361
theorem dTier116Bracket :
    ((((dTier116 - 2) ^ 3) * mb) : Q) < (((degree116 ^ 3) * nb) : Q) ∧
    (((degree116 ^ 3) * nb) : Q) ≤ (((dTier116 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier116 / 2))) + 1) : Q) = (dTier116 : Q) := by decide +kernel

def sqTier116 : Q := 5345984793812254202381801211385024203550
theorem sqrtTier116 :
    ((sqTier116 ^ 2) : Q) ≤ (dTier116 : Q) ∧
    (dTier116 : Q) < (((sqTier116 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier116 :
    ((2 * (((((nb / dTier116) + ((4 * sqTier116) * eb)) + (dTier116 * (up (tierWidth116 * eb)))) + (32 * mb)) + dTier116)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling116 * eb)) + 2) : Q) < ((nb / dTier116) : Q) ∧
    (((4 * sqTier116) * eb) : Q) < ((nb / dTier116) : Q) ∧
    ((((degree116 * (((((nb / dTier116) + ((4 * sqTier116) * eb)) + (dTier116 * (up (tierWidth116 * eb)))) + (32 * mb)) + dTier116)) / ((3 * dTier116) * (up (1 * eb)))) + (((1 / ((3 * degree116) * b)) * (1 + (((up (tierWidth116 * eb)) + 1) / ((nb / dTier116) - 2)))) / ceiling115)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth116 * eb))) - (up (ceiling116 * eb))) - (up ((j + xi) * ((dTier116 * mb) / degree116)))) : Q) ≥ ((xi * ((dTier116 * mb) / degree116)) : Q) ∧
    ((15 * ((nb / dTier116) + (dTier116 * ((up (tierWidth116 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier116) + (3 * (up (tierWidth116 * eb)))) + (up (ceiling116 * eb)))) + (32 * dTier116)) : Q) ∧
    ((up (tierWidth116 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth116 * eb))) : Q) > ((up (ceiling116 * eb)) : Q) ∧
    ((up (ceiling115 * eb)) : Q) < ((up (ceiling116 * eb)) : Q) ∧
    (((4 * sqTier116) * eb) : Q) > (((2 * (up (tierWidth116 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling116 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier117 : Q := 28547425480403824088124069971097668994890061570436703203319086289680606490404459
theorem dTier117Bracket :
    ((((dTier117 - 2) ^ 3) * mb) : Q) < (((degree117 ^ 3) * nb) : Q) ∧
    (((degree117 ^ 3) * nb) : Q) ≤ (((dTier117 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier117 / 2))) + 1) : Q) = (dTier117 : Q) := by decide +kernel

def sqTier117 : Q := 5342979082909067882749542229599443295749
theorem sqrtTier117 :
    ((sqTier117 ^ 2) : Q) ≤ (dTier117 : Q) ∧
    (dTier117 : Q) < (((sqTier117 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier117 :
    ((2 * (((((nb / dTier117) + ((4 * sqTier117) * eb)) + (dTier117 * (up (tierWidth117 * eb)))) + (32 * mb)) + dTier117)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling117 * eb)) + 2) : Q) < ((nb / dTier117) : Q) ∧
    (((4 * sqTier117) * eb) : Q) < ((nb / dTier117) : Q) ∧
    ((((degree117 * (((((nb / dTier117) + ((4 * sqTier117) * eb)) + (dTier117 * (up (tierWidth117 * eb)))) + (32 * mb)) + dTier117)) / ((3 * dTier117) * (up (1 * eb)))) + (((1 / ((3 * degree117) * b)) * (1 + (((up (tierWidth117 * eb)) + 1) / ((nb / dTier117) - 2)))) / ceiling116)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth117 * eb))) - (up (ceiling117 * eb))) - (up ((j + xi) * ((dTier117 * mb) / degree117)))) : Q) ≥ ((xi * ((dTier117 * mb) / degree117)) : Q) ∧
    ((15 * ((nb / dTier117) + (dTier117 * ((up (tierWidth117 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier117) + (3 * (up (tierWidth117 * eb)))) + (up (ceiling117 * eb)))) + (32 * dTier117)) : Q) ∧
    ((up (tierWidth117 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth117 * eb))) : Q) > ((up (ceiling117 * eb)) : Q) ∧
    ((up (ceiling116 * eb)) : Q) < ((up (ceiling117 * eb)) : Q) ∧
    (((4 * sqTier117) * eb) : Q) > (((2 * (up (tierWidth117 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling117 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier118 : Q := 28506075761380777253441841670025744870862103466582882452066983312935636807539709
theorem dTier118Bracket :
    ((((dTier118 - 2) ^ 3) * mb) : Q) < (((degree118 ^ 3) * nb) : Q) ∧
    (((degree118 ^ 3) * nb) : Q) ≤ (((dTier118 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier118 / 2))) + 1) : Q) = (dTier118 : Q) := by decide +kernel

def sqTier118 : Q := 5339108142881241289593011530683301044300
theorem sqrtTier118 :
    ((sqTier118 ^ 2) : Q) ≤ (dTier118 : Q) ∧
    (dTier118 : Q) < (((sqTier118 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier118 :
    ((2 * (((((nb / dTier118) + ((4 * sqTier118) * eb)) + (dTier118 * (up (tierWidth118 * eb)))) + (32 * mb)) + dTier118)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling118 * eb)) + 2) : Q) < ((nb / dTier118) : Q) ∧
    (((4 * sqTier118) * eb) : Q) < ((nb / dTier118) : Q) ∧
    ((((degree118 * (((((nb / dTier118) + ((4 * sqTier118) * eb)) + (dTier118 * (up (tierWidth118 * eb)))) + (32 * mb)) + dTier118)) / ((3 * dTier118) * (up (1 * eb)))) + (((1 / ((3 * degree118) * b)) * (1 + (((up (tierWidth118 * eb)) + 1) / ((nb / dTier118) - 2)))) / ceiling117)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth118 * eb))) - (up (ceiling118 * eb))) - (up ((j + xi) * ((dTier118 * mb) / degree118)))) : Q) ≥ ((xi * ((dTier118 * mb) / degree118)) : Q) ∧
    ((15 * ((nb / dTier118) + (dTier118 * ((up (tierWidth118 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier118) + (3 * (up (tierWidth118 * eb)))) + (up (ceiling118 * eb)))) + (32 * dTier118)) : Q) ∧
    ((up (tierWidth118 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth118 * eb))) : Q) > ((up (ceiling118 * eb)) : Q) ∧
    ((up (ceiling117 * eb)) : Q) < ((up (ceiling118 * eb)) : Q) ∧
    (((4 * sqTier118) * eb) : Q) > (((2 * (up (tierWidth118 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling118 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier119 : Q := 28453074552201759291582633953768963452291769980882790277930338837051553999807505
theorem dTier119Bracket :
    ((((dTier119 - 2) ^ 3) * mb) : Q) < (((degree119 ^ 3) * nb) : Q) ∧
    (((degree119 ^ 3) * nb) : Q) ≤ (((dTier119 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier119 / 2))) + 1) : Q) = (dTier119 : Q) := by decide +kernel

def sqTier119 : Q := 5334142344576282423562048508586108249741
theorem sqrtTier119 :
    ((sqTier119 ^ 2) : Q) ≤ (dTier119 : Q) ∧
    (dTier119 : Q) < (((sqTier119 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier119 :
    ((2 * (((((nb / dTier119) + ((4 * sqTier119) * eb)) + (dTier119 * (up (tierWidth119 * eb)))) + (32 * mb)) + dTier119)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling119 * eb)) + 2) : Q) < ((nb / dTier119) : Q) ∧
    (((4 * sqTier119) * eb) : Q) < ((nb / dTier119) : Q) ∧
    ((((degree119 * (((((nb / dTier119) + ((4 * sqTier119) * eb)) + (dTier119 * (up (tierWidth119 * eb)))) + (32 * mb)) + dTier119)) / ((3 * dTier119) * (up (1 * eb)))) + (((1 / ((3 * degree119) * b)) * (1 + (((up (tierWidth119 * eb)) + 1) / ((nb / dTier119) - 2)))) / ceiling118)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth119 * eb))) - (up (ceiling119 * eb))) - (up ((j + xi) * ((dTier119 * mb) / degree119)))) : Q) ≥ ((xi * ((dTier119 * mb) / degree119)) : Q) ∧
    ((15 * ((nb / dTier119) + (dTier119 * ((up (tierWidth119 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier119) + (3 * (up (tierWidth119 * eb)))) + (up (ceiling119 * eb)))) + (32 * dTier119)) : Q) ∧
    ((up (tierWidth119 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth119 * eb))) : Q) > ((up (ceiling119 * eb)) : Q) ∧
    ((up (ceiling118 * eb)) : Q) < ((up (ceiling119 * eb)) : Q) ∧
    (((4 * sqTier119) * eb) : Q) > (((2 * (up (tierWidth119 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling119 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier120 : Q := 28385493775164742450051302366635977720329462143267394320401837194173004038763499
theorem dTier120Bracket :
    ((((dTier120 - 2) ^ 3) * mb) : Q) < (((degree120 ^ 3) * nb) : Q) ∧
    (((degree120 ^ 3) * nb) : Q) ≤ (((dTier120 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier120 / 2))) + 1) : Q) = (dTier120 : Q) := by decide +kernel

def sqTier120 : Q := 5327803841656029142329390813907270278023
theorem sqrtTier120 :
    ((sqTier120 ^ 2) : Q) ≤ (dTier120 : Q) ∧
    (dTier120 : Q) < (((sqTier120 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier120 :
    ((2 * (((((nb / dTier120) + ((4 * sqTier120) * eb)) + (dTier120 * (up (tierWidth120 * eb)))) + (32 * mb)) + dTier120)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling120 * eb)) + 2) : Q) < ((nb / dTier120) : Q) ∧
    (((4 * sqTier120) * eb) : Q) < ((nb / dTier120) : Q) ∧
    ((((degree120 * (((((nb / dTier120) + ((4 * sqTier120) * eb)) + (dTier120 * (up (tierWidth120 * eb)))) + (32 * mb)) + dTier120)) / ((3 * dTier120) * (up (1 * eb)))) + (((1 / ((3 * degree120) * b)) * (1 + (((up (tierWidth120 * eb)) + 1) / ((nb / dTier120) - 2)))) / ceiling119)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth120 * eb))) - (up (ceiling120 * eb))) - (up ((j + xi) * ((dTier120 * mb) / degree120)))) : Q) ≥ ((xi * ((dTier120 * mb) / degree120)) : Q) ∧
    ((15 * ((nb / dTier120) + (dTier120 * ((up (tierWidth120 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier120) + (3 * (up (tierWidth120 * eb)))) + (up (ceiling120 * eb)))) + (32 * dTier120)) : Q) ∧
    ((up (tierWidth120 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth120 * eb))) : Q) > ((up (ceiling120 * eb)) : Q) ∧
    ((up (ceiling119 * eb)) : Q) < ((up (ceiling120 * eb)) : Q) ∧
    (((4 * sqTier120) * eb) : Q) > (((2 * (up (tierWidth120 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling120 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier121 : Q := 28299896324961653039688978837383283290315077498890827603630509222520294043069393
theorem dTier121Bracket :
    ((((dTier121 - 2) ^ 3) * mb) : Q) < (((degree121 ^ 3) * nb) : Q) ∧
    (((degree121 ^ 3) * nb) : Q) ≤ (((dTier121 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier121 / 2))) + 1) : Q) = (dTier121 : Q) := by decide +kernel

def sqTier121 : Q := 5319764686991488821908571986920178156192
theorem sqrtTier121 :
    ((sqTier121 ^ 2) : Q) ≤ (dTier121 : Q) ∧
    (dTier121 : Q) < (((sqTier121 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier121 :
    ((2 * (((((nb / dTier121) + ((4 * sqTier121) * eb)) + (dTier121 * (up (tierWidth121 * eb)))) + (32 * mb)) + dTier121)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling121 * eb)) + 2) : Q) < ((nb / dTier121) : Q) ∧
    (((4 * sqTier121) * eb) : Q) < ((nb / dTier121) : Q) ∧
    ((((degree121 * (((((nb / dTier121) + ((4 * sqTier121) * eb)) + (dTier121 * (up (tierWidth121 * eb)))) + (32 * mb)) + dTier121)) / ((3 * dTier121) * (up (1 * eb)))) + (((1 / ((3 * degree121) * b)) * (1 + (((up (tierWidth121 * eb)) + 1) / ((nb / dTier121) - 2)))) / ceiling120)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth121 * eb))) - (up (ceiling121 * eb))) - (up ((j + xi) * ((dTier121 * mb) / degree121)))) : Q) ≥ ((xi * ((dTier121 * mb) / degree121)) : Q) ∧
    ((15 * ((nb / dTier121) + (dTier121 * ((up (tierWidth121 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier121) + (3 * (up (tierWidth121 * eb)))) + (up (ceiling121 * eb)))) + (32 * dTier121)) : Q) ∧
    ((up (tierWidth121 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth121 * eb))) : Q) > ((up (ceiling121 * eb)) : Q) ∧
    ((up (ceiling120 * eb)) : Q) < ((up (ceiling121 * eb)) : Q) ∧
    (((4 * sqTier121) * eb) : Q) > (((2 * (up (tierWidth121 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling121 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier122 : Q := 28192391262147057042386307225126173819338693203382404140517568168873813109923841
theorem dTier122Bracket :
    ((((dTier122 - 2) ^ 3) * mb) : Q) < (((degree122 ^ 3) * nb) : Q) ∧
    (((degree122 ^ 3) * nb) : Q) ≤ (((dTier122 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier122 / 2))) + 1) : Q) = (dTier122 : Q) := by decide +kernel

def sqTier122 : Q := 5309650766495575935035113354359193925137
theorem sqrtTier122 :
    ((sqTier122 ^ 2) : Q) ≤ (dTier122 : Q) ∧
    (dTier122 : Q) < (((sqTier122 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier122 :
    ((2 * (((((nb / dTier122) + ((4 * sqTier122) * eb)) + (dTier122 * (up (tierWidth122 * eb)))) + (32 * mb)) + dTier122)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling122 * eb)) + 2) : Q) < ((nb / dTier122) : Q) ∧
    (((4 * sqTier122) * eb) : Q) < ((nb / dTier122) : Q) ∧
    ((((degree122 * (((((nb / dTier122) + ((4 * sqTier122) * eb)) + (dTier122 * (up (tierWidth122 * eb)))) + (32 * mb)) + dTier122)) / ((3 * dTier122) * (up (1 * eb)))) + (((1 / ((3 * degree122) * b)) * (1 + (((up (tierWidth122 * eb)) + 1) / ((nb / dTier122) - 2)))) / ceiling121)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth122 * eb))) - (up (ceiling122 * eb))) - (up ((j + xi) * ((dTier122 * mb) / degree122)))) : Q) ≥ ((xi * ((dTier122 * mb) / degree122)) : Q) ∧
    ((15 * ((nb / dTier122) + (dTier122 * ((up (tierWidth122 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier122) + (3 * (up (tierWidth122 * eb)))) + (up (ceiling122 * eb)))) + (32 * dTier122)) : Q) ∧
    ((up (tierWidth122 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth122 * eb))) : Q) > ((up (ceiling122 * eb)) : Q) ∧
    ((up (ceiling121 * eb)) : Q) < ((up (ceiling122 * eb)) : Q) ∧
    (((4 * sqTier122) * eb) : Q) > (((2 * (up (tierWidth122 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling122 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier123 : Q := 28058795330527373451531857061658155923926205514655697976136179838612406300698599
theorem dTier123Bracket :
    ((((dTier123 - 2) ^ 3) * mb) : Q) < (((degree123 ^ 3) * nb) : Q) ∧
    (((degree123 ^ 3) * nb) : Q) ≤ (((dTier123 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier123 / 2))) + 1) : Q) = (dTier123 : Q) := by decide +kernel

def sqTier123 : Q := 5297055345239218231773509221211026590397
theorem sqrtTier123 :
    ((sqTier123 ^ 2) : Q) ≤ (dTier123 : Q) ∧
    (dTier123 : Q) < (((sqTier123 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier123 :
    ((2 * (((((nb / dTier123) + ((4 * sqTier123) * eb)) + (dTier123 * (up (tierWidth123 * eb)))) + (32 * mb)) + dTier123)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling123 * eb)) + 2) : Q) < ((nb / dTier123) : Q) ∧
    (((4 * sqTier123) * eb) : Q) < ((nb / dTier123) : Q) ∧
    ((((degree123 * (((((nb / dTier123) + ((4 * sqTier123) * eb)) + (dTier123 * (up (tierWidth123 * eb)))) + (32 * mb)) + dTier123)) / ((3 * dTier123) * (up (1 * eb)))) + (((1 / ((3 * degree123) * b)) * (1 + (((up (tierWidth123 * eb)) + 1) / ((nb / dTier123) - 2)))) / ceiling122)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth123 * eb))) - (up (ceiling123 * eb))) - (up ((j + xi) * ((dTier123 * mb) / degree123)))) : Q) ≥ ((xi * ((dTier123 * mb) / degree123)) : Q) ∧
    ((15 * ((nb / dTier123) + (dTier123 * ((up (tierWidth123 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier123) + (3 * (up (tierWidth123 * eb)))) + (up (ceiling123 * eb)))) + (32 * dTier123)) : Q) ∧
    ((up (tierWidth123 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth123 * eb))) : Q) > ((up (ceiling123 * eb)) : Q) ∧
    ((up (ceiling122 * eb)) : Q) < ((up (ceiling123 * eb)) : Q) ∧
    (((4 * sqTier123) * eb) : Q) > (((2 * (up (tierWidth123 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling123 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier124 : Q := 27894946334071598684677332516776204980535924781229345356868284518220634215954045
theorem dTier124Bracket :
    ((((dTier124 - 2) ^ 3) * mb) : Q) < (((degree124 ^ 3) * nb) : Q) ∧
    (((degree124 ^ 3) * nb) : Q) ≤ (((dTier124 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier124 / 2))) + 1) : Q) = (dTier124 : Q) := by decide +kernel

def sqTier124 : Q := 5281566655271104186188088071853322038332
theorem sqrtTier124 :
    ((sqTier124 ^ 2) : Q) ≤ (dTier124 : Q) ∧
    (dTier124 : Q) < (((sqTier124 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier124 :
    ((2 * (((((nb / dTier124) + ((4 * sqTier124) * eb)) + (dTier124 * (up (tierWidth124 * eb)))) + (32 * mb)) + dTier124)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling124 * eb)) + 2) : Q) < ((nb / dTier124) : Q) ∧
    (((4 * sqTier124) * eb) : Q) < ((nb / dTier124) : Q) ∧
    ((((degree124 * (((((nb / dTier124) + ((4 * sqTier124) * eb)) + (dTier124 * (up (tierWidth124 * eb)))) + (32 * mb)) + dTier124)) / ((3 * dTier124) * (up (1 * eb)))) + (((1 / ((3 * degree124) * b)) * (1 + (((up (tierWidth124 * eb)) + 1) / ((nb / dTier124) - 2)))) / ceiling123)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth124 * eb))) - (up (ceiling124 * eb))) - (up ((j + xi) * ((dTier124 * mb) / degree124)))) : Q) ≥ ((xi * ((dTier124 * mb) / degree124)) : Q) ∧
    ((15 * ((nb / dTier124) + (dTier124 * ((up (tierWidth124 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier124) + (3 * (up (tierWidth124 * eb)))) + (up (ceiling124 * eb)))) + (32 * dTier124)) : Q) ∧
    ((up (tierWidth124 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth124 * eb))) : Q) > ((up (ceiling124 * eb)) : Q) ∧
    ((up (ceiling123 * eb)) : Q) < ((up (ceiling124 * eb)) : Q) ∧
    (((4 * sqTier124) * eb) : Q) > (((2 * (up (tierWidth124 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling124 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier125 : Q := 27697205183874830739317350278288118585346234367827049065210338112099833402796097
theorem dTier125Bracket :
    ((((dTier125 - 2) ^ 3) * mb) : Q) < (((degree125 ^ 3) * nb) : Q) ∧
    (((degree125 ^ 3) * nb) : Q) ≤ (((dTier125 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier125 / 2))) + 1) : Q) = (dTier125 : Q) := by decide +kernel

def sqTier125 : Q := 5262813428564120278652515305308019278511
theorem sqrtTier125 :
    ((sqTier125 ^ 2) : Q) ≤ (dTier125 : Q) ∧
    (dTier125 : Q) < (((sqTier125 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier125 :
    ((2 * (((((nb / dTier125) + ((4 * sqTier125) * eb)) + (dTier125 * (up (tierWidth125 * eb)))) + (32 * mb)) + dTier125)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling125 * eb)) + 2) : Q) < ((nb / dTier125) : Q) ∧
    (((4 * sqTier125) * eb) : Q) < ((nb / dTier125) : Q) ∧
    ((((degree125 * (((((nb / dTier125) + ((4 * sqTier125) * eb)) + (dTier125 * (up (tierWidth125 * eb)))) + (32 * mb)) + dTier125)) / ((3 * dTier125) * (up (1 * eb)))) + (((1 / ((3 * degree125) * b)) * (1 + (((up (tierWidth125 * eb)) + 1) / ((nb / dTier125) - 2)))) / ceiling124)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth125 * eb))) - (up (ceiling125 * eb))) - (up ((j + xi) * ((dTier125 * mb) / degree125)))) : Q) ≥ ((xi * ((dTier125 * mb) / degree125)) : Q) ∧
    ((15 * ((nb / dTier125) + (dTier125 * ((up (tierWidth125 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier125) + (3 * (up (tierWidth125 * eb)))) + (up (ceiling125 * eb)))) + (32 * dTier125)) : Q) ∧
    ((up (tierWidth125 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth125 * eb))) : Q) > ((up (ceiling125 * eb)) : Q) ∧
    ((up (ceiling124 * eb)) : Q) < ((up (ceiling125 * eb)) : Q) ∧
    (((4 * sqTier125) * eb) : Q) > (((2 * (up (tierWidth125 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling125 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier126 : Q := 27463149268390934075221675781070230549606740366476649898502446337657510827048755
theorem dTier126Bracket :
    ((((dTier126 - 2) ^ 3) * mb) : Q) < (((degree126 ^ 3) * nb) : Q) ∧
    (((degree126 ^ 3) * nb) : Q) ≤ (((dTier126 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier126 / 2))) + 1) : Q) = (dTier126 : Q) := by decide +kernel

def sqTier126 : Q := 5240529483591417986100461038736904423517
theorem sqrtTier126 :
    ((sqTier126 ^ 2) : Q) ≤ (dTier126 : Q) ∧
    (dTier126 : Q) < (((sqTier126 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier126 :
    ((2 * (((((nb / dTier126) + ((4 * sqTier126) * eb)) + (dTier126 * (up (tierWidth126 * eb)))) + (32 * mb)) + dTier126)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling126 * eb)) + 2) : Q) < ((nb / dTier126) : Q) ∧
    (((4 * sqTier126) * eb) : Q) < ((nb / dTier126) : Q) ∧
    ((((degree126 * (((((nb / dTier126) + ((4 * sqTier126) * eb)) + (dTier126 * (up (tierWidth126 * eb)))) + (32 * mb)) + dTier126)) / ((3 * dTier126) * (up (1 * eb)))) + (((1 / ((3 * degree126) * b)) * (1 + (((up (tierWidth126 * eb)) + 1) / ((nb / dTier126) - 2)))) / ceiling125)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth126 * eb))) - (up (ceiling126 * eb))) - (up ((j + xi) * ((dTier126 * mb) / degree126)))) : Q) ≥ ((xi * ((dTier126 * mb) / degree126)) : Q) ∧
    ((15 * ((nb / dTier126) + (dTier126 * ((up (tierWidth126 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier126) + (3 * (up (tierWidth126 * eb)))) + (up (ceiling126 * eb)))) + (32 * dTier126)) : Q) ∧
    ((up (tierWidth126 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth126 * eb))) : Q) > ((up (ceiling126 * eb)) : Q) ∧
    ((up (ceiling125 * eb)) : Q) < ((up (ceiling126 * eb)) : Q) ∧
    (((4 * sqTier126) * eb) : Q) > (((2 * (up (tierWidth126 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling126 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier127 : Q := 27192391557811139772553432394835645047837202702044987608733396124639544337903561
theorem dTier127Bracket :
    ((((dTier127 - 2) ^ 3) * mb) : Q) < (((degree127 ^ 3) * nb) : Q) ∧
    (((degree127 ^ 3) * nb) : Q) ≤ (((dTier127 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier127 / 2))) + 1) : Q) = (dTier127 : Q) := by decide +kernel

def sqTier127 : Q := 5214632447048510798094901576991610425324
theorem sqrtTier127 :
    ((sqTier127 ^ 2) : Q) ≤ (dTier127 : Q) ∧
    (dTier127 : Q) < (((sqTier127 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier127 :
    ((2 * (((((nb / dTier127) + ((4 * sqTier127) * eb)) + (dTier127 * (up (tierWidth127 * eb)))) + (32 * mb)) + dTier127)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling127 * eb)) + 2) : Q) < ((nb / dTier127) : Q) ∧
    (((4 * sqTier127) * eb) : Q) < ((nb / dTier127) : Q) ∧
    ((((degree127 * (((((nb / dTier127) + ((4 * sqTier127) * eb)) + (dTier127 * (up (tierWidth127 * eb)))) + (32 * mb)) + dTier127)) / ((3 * dTier127) * (up (1 * eb)))) + (((1 / ((3 * degree127) * b)) * (1 + (((up (tierWidth127 * eb)) + 1) / ((nb / dTier127) - 2)))) / ceiling126)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth127 * eb))) - (up (ceiling127 * eb))) - (up ((j + xi) * ((dTier127 * mb) / degree127)))) : Q) ≥ ((xi * ((dTier127 * mb) / degree127)) : Q) ∧
    ((15 * ((nb / dTier127) + (dTier127 * ((up (tierWidth127 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier127) + (3 * (up (tierWidth127 * eb)))) + (up (ceiling127 * eb)))) + (32 * dTier127)) : Q) ∧
    ((up (tierWidth127 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth127 * eb))) : Q) > ((up (ceiling127 * eb)) : Q) ∧
    ((up (ceiling126 * eb)) : Q) < ((up (ceiling127 * eb)) : Q) ∧
    (((4 * sqTier127) * eb) : Q) > (((2 * (up (tierWidth127 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling127 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier128 : Q := 26887363922088687899773531653939132117734437186218045866776066450155403437285547
theorem dTier128Bracket :
    ((((dTier128 - 2) ^ 3) * mb) : Q) < (((degree128 ^ 3) * nb) : Q) ∧
    (((degree128 ^ 3) * nb) : Q) ≤ (((dTier128 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier128 / 2))) + 1) : Q) = (dTier128 : Q) := by decide +kernel

def sqTier128 : Q := 5185302683748431662018502623757764728238
theorem sqrtTier128 :
    ((sqTier128 ^ 2) : Q) ≤ (dTier128 : Q) ∧
    (dTier128 : Q) < (((sqTier128 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier128 :
    ((2 * (((((nb / dTier128) + ((4 * sqTier128) * eb)) + (dTier128 * (up (tierWidth128 * eb)))) + (32 * mb)) + dTier128)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling128 * eb)) + 2) : Q) < ((nb / dTier128) : Q) ∧
    (((4 * sqTier128) * eb) : Q) < ((nb / dTier128) : Q) ∧
    ((((degree128 * (((((nb / dTier128) + ((4 * sqTier128) * eb)) + (dTier128 * (up (tierWidth128 * eb)))) + (32 * mb)) + dTier128)) / ((3 * dTier128) * (up (1 * eb)))) + (((1 / ((3 * degree128) * b)) * (1 + (((up (tierWidth128 * eb)) + 1) / ((nb / dTier128) - 2)))) / ceiling127)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth128 * eb))) - (up (ceiling128 * eb))) - (up ((j + xi) * ((dTier128 * mb) / degree128)))) : Q) ≥ ((xi * ((dTier128 * mb) / degree128)) : Q) ∧
    ((15 * ((nb / dTier128) + (dTier128 * ((up (tierWidth128 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier128) + (3 * (up (tierWidth128 * eb)))) + (up (ceiling128 * eb)))) + (32 * dTier128)) : Q) ∧
    ((up (tierWidth128 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth128 * eb))) : Q) > ((up (ceiling128 * eb)) : Q) ∧
    ((up (ceiling127 * eb)) : Q) < ((up (ceiling128 * eb)) : Q) ∧
    (((4 * sqTier128) * eb) : Q) > (((2 * (up (tierWidth128 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling128 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier129 : Q := 26553814456215041440467601065258988471992046286846732105685859128216478754825497
theorem dTier129Bracket :
    ((((dTier129 - 2) ^ 3) * mb) : Q) < (((degree129 ^ 3) * nb) : Q) ∧
    (((degree129 ^ 3) * nb) : Q) ≤ (((dTier129 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier129 / 2))) + 1) : Q) = (dTier129 : Q) := by decide +kernel

def sqTier129 : Q := 5153039341613359101374983241954979429537
theorem sqrtTier129 :
    ((sqTier129 ^ 2) : Q) ≤ (dTier129 : Q) ∧
    (dTier129 : Q) < (((sqTier129 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier129 :
    ((2 * (((((nb / dTier129) + ((4 * sqTier129) * eb)) + (dTier129 * (up (tierWidth129 * eb)))) + (32 * mb)) + dTier129)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling129 * eb)) + 2) : Q) < ((nb / dTier129) : Q) ∧
    (((4 * sqTier129) * eb) : Q) < ((nb / dTier129) : Q) ∧
    ((((degree129 * (((((nb / dTier129) + ((4 * sqTier129) * eb)) + (dTier129 * (up (tierWidth129 * eb)))) + (32 * mb)) + dTier129)) / ((3 * dTier129) * (up (1 * eb)))) + (((1 / ((3 * degree129) * b)) * (1 + (((up (tierWidth129 * eb)) + 1) / ((nb / dTier129) - 2)))) / ceiling128)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth129 * eb))) - (up (ceiling129 * eb))) - (up ((j + xi) * ((dTier129 * mb) / degree129)))) : Q) ≥ ((xi * ((dTier129 * mb) / degree129)) : Q) ∧
    ((15 * ((nb / dTier129) + (dTier129 * ((up (tierWidth129 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier129) + (3 * (up (tierWidth129 * eb)))) + (up (ceiling129 * eb)))) + (32 * dTier129)) : Q) ∧
    ((up (tierWidth129 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth129 * eb))) : Q) > ((up (ceiling129 * eb)) : Q) ∧
    ((up (ceiling128 * eb)) : Q) < ((up (ceiling129 * eb)) : Q) ∧
    (((4 * sqTier129) * eb) : Q) > (((2 * (up (tierWidth129 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling129 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier130 : Q := 26200750178944208054376656333681733158673324284283049094631824751439995443351875
theorem dTier130Bracket :
    ((((dTier130 - 2) ^ 3) * mb) : Q) < (((degree130 ^ 3) * nb) : Q) ∧
    (((degree130 ^ 3) * nb) : Q) ≤ (((dTier130 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier130 / 2))) + 1) : Q) = (dTier130 : Q) := by decide +kernel

def sqTier130 : Q := 5118666836095528502801694226034815899969
theorem sqrtTier130 :
    ((sqTier130 ^ 2) : Q) ≤ (dTier130 : Q) ∧
    (dTier130 : Q) < (((sqTier130 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier130 :
    ((2 * (((((nb / dTier130) + ((4 * sqTier130) * eb)) + (dTier130 * (up (tierWidth130 * eb)))) + (32 * mb)) + dTier130)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling130 * eb)) + 2) : Q) < ((nb / dTier130) : Q) ∧
    (((4 * sqTier130) * eb) : Q) < ((nb / dTier130) : Q) ∧
    ((((degree130 * (((((nb / dTier130) + ((4 * sqTier130) * eb)) + (dTier130 * (up (tierWidth130 * eb)))) + (32 * mb)) + dTier130)) / ((3 * dTier130) * (up (1 * eb)))) + (((1 / ((3 * degree130) * b)) * (1 + (((up (tierWidth130 * eb)) + 1) / ((nb / dTier130) - 2)))) / ceiling129)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth130 * eb))) - (up (ceiling130 * eb))) - (up ((j + xi) * ((dTier130 * mb) / degree130)))) : Q) ≥ ((xi * ((dTier130 * mb) / degree130)) : Q) ∧
    ((15 * ((nb / dTier130) + (dTier130 * ((up (tierWidth130 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier130) + (3 * (up (tierWidth130 * eb)))) + (up (ceiling130 * eb)))) + (32 * dTier130)) : Q) ∧
    ((up (tierWidth130 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth130 * eb))) : Q) > ((up (ceiling130 * eb)) : Q) ∧
    ((up (ceiling129 * eb)) : Q) < ((up (ceiling130 * eb)) : Q) ∧
    (((4 * sqTier130) * eb) : Q) > (((2 * (up (tierWidth130 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling130 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier131 : Q := 25839666979507001071822103610235382091879506367265865908853133183546495277617547
theorem dTier131Bracket :
    ((((dTier131 - 2) ^ 3) * mb) : Q) < (((degree131 ^ 3) * nb) : Q) ∧
    (((degree131 ^ 3) * nb) : Q) ≤ (((dTier131 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier131 / 2))) + 1) : Q) = (dTier131 : Q) := by decide +kernel

def sqTier131 : Q := 5083273254459866342216769069004641741239
theorem sqrtTier131 :
    ((sqTier131 ^ 2) : Q) ≤ (dTier131 : Q) ∧
    (dTier131 : Q) < (((sqTier131 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier131 :
    ((2 * (((((nb / dTier131) + ((4 * sqTier131) * eb)) + (dTier131 * (up (tierWidth131 * eb)))) + (32 * mb)) + dTier131)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling131 * eb)) + 2) : Q) < ((nb / dTier131) : Q) ∧
    (((4 * sqTier131) * eb) : Q) < ((nb / dTier131) : Q) ∧
    ((((degree131 * (((((nb / dTier131) + ((4 * sqTier131) * eb)) + (dTier131 * (up (tierWidth131 * eb)))) + (32 * mb)) + dTier131)) / ((3 * dTier131) * (up (1 * eb)))) + (((1 / ((3 * degree131) * b)) * (1 + (((up (tierWidth131 * eb)) + 1) / ((nb / dTier131) - 2)))) / ceiling130)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth131 * eb))) - (up (ceiling131 * eb))) - (up ((j + xi) * ((dTier131 * mb) / degree131)))) : Q) ≥ ((xi * ((dTier131 * mb) / degree131)) : Q) ∧
    ((15 * ((nb / dTier131) + (dTier131 * ((up (tierWidth131 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier131) + (3 * (up (tierWidth131 * eb)))) + (up (ceiling131 * eb)))) + (32 * dTier131)) : Q) ∧
    ((up (tierWidth131 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth131 * eb))) : Q) > ((up (ceiling131 * eb)) : Q) ∧
    ((up (ceiling130 * eb)) : Q) < ((up (ceiling131 * eb)) : Q) ∧
    (((4 * sqTier131) * eb) : Q) > (((2 * (up (tierWidth131 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling131 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier132 : Q := 25483144157433647301655258391584732785337282622806518333285654291651726684042901
theorem dTier132Bracket :
    ((((dTier132 - 2) ^ 3) * mb) : Q) < (((degree132 ^ 3) * nb) : Q) ∧
    (((degree132 ^ 3) * nb) : Q) ≤ (((dTier132 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier132 / 2))) + 1) : Q) = (dTier132 : Q) := by decide +kernel

def sqTier132 : Q := 5048083216175585917443444535441695130066
theorem sqrtTier132 :
    ((sqTier132 ^ 2) : Q) ≤ (dTier132 : Q) ∧
    (dTier132 : Q) < (((sqTier132 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier132 :
    ((2 * (((((nb / dTier132) + ((4 * sqTier132) * eb)) + (dTier132 * (up (tierWidth132 * eb)))) + (32 * mb)) + dTier132)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling132 * eb)) + 2) : Q) < ((nb / dTier132) : Q) ∧
    (((4 * sqTier132) * eb) : Q) < ((nb / dTier132) : Q) ∧
    ((((degree132 * (((((nb / dTier132) + ((4 * sqTier132) * eb)) + (dTier132 * (up (tierWidth132 * eb)))) + (32 * mb)) + dTier132)) / ((3 * dTier132) * (up (1 * eb)))) + (((1 / ((3 * degree132) * b)) * (1 + (((up (tierWidth132 * eb)) + 1) / ((nb / dTier132) - 2)))) / ceiling131)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth132 * eb))) - (up (ceiling132 * eb))) - (up ((j + xi) * ((dTier132 * mb) / degree132)))) : Q) ≥ ((xi * ((dTier132 * mb) / degree132)) : Q) ∧
    ((15 * ((nb / dTier132) + (dTier132 * ((up (tierWidth132 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier132) + (3 * (up (tierWidth132 * eb)))) + (up (ceiling132 * eb)))) + (32 * dTier132)) : Q) ∧
    ((up (tierWidth132 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth132 * eb))) : Q) > ((up (ceiling132 * eb)) : Q) ∧
    ((up (ceiling131 * eb)) : Q) < ((up (ceiling132 * eb)) : Q) ∧
    (((4 * sqTier132) * eb) : Q) > (((2 * (up (tierWidth132 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling132 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier133 : Q := 25143140548243312881476042885388046961488727543988080126868901379706811070594759
theorem dTier133Bracket :
    ((((dTier133 - 2) ^ 3) * mb) : Q) < (((degree133 ^ 3) * nb) : Q) ∧
    (((degree133 ^ 3) * nb) : Q) ≤ (((dTier133 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier133 / 2))) + 1) : Q) = (dTier133 : Q) := by decide +kernel

def sqTier133 : Q := 5014293624055467384559465344807875110879
theorem sqrtTier133 :
    ((sqTier133 ^ 2) : Q) ≤ (dTier133 : Q) ∧
    (dTier133 : Q) < (((sqTier133 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier133 :
    ((2 * (((((nb / dTier133) + ((4 * sqTier133) * eb)) + (dTier133 * (up (tierWidth133 * eb)))) + (32 * mb)) + dTier133)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling133 * eb)) + 2) : Q) < ((nb / dTier133) : Q) ∧
    (((4 * sqTier133) * eb) : Q) < ((nb / dTier133) : Q) ∧
    ((((degree133 * (((((nb / dTier133) + ((4 * sqTier133) * eb)) + (dTier133 * (up (tierWidth133 * eb)))) + (32 * mb)) + dTier133)) / ((3 * dTier133) * (up (1 * eb)))) + (((1 / ((3 * degree133) * b)) * (1 + (((up (tierWidth133 * eb)) + 1) / ((nb / dTier133) - 2)))) / ceiling132)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth133 * eb))) - (up (ceiling133 * eb))) - (up ((j + xi) * ((dTier133 * mb) / degree133)))) : Q) ≥ ((xi * ((dTier133 * mb) / degree133)) : Q) ∧
    ((15 * ((nb / dTier133) + (dTier133 * ((up (tierWidth133 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier133) + (3 * (up (tierWidth133 * eb)))) + (up (ceiling133 * eb)))) + (32 * dTier133)) : Q) ∧
    ((up (tierWidth133 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth133 * eb))) : Q) > ((up (ceiling133 * eb)) : Q) ∧
    ((up (ceiling132 * eb)) : Q) < ((up (ceiling133 * eb)) : Q) ∧
    (((4 * sqTier133) * eb) : Q) > (((2 * (up (tierWidth133 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling133 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier134 : Q := 24829463095830515897448874738092461740448183769705902218760599354281266856000161
theorem dTier134Bracket :
    ((((dTier134 - 2) ^ 3) * mb) : Q) < (((degree134 ^ 3) * nb) : Q) ∧
    (((degree134 ^ 3) * nb) : Q) ≤ (((dTier134 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier134 / 2))) + 1) : Q) = (dTier134 : Q) := by decide +kernel

def sqTier134 : Q := 4982917127128497197103029725787081795620
theorem sqrtTier134 :
    ((sqTier134 ^ 2) : Q) ≤ (dTier134 : Q) ∧
    (dTier134 : Q) < (((sqTier134 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier134 :
    ((2 * (((((nb / dTier134) + ((4 * sqTier134) * eb)) + (dTier134 * (up (tierWidth134 * eb)))) + (32 * mb)) + dTier134)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling134 * eb)) + 2) : Q) < ((nb / dTier134) : Q) ∧
    (((4 * sqTier134) * eb) : Q) < ((nb / dTier134) : Q) ∧
    ((((degree134 * (((((nb / dTier134) + ((4 * sqTier134) * eb)) + (dTier134 * (up (tierWidth134 * eb)))) + (32 * mb)) + dTier134)) / ((3 * dTier134) * (up (1 * eb)))) + (((1 / ((3 * degree134) * b)) * (1 + (((up (tierWidth134 * eb)) + 1) / ((nb / dTier134) - 2)))) / ceiling133)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth134 * eb))) - (up (ceiling134 * eb))) - (up ((j + xi) * ((dTier134 * mb) / degree134)))) : Q) ≥ ((xi * ((dTier134 * mb) / degree134)) : Q) ∧
    ((15 * ((nb / dTier134) + (dTier134 * ((up (tierWidth134 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier134) + (3 * (up (tierWidth134 * eb)))) + (up (ceiling134 * eb)))) + (32 * dTier134)) : Q) ∧
    ((up (tierWidth134 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth134 * eb))) : Q) > ((up (ceiling134 * eb)) : Q) ∧
    ((up (ceiling133 * eb)) : Q) < ((up (ceiling134 * eb)) : Q) ∧
    (((4 * sqTier134) * eb) : Q) > (((2 * (up (tierWidth134 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling134 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier135 : Q := 24548800540830070208597122784374181113060553717296764970433065375326375290759607
theorem dTier135Bracket :
    ((((dTier135 - 2) ^ 3) * mb) : Q) < (((degree135 ^ 3) * nb) : Q) ∧
    (((degree135 ^ 3) * nb) : Q) ≤ (((dTier135 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier135 / 2))) + 1) : Q) = (dTier135 : Q) := by decide +kernel

def sqTier135 : Q := 4954674615030745912423169031175970365240
theorem sqrtTier135 :
    ((sqTier135 ^ 2) : Q) ≤ (dTier135 : Q) ∧
    (dTier135 : Q) < (((sqTier135 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier135 :
    ((2 * (((((nb / dTier135) + ((4 * sqTier135) * eb)) + (dTier135 * (up (tierWidth135 * eb)))) + (32 * mb)) + dTier135)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling135 * eb)) + 2) : Q) < ((nb / dTier135) : Q) ∧
    (((4 * sqTier135) * eb) : Q) < ((nb / dTier135) : Q) ∧
    ((((degree135 * (((((nb / dTier135) + ((4 * sqTier135) * eb)) + (dTier135 * (up (tierWidth135 * eb)))) + (32 * mb)) + dTier135)) / ((3 * dTier135) * (up (1 * eb)))) + (((1 / ((3 * degree135) * b)) * (1 + (((up (tierWidth135 * eb)) + 1) / ((nb / dTier135) - 2)))) / ceiling134)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth135 * eb))) - (up (ceiling135 * eb))) - (up ((j + xi) * ((dTier135 * mb) / degree135)))) : Q) ≥ ((xi * ((dTier135 * mb) / degree135)) : Q) ∧
    ((15 * ((nb / dTier135) + (dTier135 * ((up (tierWidth135 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier135) + (3 * (up (tierWidth135 * eb)))) + (up (ceiling135 * eb)))) + (32 * dTier135)) : Q) ∧
    ((up (tierWidth135 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth135 * eb))) : Q) > ((up (ceiling135 * eb)) : Q) ∧
    ((up (ceiling134 * eb)) : Q) < ((up (ceiling135 * eb)) : Q) ∧
    (((4 * sqTier135) * eb) : Q) > (((2 * (up (tierWidth135 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling135 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier136 : Q := 24304475648451321189238550318899149281129759902026293969290406572150811845766933
theorem dTier136Bracket :
    ((((dTier136 - 2) ^ 3) * mb) : Q) < (((degree136 ^ 3) * nb) : Q) ∧
    (((degree136 ^ 3) * nb) : Q) ≤ (((dTier136 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier136 / 2))) + 1) : Q) = (dTier136 : Q) := by decide +kernel

def sqTier136 : Q := 4929956962129722404787772508002193242820
theorem sqrtTier136 :
    ((sqTier136 ^ 2) : Q) ≤ (dTier136 : Q) ∧
    (dTier136 : Q) < (((sqTier136 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier136 :
    ((2 * (((((nb / dTier136) + ((4 * sqTier136) * eb)) + (dTier136 * (up (tierWidth136 * eb)))) + (32 * mb)) + dTier136)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling136 * eb)) + 2) : Q) < ((nb / dTier136) : Q) ∧
    (((4 * sqTier136) * eb) : Q) < ((nb / dTier136) : Q) ∧
    ((((degree136 * (((((nb / dTier136) + ((4 * sqTier136) * eb)) + (dTier136 * (up (tierWidth136 * eb)))) + (32 * mb)) + dTier136)) / ((3 * dTier136) * (up (1 * eb)))) + (((1 / ((3 * degree136) * b)) * (1 + (((up (tierWidth136 * eb)) + 1) / ((nb / dTier136) - 2)))) / ceiling135)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth136 * eb))) - (up (ceiling136 * eb))) - (up ((j + xi) * ((dTier136 * mb) / degree136)))) : Q) ≥ ((xi * ((dTier136 * mb) / degree136)) : Q) ∧
    ((15 * ((nb / dTier136) + (dTier136 * ((up (tierWidth136 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier136) + (3 * (up (tierWidth136 * eb)))) + (up (ceiling136 * eb)))) + (32 * dTier136)) : Q) ∧
    ((up (tierWidth136 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth136 * eb))) : Q) > ((up (ceiling136 * eb)) : Q) ∧
    ((up (ceiling135 * eb)) : Q) < ((up (ceiling136 * eb)) : Q) ∧
    (((4 * sqTier136) * eb) : Q) > (((2 * (up (tierWidth136 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling136 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier137 : Q := 24096813306587195987966822387972442201053292326603263141296503957265847409540235
theorem dTier137Bracket :
    ((((dTier137 - 2) ^ 3) * mb) : Q) < (((degree137 ^ 3) * nb) : Q) ∧
    (((degree137 ^ 3) * nb) : Q) ≤ (((dTier137 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier137 / 2))) + 1) : Q) = (dTier137 : Q) := by decide +kernel

def sqTier137 : Q := 4908850507663397564179145419208181525053
theorem sqrtTier137 :
    ((sqTier137 ^ 2) : Q) ≤ (dTier137 : Q) ∧
    (dTier137 : Q) < (((sqTier137 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier137 :
    ((2 * (((((nb / dTier137) + ((4 * sqTier137) * eb)) + (dTier137 * (up (tierWidth137 * eb)))) + (32 * mb)) + dTier137)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling137 * eb)) + 2) : Q) < ((nb / dTier137) : Q) ∧
    (((4 * sqTier137) * eb) : Q) < ((nb / dTier137) : Q) ∧
    ((((degree137 * (((((nb / dTier137) + ((4 * sqTier137) * eb)) + (dTier137 * (up (tierWidth137 * eb)))) + (32 * mb)) + dTier137)) / ((3 * dTier137) * (up (1 * eb)))) + (((1 / ((3 * degree137) * b)) * (1 + (((up (tierWidth137 * eb)) + 1) / ((nb / dTier137) - 2)))) / ceiling136)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth137 * eb))) - (up (ceiling137 * eb))) - (up ((j + xi) * ((dTier137 * mb) / degree137)))) : Q) ≥ ((xi * ((dTier137 * mb) / degree137)) : Q) ∧
    ((15 * ((nb / dTier137) + (dTier137 * ((up (tierWidth137 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier137) + (3 * (up (tierWidth137 * eb)))) + (up (ceiling137 * eb)))) + (32 * dTier137)) : Q) ∧
    ((up (tierWidth137 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth137 * eb))) : Q) > ((up (ceiling137 * eb)) : Q) ∧
    ((up (ceiling136 * eb)) : Q) < ((up (ceiling137 * eb)) : Q) ∧
    (((4 * sqTier137) * eb) : Q) > (((2 * (up (tierWidth137 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling137 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier138 : Q := 23923872147720144182536827409507632549584784817176191476599997738798427108752133
theorem dTier138Bracket :
    ((((dTier138 - 2) ^ 3) * mb) : Q) < (((degree138 ^ 3) * nb) : Q) ∧
    (((degree138 ^ 3) * nb) : Q) ≤ (((dTier138 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier138 / 2))) + 1) : Q) = (dTier138 : Q) := by decide +kernel

def sqTier138 : Q := 4891203547974684745887842423872161191697
theorem sqrtTier138 :
    ((sqTier138 ^ 2) : Q) ≤ (dTier138 : Q) ∧
    (dTier138 : Q) < (((sqTier138 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier138 :
    ((2 * (((((nb / dTier138) + ((4 * sqTier138) * eb)) + (dTier138 * (up (tierWidth138 * eb)))) + (32 * mb)) + dTier138)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling138 * eb)) + 2) : Q) < ((nb / dTier138) : Q) ∧
    (((4 * sqTier138) * eb) : Q) < ((nb / dTier138) : Q) ∧
    ((((degree138 * (((((nb / dTier138) + ((4 * sqTier138) * eb)) + (dTier138 * (up (tierWidth138 * eb)))) + (32 * mb)) + dTier138)) / ((3 * dTier138) * (up (1 * eb)))) + (((1 / ((3 * degree138) * b)) * (1 + (((up (tierWidth138 * eb)) + 1) / ((nb / dTier138) - 2)))) / ceiling137)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth138 * eb))) - (up (ceiling138 * eb))) - (up ((j + xi) * ((dTier138 * mb) / degree138)))) : Q) ≥ ((xi * ((dTier138 * mb) / degree138)) : Q) ∧
    ((15 * ((nb / dTier138) + (dTier138 * ((up (tierWidth138 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier138) + (3 * (up (tierWidth138 * eb)))) + (up (ceiling138 * eb)))) + (32 * dTier138)) : Q) ∧
    ((up (tierWidth138 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth138 * eb))) : Q) > ((up (ceiling138 * eb)) : Q) ∧
    ((up (ceiling137 * eb)) : Q) < ((up (ceiling138 * eb)) : Q) ∧
    (((4 * sqTier138) * eb) : Q) > (((2 * (up (tierWidth138 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling138 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier139 : Q := 23782274286160533870171056787286002384780665431072311758889372729722759900455787
theorem dTier139Bracket :
    ((((dTier139 - 2) ^ 3) * mb) : Q) < (((degree139 ^ 3) * nb) : Q) ∧
    (((degree139 ^ 3) * nb) : Q) ≤ (((dTier139 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier139 / 2))) + 1) : Q) = (dTier139 : Q) := by decide +kernel

def sqTier139 : Q := 4876707320124976894261868227432055548630
theorem sqrtTier139 :
    ((sqTier139 ^ 2) : Q) ≤ (dTier139 : Q) ∧
    (dTier139 : Q) < (((sqTier139 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier139 :
    ((2 * (((((nb / dTier139) + ((4 * sqTier139) * eb)) + (dTier139 * (up (tierWidth139 * eb)))) + (32 * mb)) + dTier139)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling139 * eb)) + 2) : Q) < ((nb / dTier139) : Q) ∧
    (((4 * sqTier139) * eb) : Q) < ((nb / dTier139) : Q) ∧
    ((((degree139 * (((((nb / dTier139) + ((4 * sqTier139) * eb)) + (dTier139 * (up (tierWidth139 * eb)))) + (32 * mb)) + dTier139)) / ((3 * dTier139) * (up (1 * eb)))) + (((1 / ((3 * degree139) * b)) * (1 + (((up (tierWidth139 * eb)) + 1) / ((nb / dTier139) - 2)))) / ceiling138)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth139 * eb))) - (up (ceiling139 * eb))) - (up ((j + xi) * ((dTier139 * mb) / degree139)))) : Q) ≥ ((xi * ((dTier139 * mb) / degree139)) : Q) ∧
    ((15 * ((nb / dTier139) + (dTier139 * ((up (tierWidth139 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier139) + (3 * (up (tierWidth139 * eb)))) + (up (ceiling139 * eb)))) + (32 * dTier139)) : Q) ∧
    ((up (tierWidth139 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth139 * eb))) : Q) > ((up (ceiling139 * eb)) : Q) ∧
    ((up (ceiling138 * eb)) : Q) < ((up (ceiling139 * eb)) : Q) ∧
    (((4 * sqTier139) * eb) : Q) > (((2 * (up (tierWidth139 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling139 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier140 : Q := 23667943970704334891400903490116627473122000323430258314990936089597958987212355
theorem dTier140Bracket :
    ((((dTier140 - 2) ^ 3) * mb) : Q) < (((degree140 ^ 3) * nb) : Q) ∧
    (((degree140 ^ 3) * nb) : Q) ≤ (((dTier140 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier140 / 2))) + 1) : Q) = (dTier140 : Q) := by decide +kernel

def sqTier140 : Q := 4864971117150063296087846485901745466691
theorem sqrtTier140 :
    ((sqTier140 ^ 2) : Q) ≤ (dTier140 : Q) ∧
    (dTier140 : Q) < (((sqTier140 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier140 :
    ((2 * (((((nb / dTier140) + ((4 * sqTier140) * eb)) + (dTier140 * (up (tierWidth140 * eb)))) + (32 * mb)) + dTier140)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling140 * eb)) + 2) : Q) < ((nb / dTier140) : Q) ∧
    (((4 * sqTier140) * eb) : Q) < ((nb / dTier140) : Q) ∧
    ((((degree140 * (((((nb / dTier140) + ((4 * sqTier140) * eb)) + (dTier140 * (up (tierWidth140 * eb)))) + (32 * mb)) + dTier140)) / ((3 * dTier140) * (up (1 * eb)))) + (((1 / ((3 * degree140) * b)) * (1 + (((up (tierWidth140 * eb)) + 1) / ((nb / dTier140) - 2)))) / ceiling139)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth140 * eb))) - (up (ceiling140 * eb))) - (up ((j + xi) * ((dTier140 * mb) / degree140)))) : Q) ≥ ((xi * ((dTier140 * mb) / degree140)) : Q) ∧
    ((15 * ((nb / dTier140) + (dTier140 * ((up (tierWidth140 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier140) + (3 * (up (tierWidth140 * eb)))) + (up (ceiling140 * eb)))) + (32 * dTier140)) : Q) ∧
    ((up (tierWidth140 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth140 * eb))) : Q) > ((up (ceiling140 * eb)) : Q) ∧
    ((up (ceiling139 * eb)) : Q) < ((up (ceiling140 * eb)) : Q) ∧
    (((4 * sqTier140) * eb) : Q) > (((2 * (up (tierWidth140 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling140 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier141 : Q := 23576664798458048008170569334499267233143419615693018946792844293631708781633367
theorem dTier141Bracket :
    ((((dTier141 - 2) ^ 3) * mb) : Q) < (((degree141 ^ 3) * nb) : Q) ∧
    (((degree141 ^ 3) * nb) : Q) ≤ (((dTier141 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier141 / 2))) + 1) : Q) = (dTier141 : Q) := by decide +kernel

def sqTier141 : Q := 4855580788995076334334939339016287340359
theorem sqrtTier141 :
    ((sqTier141 ^ 2) : Q) ≤ (dTier141 : Q) ∧
    (dTier141 : Q) < (((sqTier141 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier141 :
    ((2 * (((((nb / dTier141) + ((4 * sqTier141) * eb)) + (dTier141 * (up (tierWidth141 * eb)))) + (32 * mb)) + dTier141)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling141 * eb)) + 2) : Q) < ((nb / dTier141) : Q) ∧
    (((4 * sqTier141) * eb) : Q) < ((nb / dTier141) : Q) ∧
    ((((degree141 * (((((nb / dTier141) + ((4 * sqTier141) * eb)) + (dTier141 * (up (tierWidth141 * eb)))) + (32 * mb)) + dTier141)) / ((3 * dTier141) * (up (1 * eb)))) + (((1 / ((3 * degree141) * b)) * (1 + (((up (tierWidth141 * eb)) + 1) / ((nb / dTier141) - 2)))) / ceiling140)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth141 * eb))) - (up (ceiling141 * eb))) - (up ((j + xi) * ((dTier141 * mb) / degree141)))) : Q) ≥ ((xi * ((dTier141 * mb) / degree141)) : Q) ∧
    ((15 * ((nb / dTier141) + (dTier141 * ((up (tierWidth141 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier141) + (3 * (up (tierWidth141 * eb)))) + (up (ceiling141 * eb)))) + (32 * dTier141)) : Q) ∧
    ((up (tierWidth141 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth141 * eb))) : Q) > ((up (ceiling141 * eb)) : Q) ∧
    ((up (ceiling140 * eb)) : Q) < ((up (ceiling141 * eb)) : Q) ∧
    (((4 * sqTier141) * eb) : Q) > (((2 * (up (tierWidth141 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling141 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier142 : Q := 23504442726211514153714179391501859086818638176872938401293400608168919129392045
theorem dTier142Bracket :
    ((((dTier142 - 2) ^ 3) * mb) : Q) < (((degree142 ^ 3) * nb) : Q) ∧
    (((degree142 ^ 3) * nb) : Q) ≤ (((dTier142 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier142 / 2))) + 1) : Q) = (dTier142 : Q) := by decide +kernel

def sqTier142 : Q := 4848138067981512647972078918248007990630
theorem sqrtTier142 :
    ((sqTier142 ^ 2) : Q) ≤ (dTier142 : Q) ∧
    (dTier142 : Q) < (((sqTier142 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier142 :
    ((2 * (((((nb / dTier142) + ((4 * sqTier142) * eb)) + (dTier142 * (up (tierWidth142 * eb)))) + (32 * mb)) + dTier142)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling142 * eb)) + 2) : Q) < ((nb / dTier142) : Q) ∧
    (((4 * sqTier142) * eb) : Q) < ((nb / dTier142) : Q) ∧
    ((((degree142 * (((((nb / dTier142) + ((4 * sqTier142) * eb)) + (dTier142 * (up (tierWidth142 * eb)))) + (32 * mb)) + dTier142)) / ((3 * dTier142) * (up (1 * eb)))) + (((1 / ((3 * degree142) * b)) * (1 + (((up (tierWidth142 * eb)) + 1) / ((nb / dTier142) - 2)))) / ceiling141)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth142 * eb))) - (up (ceiling142 * eb))) - (up ((j + xi) * ((dTier142 * mb) / degree142)))) : Q) ≥ ((xi * ((dTier142 * mb) / degree142)) : Q) ∧
    ((15 * ((nb / dTier142) + (dTier142 * ((up (tierWidth142 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier142) + (3 * (up (tierWidth142 * eb)))) + (up (ceiling142 * eb)))) + (32 * dTier142)) : Q) ∧
    ((up (tierWidth142 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth142 * eb))) : Q) > ((up (ceiling142 * eb)) : Q) ∧
    ((up (ceiling141 * eb)) : Q) < ((up (ceiling142 * eb)) : Q) ∧
    (((4 * sqTier142) * eb) : Q) > (((2 * (up (tierWidth142 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling142 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier143 : Q := 23447705251583548547113986135361270890149206054745549597868241598407923492270513
theorem dTier143Bracket :
    ((((dTier143 - 2) ^ 3) * mb) : Q) < (((degree143 ^ 3) * nb) : Q) ∧
    (((degree143 ^ 3) * nb) : Q) ≤ (((dTier143 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier143 / 2))) + 1) : Q) = (dTier143 : Q) := by decide +kernel

def sqTier143 : Q := 4842283061902055777744658524124923116864
theorem sqrtTier143 :
    ((sqTier143 ^ 2) : Q) ≤ (dTier143 : Q) ∧
    (dTier143 : Q) < (((sqTier143 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier143 :
    ((2 * (((((nb / dTier143) + ((4 * sqTier143) * eb)) + (dTier143 * (up (tierWidth143 * eb)))) + (32 * mb)) + dTier143)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling143 * eb)) + 2) : Q) < ((nb / dTier143) : Q) ∧
    (((4 * sqTier143) * eb) : Q) < ((nb / dTier143) : Q) ∧
    ((((degree143 * (((((nb / dTier143) + ((4 * sqTier143) * eb)) + (dTier143 * (up (tierWidth143 * eb)))) + (32 * mb)) + dTier143)) / ((3 * dTier143) * (up (1 * eb)))) + (((1 / ((3 * degree143) * b)) * (1 + (((up (tierWidth143 * eb)) + 1) / ((nb / dTier143) - 2)))) / ceiling142)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth143 * eb))) - (up (ceiling143 * eb))) - (up ((j + xi) * ((dTier143 * mb) / degree143)))) : Q) ≥ ((xi * ((dTier143 * mb) / degree143)) : Q) ∧
    ((15 * ((nb / dTier143) + (dTier143 * ((up (tierWidth143 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier143) + (3 * (up (tierWidth143 * eb)))) + (up (ceiling143 * eb)))) + (32 * dTier143)) : Q) ∧
    ((up (tierWidth143 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth143 * eb))) : Q) > ((up (ceiling143 * eb)) : Q) ∧
    ((up (ceiling142 * eb)) : Q) < ((up (ceiling143 * eb)) : Q) ∧
    (((4 * sqTier143) * eb) : Q) > (((2 * (up (tierWidth143 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling143 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier144 : Q := 23403381729446200081858545396475471121356959958782413407708167937428400951473671
theorem dTier144Bracket :
    ((((dTier144 - 2) ^ 3) * mb) : Q) < (((degree144 ^ 3) * nb) : Q) ∧
    (((degree144 ^ 3) * nb) : Q) ≤ (((dTier144 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier144 / 2))) + 1) : Q) = (dTier144 : Q) := by decide +kernel

def sqTier144 : Q := 4837704179613114797948317835848832347198
theorem sqrtTier144 :
    ((sqTier144 ^ 2) : Q) ≤ (dTier144 : Q) ∧
    (dTier144 : Q) < (((sqTier144 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier144 :
    ((2 * (((((nb / dTier144) + ((4 * sqTier144) * eb)) + (dTier144 * (up (tierWidth144 * eb)))) + (32 * mb)) + dTier144)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling144 * eb)) + 2) : Q) < ((nb / dTier144) : Q) ∧
    (((4 * sqTier144) * eb) : Q) < ((nb / dTier144) : Q) ∧
    ((((degree144 * (((((nb / dTier144) + ((4 * sqTier144) * eb)) + (dTier144 * (up (tierWidth144 * eb)))) + (32 * mb)) + dTier144)) / ((3 * dTier144) * (up (1 * eb)))) + (((1 / ((3 * degree144) * b)) * (1 + (((up (tierWidth144 * eb)) + 1) / ((nb / dTier144) - 2)))) / ceiling143)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth144 * eb))) - (up (ceiling144 * eb))) - (up ((j + xi) * ((dTier144 * mb) / degree144)))) : Q) ≥ ((xi * ((dTier144 * mb) / degree144)) : Q) ∧
    ((15 * ((nb / dTier144) + (dTier144 * ((up (tierWidth144 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier144) + (3 * (up (tierWidth144 * eb)))) + (up (ceiling144 * eb)))) + (32 * dTier144)) : Q) ∧
    ((up (tierWidth144 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth144 * eb))) : Q) > ((up (ceiling144 * eb)) : Q) ∧
    ((up (ceiling143 * eb)) : Q) < ((up (ceiling144 * eb)) : Q) ∧
    (((4 * sqTier144) * eb) : Q) > (((2 * (up (tierWidth144 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling144 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier145 : Q := 23368907504651410832682324720238311344901334210453259793622646846977241698971695
theorem dTier145Bracket :
    ((((dTier145 - 2) ^ 3) * mb) : Q) < (((degree145 ^ 3) * nb) : Q) ∧
    (((degree145 ^ 3) * nb) : Q) ≤ (((dTier145 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier145 / 2))) + 1) : Q) = (dTier145 : Q) := by decide +kernel

def sqTier145 : Q := 4834139789523200251978541431517538403746
theorem sqrtTier145 :
    ((sqTier145 ^ 2) : Q) ≤ (dTier145 : Q) ∧
    (dTier145 : Q) < (((sqTier145 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier145 :
    ((2 * (((((nb / dTier145) + ((4 * sqTier145) * eb)) + (dTier145 * (up (tierWidth145 * eb)))) + (32 * mb)) + dTier145)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling145 * eb)) + 2) : Q) < ((nb / dTier145) : Q) ∧
    (((4 * sqTier145) * eb) : Q) < ((nb / dTier145) : Q) ∧
    ((((degree145 * (((((nb / dTier145) + ((4 * sqTier145) * eb)) + (dTier145 * (up (tierWidth145 * eb)))) + (32 * mb)) + dTier145)) / ((3 * dTier145) * (up (1 * eb)))) + (((1 / ((3 * degree145) * b)) * (1 + (((up (tierWidth145 * eb)) + 1) / ((nb / dTier145) - 2)))) / ceiling144)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth145 * eb))) - (up (ceiling145 * eb))) - (up ((j + xi) * ((dTier145 * mb) / degree145)))) : Q) ≥ ((xi * ((dTier145 * mb) / degree145)) : Q) ∧
    ((15 * ((nb / dTier145) + (dTier145 * ((up (tierWidth145 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier145) + (3 * (up (tierWidth145 * eb)))) + (up (ceiling145 * eb)))) + (32 * dTier145)) : Q) ∧
    ((up (tierWidth145 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth145 * eb))) : Q) > ((up (ceiling145 * eb)) : Q) ∧
    ((up (ceiling144 * eb)) : Q) < ((up (ceiling145 * eb)) : Q) ∧
    (((4 * sqTier145) * eb) : Q) > (((2 * (up (tierWidth145 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling145 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier146 : Q := 23342185248960848948227741844644370954430087844977415246695695389540100026676543
theorem dTier146Bracket :
    ((((dTier146 - 2) ^ 3) * mb) : Q) < (((degree146 ^ 3) * nb) : Q) ∧
    (((degree146 ^ 3) * nb) : Q) ≤ (((dTier146 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier146 / 2))) + 1) : Q) = (dTier146 : Q) := by decide +kernel

def sqTier146 : Q := 4831375088829354071829820395450081857359
theorem sqrtTier146 :
    ((sqTier146 ^ 2) : Q) ≤ (dTier146 : Q) ∧
    (dTier146 : Q) < (((sqTier146 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier146 :
    ((2 * (((((nb / dTier146) + ((4 * sqTier146) * eb)) + (dTier146 * (up (tierWidth146 * eb)))) + (32 * mb)) + dTier146)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling146 * eb)) + 2) : Q) < ((nb / dTier146) : Q) ∧
    (((4 * sqTier146) * eb) : Q) < ((nb / dTier146) : Q) ∧
    ((((degree146 * (((((nb / dTier146) + ((4 * sqTier146) * eb)) + (dTier146 * (up (tierWidth146 * eb)))) + (32 * mb)) + dTier146)) / ((3 * dTier146) * (up (1 * eb)))) + (((1 / ((3 * degree146) * b)) * (1 + (((up (tierWidth146 * eb)) + 1) / ((nb / dTier146) - 2)))) / ceiling145)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth146 * eb))) - (up (ceiling146 * eb))) - (up ((j + xi) * ((dTier146 * mb) / degree146)))) : Q) ≥ ((xi * ((dTier146 * mb) / degree146)) : Q) ∧
    ((15 * ((nb / dTier146) + (dTier146 * ((up (tierWidth146 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier146) + (3 * (up (tierWidth146 * eb)))) + (up (ceiling146 * eb)))) + (32 * dTier146)) : Q) ∧
    ((up (tierWidth146 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth146 * eb))) : Q) > ((up (ceiling146 * eb)) : Q) ∧
    ((up (ceiling145 * eb)) : Q) < ((up (ceiling146 * eb)) : Q) ∧
    (((4 * sqTier146) * eb) : Q) > (((2 * (up (tierWidth146 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling146 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier147 : Q := 23321526557605076149867627146334840196994159308301578265037656340777095497378593
theorem dTier147Bracket :
    ((((dTier147 - 2) ^ 3) * mb) : Q) < (((degree147 ^ 3) * nb) : Q) ∧
    (((degree147 ^ 3) * nb) : Q) ≤ (((dTier147 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier147 / 2))) + 1) : Q) = (dTier147 : Q) := by decide +kernel

def sqTier147 : Q := 4829236643363532268171712313035719922967
theorem sqrtTier147 :
    ((sqTier147 ^ 2) : Q) ≤ (dTier147 : Q) ∧
    (dTier147 : Q) < (((sqTier147 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier147 :
    ((2 * (((((nb / dTier147) + ((4 * sqTier147) * eb)) + (dTier147 * (up (tierWidth147 * eb)))) + (32 * mb)) + dTier147)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling147 * eb)) + 2) : Q) < ((nb / dTier147) : Q) ∧
    (((4 * sqTier147) * eb) : Q) < ((nb / dTier147) : Q) ∧
    ((((degree147 * (((((nb / dTier147) + ((4 * sqTier147) * eb)) + (dTier147 * (up (tierWidth147 * eb)))) + (32 * mb)) + dTier147)) / ((3 * dTier147) * (up (1 * eb)))) + (((1 / ((3 * degree147) * b)) * (1 + (((up (tierWidth147 * eb)) + 1) / ((nb / dTier147) - 2)))) / ceiling146)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth147 * eb))) - (up (ceiling147 * eb))) - (up ((j + xi) * ((dTier147 * mb) / degree147)))) : Q) ≥ ((xi * ((dTier147 * mb) / degree147)) : Q) ∧
    ((15 * ((nb / dTier147) + (dTier147 * ((up (tierWidth147 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier147) + (3 * (up (tierWidth147 * eb)))) + (up (ceiling147 * eb)))) + (32 * dTier147)) : Q) ∧
    ((up (tierWidth147 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth147 * eb))) : Q) > ((up (ceiling147 * eb)) : Q) ∧
    ((up (ceiling146 * eb)) : Q) < ((up (ceiling147 * eb)) : Q) ∧
    (((4 * sqTier147) * eb) : Q) > (((2 * (up (tierWidth147 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling147 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dBank1 : Q := 21280278339745574118661908988921983296140360004280304504086439182513780088230599
theorem dBank1Bracket :
    ((((dBank1 - 2) ^ 3) * mb) : Q) < (((bridgeDegree1 ^ 3) * nb) : Q) ∧
    (((bridgeDegree1 ^ 3) * nb) : Q) ≤ (((dBank1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank1 / 2))) + 1) : Q) = (dBank1 : Q) := by decide +kernel

def sqBank1 : Q := 4613055206665705417337113186744941293675
theorem sqrtBank1 :
    ((sqBank1 ^ 2) : Q) ≤ (dBank1 : Q) ∧
    (dBank1 : Q) < (((sqBank1 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank1Capacity :
    (((4 * sqBank1) * eb) : Q) > ((((3 * (up (bridgeHeight1 * eb))) + (2 * (up (entryWidth1 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight1 * eb)) : Q) < ((up (ceiling147 * eb)) : Q) ∧
    ((up (ceiling147 * eb)) : Q) < ((up (bridgeParent1 * eb)) : Q) ∧
    (((up (bridgeParent1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1entry :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (bridgeHeight1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (entryWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling147)) : Q) < ((entry1Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth1 * eb))) - ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb)))) - (up ((entry1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (entryWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (entryWidth1 * eb)))) + ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb))))) + (32 * dBank1)) : Q) ∧
    ((up (entryWidth1 * eb)) : Q) > (((max (up (bridgeParent1 * eb)) (up (bridgeHeight1 * eb))) + 6) : Q) ∧
    (((up (entryWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1cleanup :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (cleanWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling147)) : Q) < ((cleanup1Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth1 * eb))) - (up (bridgeHeight1 * eb))) - (up ((cleanup1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (cleanWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (cleanWidth1 * eb)))) + (up (bridgeHeight1 * eb)))) + (32 * dBank1)) : Q) ∧
    ((up (cleanWidth1 * eb)) : Q) > (((max (up (bridgeHeight1 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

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
#print axioms dTier31Bracket
#print axioms sqrtTier31
#print axioms roundedTier31
#print axioms dTier32Bracket
#print axioms sqrtTier32
#print axioms roundedTier32
#print axioms dTier33Bracket
#print axioms sqrtTier33
#print axioms roundedTier33
#print axioms dTier34Bracket
#print axioms sqrtTier34
#print axioms roundedTier34
#print axioms dTier35Bracket
#print axioms sqrtTier35
#print axioms roundedTier35
#print axioms dTier36Bracket
#print axioms sqrtTier36
#print axioms roundedTier36
#print axioms dTier37Bracket
#print axioms sqrtTier37
#print axioms roundedTier37
#print axioms dTier38Bracket
#print axioms sqrtTier38
#print axioms roundedTier38
#print axioms dTier39Bracket
#print axioms sqrtTier39
#print axioms roundedTier39
#print axioms dTier40Bracket
#print axioms sqrtTier40
#print axioms roundedTier40
#print axioms dTier41Bracket
#print axioms sqrtTier41
#print axioms roundedTier41
#print axioms dTier42Bracket
#print axioms sqrtTier42
#print axioms roundedTier42
#print axioms dTier43Bracket
#print axioms sqrtTier43
#print axioms roundedTier43
#print axioms dTier44Bracket
#print axioms sqrtTier44
#print axioms roundedTier44
#print axioms dTier45Bracket
#print axioms sqrtTier45
#print axioms roundedTier45
#print axioms dTier46Bracket
#print axioms sqrtTier46
#print axioms roundedTier46
#print axioms dTier47Bracket
#print axioms sqrtTier47
#print axioms roundedTier47
#print axioms dTier48Bracket
#print axioms sqrtTier48
#print axioms roundedTier48
#print axioms dTier49Bracket
#print axioms sqrtTier49
#print axioms roundedTier49
#print axioms dTier50Bracket
#print axioms sqrtTier50
#print axioms roundedTier50
#print axioms dTier51Bracket
#print axioms sqrtTier51
#print axioms roundedTier51
#print axioms dTier52Bracket
#print axioms sqrtTier52
#print axioms roundedTier52
#print axioms dTier53Bracket
#print axioms sqrtTier53
#print axioms roundedTier53
#print axioms dTier54Bracket
#print axioms sqrtTier54
#print axioms roundedTier54
#print axioms dTier55Bracket
#print axioms sqrtTier55
#print axioms roundedTier55
#print axioms dTier56Bracket
#print axioms sqrtTier56
#print axioms roundedTier56
#print axioms dTier57Bracket
#print axioms sqrtTier57
#print axioms roundedTier57
#print axioms dTier58Bracket
#print axioms sqrtTier58
#print axioms roundedTier58
#print axioms dTier59Bracket
#print axioms sqrtTier59
#print axioms roundedTier59
#print axioms dTier60Bracket
#print axioms sqrtTier60
#print axioms roundedTier60
#print axioms dTier61Bracket
#print axioms sqrtTier61
#print axioms roundedTier61
#print axioms dTier62Bracket
#print axioms sqrtTier62
#print axioms roundedTier62
#print axioms dTier63Bracket
#print axioms sqrtTier63
#print axioms roundedTier63
#print axioms dTier64Bracket
#print axioms sqrtTier64
#print axioms roundedTier64
#print axioms dTier65Bracket
#print axioms sqrtTier65
#print axioms roundedTier65
#print axioms dTier66Bracket
#print axioms sqrtTier66
#print axioms roundedTier66
#print axioms dTier67Bracket
#print axioms sqrtTier67
#print axioms roundedTier67
#print axioms dTier68Bracket
#print axioms sqrtTier68
#print axioms roundedTier68
#print axioms dTier69Bracket
#print axioms sqrtTier69
#print axioms roundedTier69
#print axioms dTier70Bracket
#print axioms sqrtTier70
#print axioms roundedTier70
#print axioms dTier71Bracket
#print axioms sqrtTier71
#print axioms roundedTier71
#print axioms dTier72Bracket
#print axioms sqrtTier72
#print axioms roundedTier72
#print axioms dTier73Bracket
#print axioms sqrtTier73
#print axioms roundedTier73
#print axioms dTier74Bracket
#print axioms sqrtTier74
#print axioms roundedTier74
#print axioms dTier75Bracket
#print axioms sqrtTier75
#print axioms roundedTier75
#print axioms dTier76Bracket
#print axioms sqrtTier76
#print axioms roundedTier76
#print axioms dTier77Bracket
#print axioms sqrtTier77
#print axioms roundedTier77
#print axioms dTier78Bracket
#print axioms sqrtTier78
#print axioms roundedTier78
#print axioms dTier79Bracket
#print axioms sqrtTier79
#print axioms roundedTier79
#print axioms dTier80Bracket
#print axioms sqrtTier80
#print axioms roundedTier80
#print axioms dTier81Bracket
#print axioms sqrtTier81
#print axioms roundedTier81
#print axioms dTier82Bracket
#print axioms sqrtTier82
#print axioms roundedTier82
#print axioms dTier83Bracket
#print axioms sqrtTier83
#print axioms roundedTier83
#print axioms dTier84Bracket
#print axioms sqrtTier84
#print axioms roundedTier84
#print axioms dTier85Bracket
#print axioms sqrtTier85
#print axioms roundedTier85
#print axioms dTier86Bracket
#print axioms sqrtTier86
#print axioms roundedTier86
#print axioms dTier87Bracket
#print axioms sqrtTier87
#print axioms roundedTier87
#print axioms dTier88Bracket
#print axioms sqrtTier88
#print axioms roundedTier88
#print axioms dTier89Bracket
#print axioms sqrtTier89
#print axioms roundedTier89
#print axioms dTier90Bracket
#print axioms sqrtTier90
#print axioms roundedTier90
#print axioms dTier91Bracket
#print axioms sqrtTier91
#print axioms roundedTier91
#print axioms dTier92Bracket
#print axioms sqrtTier92
#print axioms roundedTier92
#print axioms dTier93Bracket
#print axioms sqrtTier93
#print axioms roundedTier93
#print axioms dTier94Bracket
#print axioms sqrtTier94
#print axioms roundedTier94
#print axioms dTier95Bracket
#print axioms sqrtTier95
#print axioms roundedTier95
#print axioms dTier96Bracket
#print axioms sqrtTier96
#print axioms roundedTier96
#print axioms dTier97Bracket
#print axioms sqrtTier97
#print axioms roundedTier97
#print axioms dTier98Bracket
#print axioms sqrtTier98
#print axioms roundedTier98
#print axioms dTier99Bracket
#print axioms sqrtTier99
#print axioms roundedTier99
#print axioms dTier100Bracket
#print axioms sqrtTier100
#print axioms roundedTier100
#print axioms dTier101Bracket
#print axioms sqrtTier101
#print axioms roundedTier101
#print axioms dTier102Bracket
#print axioms sqrtTier102
#print axioms roundedTier102
#print axioms dTier103Bracket
#print axioms sqrtTier103
#print axioms roundedTier103
#print axioms dTier104Bracket
#print axioms sqrtTier104
#print axioms roundedTier104
#print axioms dTier105Bracket
#print axioms sqrtTier105
#print axioms roundedTier105
#print axioms dTier106Bracket
#print axioms sqrtTier106
#print axioms roundedTier106
#print axioms dTier107Bracket
#print axioms sqrtTier107
#print axioms roundedTier107
#print axioms dTier108Bracket
#print axioms sqrtTier108
#print axioms roundedTier108
#print axioms dTier109Bracket
#print axioms sqrtTier109
#print axioms roundedTier109
#print axioms dTier110Bracket
#print axioms sqrtTier110
#print axioms roundedTier110
#print axioms dTier111Bracket
#print axioms sqrtTier111
#print axioms roundedTier111
#print axioms dTier112Bracket
#print axioms sqrtTier112
#print axioms roundedTier112
#print axioms dTier113Bracket
#print axioms sqrtTier113
#print axioms roundedTier113
#print axioms dTier114Bracket
#print axioms sqrtTier114
#print axioms roundedTier114
#print axioms dTier115Bracket
#print axioms sqrtTier115
#print axioms roundedTier115
#print axioms dTier116Bracket
#print axioms sqrtTier116
#print axioms roundedTier116
#print axioms dTier117Bracket
#print axioms sqrtTier117
#print axioms roundedTier117
#print axioms dTier118Bracket
#print axioms sqrtTier118
#print axioms roundedTier118
#print axioms dTier119Bracket
#print axioms sqrtTier119
#print axioms roundedTier119
#print axioms dTier120Bracket
#print axioms sqrtTier120
#print axioms roundedTier120
#print axioms dTier121Bracket
#print axioms sqrtTier121
#print axioms roundedTier121
#print axioms dTier122Bracket
#print axioms sqrtTier122
#print axioms roundedTier122
#print axioms dTier123Bracket
#print axioms sqrtTier123
#print axioms roundedTier123
#print axioms dTier124Bracket
#print axioms sqrtTier124
#print axioms roundedTier124
#print axioms dTier125Bracket
#print axioms sqrtTier125
#print axioms roundedTier125
#print axioms dTier126Bracket
#print axioms sqrtTier126
#print axioms roundedTier126
#print axioms dTier127Bracket
#print axioms sqrtTier127
#print axioms roundedTier127
#print axioms dTier128Bracket
#print axioms sqrtTier128
#print axioms roundedTier128
#print axioms dTier129Bracket
#print axioms sqrtTier129
#print axioms roundedTier129
#print axioms dTier130Bracket
#print axioms sqrtTier130
#print axioms roundedTier130
#print axioms dTier131Bracket
#print axioms sqrtTier131
#print axioms roundedTier131
#print axioms dTier132Bracket
#print axioms sqrtTier132
#print axioms roundedTier132
#print axioms dTier133Bracket
#print axioms sqrtTier133
#print axioms roundedTier133
#print axioms dTier134Bracket
#print axioms sqrtTier134
#print axioms roundedTier134
#print axioms dTier135Bracket
#print axioms sqrtTier135
#print axioms roundedTier135
#print axioms dTier136Bracket
#print axioms sqrtTier136
#print axioms roundedTier136
#print axioms dTier137Bracket
#print axioms sqrtTier137
#print axioms roundedTier137
#print axioms dTier138Bracket
#print axioms sqrtTier138
#print axioms roundedTier138
#print axioms dTier139Bracket
#print axioms sqrtTier139
#print axioms roundedTier139
#print axioms dTier140Bracket
#print axioms sqrtTier140
#print axioms roundedTier140
#print axioms dTier141Bracket
#print axioms sqrtTier141
#print axioms roundedTier141
#print axioms dTier142Bracket
#print axioms sqrtTier142
#print axioms roundedTier142
#print axioms dTier143Bracket
#print axioms sqrtTier143
#print axioms roundedTier143
#print axioms dTier144Bracket
#print axioms sqrtTier144
#print axioms roundedTier144
#print axioms dTier145Bracket
#print axioms sqrtTier145
#print axioms roundedTier145
#print axioms dTier146Bracket
#print axioms sqrtTier146
#print axioms roundedTier146
#print axioms dTier147Bracket
#print axioms sqrtTier147
#print axioms roundedTier147
#print axioms dBank1Bracket
#print axioms sqrtBank1
#print axioms Bank1Capacity
#print axioms roundedBank1entry
#print axioms roundedBank1cleanup
end Rounded15
