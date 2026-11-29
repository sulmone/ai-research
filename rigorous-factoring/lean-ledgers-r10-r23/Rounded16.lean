import Round16

open Ledger
open Round16
namespace Rounded16
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 22394959586113199429639437555008372897366759814028320454300490758740692378566487
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4732331305615996221365569227646426746821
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

def tupleBits : Q := (2 ^ 20)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((21 + 3) : Q) ∧
    ((1 / (2 ^ 26)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 14)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 26) - 14) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 26) - 1) : Q) > (16 : Q) ∧
    ((((tupleBits / 4) - 14) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def yBits : Q := (1 + (up (v * eb)))
def ell : Q := 4328693299054314581599705570150381163844725
theorem splitRace :
    ((2 ^ 275) : Q) ≤ (yBits : Q) ∧
    (yBits : Q) < ((2 ^ 276) : Q) ∧
    (yBits : Q) < (nb : Q) ∧
    (((ell - 1) ^ 2) : Q) < ((yBits * 276) : Q) ∧
    ((yBits * 276) : Q) ≤ ((ell ^ 2) : Q) ∧
    (ell : Q) ≥ (1200 : Q) ∧
    ((ell + (up ((101 * ell) / 100))) : Q) < ((xi * scaleOld) : Q) := by decide +kernel

def dTier1 : Q := 28912406187561991360306039507881392068145921782883446966008651982146795643428281
theorem dTier1Bracket :
    ((((dTier1 - 2) ^ 3) * mb) : Q) < (((degree1 ^ 3) * nb) : Q) ∧
    (((degree1 ^ 3) * nb) : Q) ≤ (((dTier1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier1 / 2))) + 1) : Q) = (dTier1 : Q) := by decide +kernel

def sqTier1 : Q := 5377025775236900550774272384525089844864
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

def dTier2 : Q := 28818264312479544244322763256198442764105233240860243509089665192217218016433913
theorem dTier2Bracket :
    ((((dTier2 - 2) ^ 3) * mb) : Q) < (((degree2 ^ 3) * nb) : Q) ∧
    (((degree2 ^ 3) * nb) : Q) ≤ (((dTier2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier2 / 2))) + 1) : Q) = (dTier2 : Q) := by decide +kernel

def sqTier2 : Q := 5368264553138150273767224839492414224957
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

def dTier3 : Q := 28707402400510698451348339410712338850794525738132503166446739199298217448599149
theorem dTier3Bracket :
    ((((dTier3 - 2) ^ 3) * mb) : Q) < (((degree3 ^ 3) * nb) : Q) ∧
    (((degree3 ^ 3) * nb) : Q) ≤ (((dTier3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier3 / 2))) + 1) : Q) = (dTier3 : Q) := by decide +kernel

def sqTier3 : Q := 5357928928281029228619637448032773756036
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

def dTier4 : Q := 28578117042029788344934830509491646847806498158109556685502406275012681460487673
theorem dTier4Bracket :
    ((((dTier4 - 2) ^ 3) * mb) : Q) < (((degree4 ^ 3) * nb) : Q) ∧
    (((degree4 ^ 3) * nb) : Q) ≤ (((dTier4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier4 / 2))) + 1) : Q) = (dTier4 : Q) := by decide +kernel

def sqTier4 : Q := 5345850450772990745030785122093005668899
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

def dTier5 : Q := 28429049249368670708980569885476720310134092250831919273024749384085905113801107
theorem dTier5Bracket :
    ((((dTier5 - 2) ^ 3) * mb) : Q) < (((degree5 ^ 3) * nb) : Q) ∧
    (((degree5 ^ 3) * nb) : Q) ≤ (((dTier5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier5 / 2))) + 1) : Q) = (dTier5 : Q) := by decide +kernel

def sqTier5 : Q := 5331889838450216021959180190684949715053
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

def dTier6 : Q := 28259406056230801084702323631453519492635304065127340380931700480366023706129715
theorem dTier6Bracket :
    ((((dTier6 - 2) ^ 3) * mb) : Q) < (((degree6 ^ 3) * nb) : Q) ∧
    (((degree6 ^ 3) * nb) : Q) ≤ (((dTier6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier6 / 2))) + 1) : Q) = (dTier6 : Q) := by decide +kernel

def sqTier6 : Q := 5315957680063941318349456380478677264922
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

def dTier7 : Q := 28069198339950839083801708646216282009748097625157059206950753948903912198514297
theorem dTier7Bracket :
    ((((dTier7 - 2) ^ 3) * mb) : Q) < (((degree7 ^ 3) * nb) : Q) ∧
    (((degree7 ^ 3) * nb) : Q) ≤ (((dTier7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier7 / 2))) + 1) : Q) = (dTier7 : Q) := by decide +kernel

def sqTier7 : Q := 5298037215795189097040854114325396741120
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

def dTier8 : Q := 27859457635468305872094570586001857809808418123187037449417801471582638517070837
theorem dTier8Bracket :
    ((((dTier8 - 2) ^ 3) * mb) : Q) < (((degree8 ^ 3) * nb) : Q) ∧
    (((degree8 ^ 3) * nb) : Q) ≤ (((dTier8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier8 / 2))) + 1) : Q) = (dTier8 : Q) := by decide +kernel

def sqTier8 : Q := 5278205910673465368049748459324455822231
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

def dTier9 : Q := 27632385522446515049605550734365048673265018590061587422789148712407569470628445
theorem dTier9Bracket :
    ((((dTier9 - 2) ^ 3) * mb) : Q) < (((degree9 ^ 3) * nb) : Q) ∧
    (((degree9 ^ 3) * nb) : Q) ≤ (((dTier9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier9 / 2))) + 1) : Q) = (dTier9 : Q) := by decide +kernel

def sqTier9 : Q := 5256651550411774730382879601919130010026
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

def dTier10 : Q := 27391384699650131688780367385901738593696980541476178026831794774244689013350683
theorem dTier10Bracket :
    ((((dTier10 - 2) ^ 3) * mb) : Q) < (((degree10 ^ 3) * nb) : Q) ∧
    (((degree10 ^ 3) * nb) : Q) ≤ (((dTier10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier10 / 2))) + 1) : Q) = (dTier10 : Q) := by decide +kernel

def sqTier10 : Q := 5233677932357906534690093564810501549733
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

def dTier11 : Q := 27140933261290521119838031998438643103105643584980467952085871849307364945712437
theorem dTier11Bracket :
    ((((dTier11 - 2) ^ 3) * mb) : Q) < (((degree11 ^ 3) * nb) : Q) ∧
    (((degree11 ^ 3) * nb) : Q) ≤ (((dTier11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier11 / 2))) + 1) : Q) = (dTier11 : Q) := by decide +kernel

def sqTier11 : Q := 5209696081470638064329777149129110939491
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

def dTier12 : Q := 26886294779192276218663028119148216348915950722127030040738561562243561891558359
theorem dTier12Bracket :
    ((((dTier12 - 2) ^ 3) * mb) : Q) < (((degree12 ^ 3) * nb) : Q) ∧
    (((degree12 ^ 3) * nb) : Q) ≤ (((dTier12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier12 / 2))) + 1) : Q) = (dTier12 : Q) := by decide +kernel

def sqTier12 : Q := 5185199589137555678731280806093286239574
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

def dTier13 : Q := 26633095317400545988983189243303203099387104791075186557328506588183715850711129
theorem dTier13Bracket :
    ((((dTier13 - 2) ^ 3) * mb) : Q) < (((degree13 ^ 3) * nb) : Q) ∧
    (((degree13 ^ 3) * nb) : Q) ≤ (((dTier13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier13 / 2))) + 1) : Q) = (dTier13 : Q) := by decide +kernel

def sqTier13 : Q := 5160726239338853555284311556695071682805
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

def dTier14 : Q := 26386835441573152987583318930267134969003467495354819755354987035109718512040195
theorem dTier14Bracket :
    ((((dTier14 - 2) ^ 3) * mb) : Q) < (((degree14 ^ 3) * nb) : Q) ∧
    (((degree14 ^ 3) * nb) : Q) ≤ (((dTier14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier14 / 2))) + 1) : Q) = (dTier14 : Q) := by decide +kernel

def sqTier14 : Q := 5136811797367424769255987399104269673710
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

def dTier15 : Q := 26152424684567599448650035579638807716365326700618448305573798953976295336819895
theorem dTier15Bracket :
    ((((dTier15 - 2) ^ 3) * mb) : Q) < (((degree15 ^ 3) * nb) : Q) ∧
    (((degree15 ^ 3) * nb) : Q) ≤ (((dTier15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier15 / 2))) + 1) : Q) = (dTier15 : Q) := by decide +kernel

def sqTier15 : Q := 5113944141713673376740614841511470485897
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

def dTier16 : Q := 25933820077173750555396481793443370663211015709489809435844484572635014305209667
theorem dTier16Bracket :
    ((((dTier16 - 2) ^ 3) * mb) : Q) < (((degree16 ^ 3) * nb) : Q) ∧
    (((degree16 ^ 3) * nb) : Q) ≤ (((dTier16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier16 / 2))) + 1) : Q) = (dTier16 : Q) := by decide +kernel

def sqTier16 : Q := 5092525903436697351267824981433288994533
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

def dTier17 : Q := 25733818514025370964739342258099625760711538991534352535251885480710894609237483
theorem dTier17Bracket :
    ((((dTier17 - 2) ^ 3) * mb) : Q) < (((degree17 ^ 3) * nb) : Q) ∧
    (((degree17 ^ 3) * nb) : Q) ≤ (((dTier17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier17 / 2))) + 1) : Q) = (dTier17 : Q) := by decide +kernel

def sqTier17 : Q := 5072851122793312467342501835327721029038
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

def dTier18 : Q := 25554013792556617651772241403263998595780297994621664864267700017041079250570467
theorem dTier18Bracket :
    ((((dTier18 - 2) ^ 3) * mb) : Q) < (((degree18 ^ 3) * nb) : Q) ∧
    (((degree18 ^ 3) * nb) : Q) ≤ (((dTier18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier18 / 2))) + 1) : Q) = (dTier18 : Q) := by decide +kernel

def sqTier18 : Q := 5055097802471938094418446608552944073172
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

def dTier19 : Q := 25394894093170209487956623245265670961413114490148030696898052631012682145901167
theorem dTier19Bracket :
    ((((dTier19 - 2) ^ 3) * mb) : Q) < (((degree19 ^ 3) * nb) : Q) ∧
    (((degree19 ^ 3) * nb) : Q) ≤ (((dTier19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier19 / 2))) + 1) : Q) = (dTier19 : Q) := by decide +kernel

def sqTier19 : Q := 5039334687552535390536497609636772973199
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

def dTier20 : Q := 25256031830283403946233737518539559516042398008287843873482819435438157078389271
theorem dTier20Bracket :
    ((((dTier20 - 2) ^ 3) * mb) : Q) < (((degree20 ^ 3) * nb) : Q) ∧
    (((degree20 ^ 3) * nb) : Q) ≤ (((dTier20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier20 / 2))) + 1) : Q) = (dTier20 : Q) := by decide +kernel

def sqTier20 : Q := 5025537964266452931939560645372568851868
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

def dTier21 : Q := 25136316624822643252877926556144119693827646866857153437828675899326924597226407
theorem dTier21Bracket :
    ((((dTier21 - 2) ^ 3) * mb) : Q) < (((degree21 ^ 3) * nb) : Q) ∧
    (((degree21 ^ 3) * nb) : Q) ≤ (((dTier21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier21 / 2))) + 1) : Q) = (dTier21 : Q) := by decide +kernel

def sqTier21 : Q := 5013613130749384341938280912412746270822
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

def dTier22 : Q := 25034188579417781299253791924281667830595595721903660080202541198476927870164337
theorem dTier22Bracket :
    ((((dTier22 - 2) ^ 3) * mb) : Q) < (((degree22 ^ 3) * nb) : Q) ∧
    (((degree22 ^ 3) * nb) : Q) ≤ (((dTier22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier22 / 2))) + 1) : Q) = (dTier22 : Q) := by decide +kernel

def sqTier22 : Q := 5003417689881365611036934816253270670703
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

def dTier23 : Q := 24947843022259872512282716137608057801363543244423042626495543289554130725996625
theorem dTier23Bracket :
    ((((dTier23 - 2) ^ 3) * mb) : Q) < (((degree23 ^ 3) * nb) : Q) ∧
    (((degree23 ^ 3) * nb) : Q) ≤ (((dTier23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier23 / 2))) + 1) : Q) = (dTier23 : Q) := by decide +kernel

def sqTier23 : Q := 4994781579034249672970688984907607974675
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

def dTier24 : Q := 24875393685820116279489236511589991318689277347798601379074335446250359566231553
theorem dTier24Bracket :
    ((((dTier24 - 2) ^ 3) * mb) : Q) < (((degree24 ^ 3) * nb) : Q) ∧
    (((degree24 ^ 3) * nb) : Q) ≤ (((dTier24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier24 / 2))) + 1) : Q) = (dTier24 : Q) := by decide +kernel

def sqTier24 : Q := 4987523803032935529078632024577257130639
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

def dTier25 : Q := 24814990738673269478234364884914709159032129054245270970398613071734535877279457
theorem dTier25Bracket :
    ((((dTier25 - 2) ^ 3) * mb) : Q) < (((degree25 ^ 3) * nb) : Q) ∧
    (((degree25 ^ 3) * nb) : Q) ≤ (((dTier25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier25 / 2))) + 1) : Q) = (dTier25 : Q) := by decide +kernel

def sqTier25 : Q := 4981464718200187100290759302110938551865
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

def dTier26 : Q := 24764898542193638746789534542750074078319819396252861888356350616210861140352019
theorem dTier26Bracket :
    ((((dTier26 - 2) ^ 3) * mb) : Q) < (((degree26 ^ 3) * nb) : Q) ∧
    (((degree26 ^ 3) * nb) : Q) ≤ (((dTier26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier26 / 2))) + 1) : Q) = (dTier26 : Q) := by decide +kernel

def sqTier26 : Q := 4976434320092413190613655516401016044182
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

def dTier27 : Q := 24723540092352278933047002859338014968671994834571961205878138520964379085588907
theorem dTier27Bracket :
    ((((dTier27 - 2) ^ 3) * mb) : Q) < (((degree27 ^ 3) * nb) : Q) ∧
    (((degree27 ^ 3) * nb) : Q) ≤ (((dTier27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier27 / 2))) + 1) : Q) = (dTier27 : Q) := by decide +kernel

def sqTier27 : Q := 4972277153614054017482273330043384141204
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

def dTier28 : Q := 24689516888419108838876367342928887690696024757367802564628231247572659110657041
theorem dTier28Bracket :
    ((((dTier28 - 2) ^ 3) * mb) : Q) < (((degree28 ^ 3) * nb) : Q) ∧
    (((degree28 ^ 3) * nb) : Q) ≤ (((dTier28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier28 / 2))) + 1) : Q) = (dTier28 : Q) := by decide +kernel

def sqTier28 : Q := 4968854685782137947878488579045385624269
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

def dTier29 : Q := 24661611870170165146098491568005543982623627109000744916796763777216002711411565
theorem dTier29Bracket :
    ((((dTier29 - 2) ^ 3) * mb) : Q) < (((degree29 ^ 3) * nb) : Q) ∧
    (((degree29 ^ 3) * nb) : Q) ≤ (((dTier29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier29 / 2))) + 1) : Q) = (dTier29 : Q) := by decide +kernel

def sqTier29 : Q := 4966045898918994601412153570331425576528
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

def dTier30 : Q := 24638781136134047707016517355092348050732850813826594212466069693953634249820575
theorem dTier30Bracket :
    ((((dTier30 - 2) ^ 3) * mb) : Q) < (((degree30 ^ 3) * nb) : Q) ∧
    (((degree30 ^ 3) * nb) : Q) ≤ (((dTier30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier30 / 2))) + 1) : Q) = (dTier30 : Q) := by decide +kernel

def sqTier30 : Q := 4963746683316348256516824464195881032901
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

def dBank1 : Q := 23306971514959438320439233654533600752915632385640333504475623866562711525204941
theorem dBank1Bracket :
    ((((dBank1 - 2) ^ 3) * mb) : Q) < (((bridgeDegree1 ^ 3) * nb) : Q) ∧
    (((bridgeDegree1 ^ 3) * nb) : Q) ≤ (((dBank1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank1 / 2))) + 1) : Q) = (dBank1 : Q) := by decide +kernel

def sqBank1 : Q := 4827729436801469958744067400524926978516
theorem sqrtBank1 :
    ((sqBank1 ^ 2) : Q) ≤ (dBank1 : Q) ∧
    (dBank1 : Q) < (((sqBank1 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank1Capacity :
    (((4 * sqBank1) * eb) : Q) > ((((3 * (up (bridgeHeight1 * eb))) + (2 * (up (entryWidth1 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight1 * eb)) : Q) < ((up (ceiling30 * eb)) : Q) ∧
    ((up (ceiling30 * eb)) : Q) < ((up (bridgeParent1 * eb)) : Q) ∧
    (((up (bridgeParent1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1entry :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (bridgeHeight1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (entryWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling30)) : Q) < ((entry1Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth1 * eb))) - ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb)))) - (up ((entry1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (entryWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (entryWidth1 * eb)))) + ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb))))) + (32 * dBank1)) : Q) ∧
    ((up (entryWidth1 * eb)) : Q) > (((max (up (bridgeParent1 * eb)) (up (bridgeHeight1 * eb))) + 6) : Q) ∧
    (((up (entryWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1cleanup :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (cleanWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling30)) : Q) < ((cleanup1Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth1 * eb))) - (up (bridgeHeight1 * eb))) - (up ((cleanup1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (cleanWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (cleanWidth1 * eb)))) + (up (bridgeHeight1 * eb)))) + (32 * dBank1)) : Q) ∧
    ((up (cleanWidth1 * eb)) : Q) > (((max (up (bridgeHeight1 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

def dBank2 : Q := 21077609022224187698484176522360821550462832766144301604047520714108886944533165
theorem dBank2Bracket :
    ((((dBank2 - 2) ^ 3) * mb) : Q) < (((bridgeDegree2 ^ 3) * nb) : Q) ∧
    (((bridgeDegree2 ^ 3) * nb) : Q) ≤ (((dBank2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank2 / 2))) + 1) : Q) = (dBank2 : Q) := by decide +kernel

def sqBank2 : Q := 4591035724346325286224698882182146351029
theorem sqrtBank2 :
    ((sqBank2 ^ 2) : Q) ≤ (dBank2 : Q) ∧
    (dBank2 : Q) < (((sqBank2 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank2Capacity :
    (((4 * sqBank2) * eb) : Q) > ((((3 * (up (bridgeHeight2 * eb))) + (2 * (up (entryWidth2 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight2 * eb)) : Q) < ((up (bridgeParent1 * eb)) : Q) ∧
    ((up (bridgeParent1 * eb)) : Q) < ((up (bridgeParent2 * eb)) : Q) ∧
    (((up (bridgeParent2 * eb)) + 3) : Q) < ((nb / dBank2) : Q) := by decide +kernel

theorem roundedBank2entry :
    ((2 * (((((nb / dBank2) + ((4 * sqBank2) * eb)) + (dBank2 * (up (entryWidth2 * eb)))) + (32 * mb)) + dBank2)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent2 * eb)) + 2) : Q) < ((nb / dBank2) : Q) ∧
    (((4 * sqBank2) * eb) : Q) < ((nb / dBank2) : Q) ∧
    ((((bridgeDegree2 * (((((nb / dBank2) + ((4 * sqBank2) * eb)) + (dBank2 * (up (entryWidth2 * eb)))) + (32 * mb)) + dBank2)) / ((3 * dBank2) * (up (bridgeHeight2 * eb)))) + (((1 / ((3 * bridgeDegree2) * b)) * (1 + (((up (entryWidth2 * eb)) + 1) / ((nb / dBank2) - 2)))) / bridgeParent1)) : Q) < ((entry2Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth2 * eb))) - ((up (bridgeParent2 * eb)) + (up (bridgeHeight2 * eb)))) - (up ((entry2Joint + xi) * ((dBank2 * mb) / bridgeDegree2)))) : Q) ≥ ((xi * ((dBank2 * mb) / bridgeDegree2)) : Q) ∧
    ((15 * ((nb / dBank2) + (dBank2 * ((up (entryWidth2 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank2) + (3 * (up (entryWidth2 * eb)))) + ((up (bridgeParent2 * eb)) + (up (bridgeHeight2 * eb))))) + (32 * dBank2)) : Q) ∧
    ((up (entryWidth2 * eb)) : Q) > (((max (up (bridgeParent2 * eb)) (up (bridgeHeight2 * eb))) + 6) : Q) ∧
    (((up (entryWidth2 * eb)) + 3) : Q) < ((nb / dBank2) : Q) := by decide +kernel

theorem roundedBank2cleanup :
    ((2 * (((((nb / dBank2) + ((4 * sqBank2) * eb)) + (dBank2 * (up (cleanWidth2 * eb)))) + (32 * mb)) + dBank2)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight2 * eb)) + 2) : Q) < ((nb / dBank2) : Q) ∧
    (((4 * sqBank2) * eb) : Q) < ((nb / dBank2) : Q) ∧
    ((((bridgeDegree2 * (((((nb / dBank2) + ((4 * sqBank2) * eb)) + (dBank2 * (up (cleanWidth2 * eb)))) + (32 * mb)) + dBank2)) / ((3 * dBank2) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree2) * b)) * (1 + (((up (cleanWidth2 * eb)) + 1) / ((nb / dBank2) - 2)))) / bridgeParent1)) : Q) < ((cleanup2Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth2 * eb))) - (up (bridgeHeight2 * eb))) - (up ((cleanup2Joint + xi) * ((dBank2 * mb) / bridgeDegree2)))) : Q) ≥ ((xi * ((dBank2 * mb) / bridgeDegree2)) : Q) ∧
    ((15 * ((nb / dBank2) + (dBank2 * ((up (cleanWidth2 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank2) + (3 * (up (cleanWidth2 * eb)))) + (up (bridgeHeight2 * eb)))) + (32 * dBank2)) : Q) ∧
    ((up (cleanWidth2 * eb)) : Q) > (((max (up (bridgeHeight2 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth2 * eb)) + 3) : Q) < ((nb / dBank2) : Q) := by decide +kernel

def dBank3 : Q := 19253585164531709916884584323310365839365087622920275503697254498464848651256255
theorem dBank3Bracket :
    ((((dBank3 - 2) ^ 3) * mb) : Q) < (((bridgeDegree3 ^ 3) * nb) : Q) ∧
    (((bridgeDegree3 ^ 3) * nb) : Q) ≤ (((dBank3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank3 / 2))) + 1) : Q) = (dBank3 : Q) := by decide +kernel

def sqBank3 : Q := 4387890742091433378820924190248189549280
theorem sqrtBank3 :
    ((sqBank3 ^ 2) : Q) ≤ (dBank3 : Q) ∧
    (dBank3 : Q) < (((sqBank3 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank3Capacity :
    (((4 * sqBank3) * eb) : Q) > ((((3 * (up (bridgeHeight3 * eb))) + (2 * (up (entryWidth3 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight3 * eb)) : Q) < ((up (bridgeParent2 * eb)) : Q) ∧
    ((up (bridgeParent2 * eb)) : Q) < ((up (bridgeParent3 * eb)) : Q) ∧
    (((up (bridgeParent3 * eb)) + 3) : Q) < ((nb / dBank3) : Q) := by decide +kernel

theorem roundedBank3entry :
    ((2 * (((((nb / dBank3) + ((4 * sqBank3) * eb)) + (dBank3 * (up (entryWidth3 * eb)))) + (32 * mb)) + dBank3)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent3 * eb)) + 2) : Q) < ((nb / dBank3) : Q) ∧
    (((4 * sqBank3) * eb) : Q) < ((nb / dBank3) : Q) ∧
    ((((bridgeDegree3 * (((((nb / dBank3) + ((4 * sqBank3) * eb)) + (dBank3 * (up (entryWidth3 * eb)))) + (32 * mb)) + dBank3)) / ((3 * dBank3) * (up (bridgeHeight3 * eb)))) + (((1 / ((3 * bridgeDegree3) * b)) * (1 + (((up (entryWidth3 * eb)) + 1) / ((nb / dBank3) - 2)))) / bridgeParent2)) : Q) < ((entry3Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth3 * eb))) - ((up (bridgeParent3 * eb)) + (up (bridgeHeight3 * eb)))) - (up ((entry3Joint + xi) * ((dBank3 * mb) / bridgeDegree3)))) : Q) ≥ ((xi * ((dBank3 * mb) / bridgeDegree3)) : Q) ∧
    ((15 * ((nb / dBank3) + (dBank3 * ((up (entryWidth3 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank3) + (3 * (up (entryWidth3 * eb)))) + ((up (bridgeParent3 * eb)) + (up (bridgeHeight3 * eb))))) + (32 * dBank3)) : Q) ∧
    ((up (entryWidth3 * eb)) : Q) > (((max (up (bridgeParent3 * eb)) (up (bridgeHeight3 * eb))) + 6) : Q) ∧
    (((up (entryWidth3 * eb)) + 3) : Q) < ((nb / dBank3) : Q) := by decide +kernel

theorem roundedBank3cleanup :
    ((2 * (((((nb / dBank3) + ((4 * sqBank3) * eb)) + (dBank3 * (up (cleanWidth3 * eb)))) + (32 * mb)) + dBank3)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight3 * eb)) + 2) : Q) < ((nb / dBank3) : Q) ∧
    (((4 * sqBank3) * eb) : Q) < ((nb / dBank3) : Q) ∧
    ((((bridgeDegree3 * (((((nb / dBank3) + ((4 * sqBank3) * eb)) + (dBank3 * (up (cleanWidth3 * eb)))) + (32 * mb)) + dBank3)) / ((3 * dBank3) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree3) * b)) * (1 + (((up (cleanWidth3 * eb)) + 1) / ((nb / dBank3) - 2)))) / bridgeParent2)) : Q) < ((cleanup3Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth3 * eb))) - (up (bridgeHeight3 * eb))) - (up ((cleanup3Joint + xi) * ((dBank3 * mb) / bridgeDegree3)))) : Q) ≥ ((xi * ((dBank3 * mb) / bridgeDegree3)) : Q) ∧
    ((15 * ((nb / dBank3) + (dBank3 * ((up (cleanWidth3 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank3) + (3 * (up (cleanWidth3 * eb)))) + (up (bridgeHeight3 * eb)))) + (32 * dBank3)) : Q) ∧
    ((up (cleanWidth3 * eb)) : Q) > (((max (up (bridgeHeight3 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth3 * eb)) + 3) : Q) < ((nb / dBank3) : Q) := by decide +kernel

def dBank4 : Q := 18240238576924777815995921990504557110977451432240261003502662156440382932769085
theorem dBank4Bracket :
    ((((dBank4 - 2) ^ 3) * mb) : Q) < (((bridgeDegree4 ^ 3) * nb) : Q) ∧
    (((bridgeDegree4 ^ 3) * nb) : Q) ≤ (((dBank4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank4 / 2))) + 1) : Q) = (dBank4 : Q) := by decide +kernel

def sqBank4 : Q := 4270859231691531391580733924330433024362
theorem sqrtBank4 :
    ((sqBank4 ^ 2) : Q) ≤ (dBank4 : Q) ∧
    (dBank4 : Q) < (((sqBank4 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank4Capacity :
    (((4 * sqBank4) * eb) : Q) > ((((3 * (up (bridgeHeight4 * eb))) + (2 * (up (entryWidth4 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight4 * eb)) : Q) < ((up (bridgeParent3 * eb)) : Q) ∧
    ((up (bridgeParent3 * eb)) : Q) < ((up (bridgeParent4 * eb)) : Q) ∧
    (((up (bridgeParent4 * eb)) + 3) : Q) < ((nb / dBank4) : Q) := by decide +kernel

theorem roundedBank4entry :
    ((2 * (((((nb / dBank4) + ((4 * sqBank4) * eb)) + (dBank4 * (up (entryWidth4 * eb)))) + (32 * mb)) + dBank4)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent4 * eb)) + 2) : Q) < ((nb / dBank4) : Q) ∧
    (((4 * sqBank4) * eb) : Q) < ((nb / dBank4) : Q) ∧
    ((((bridgeDegree4 * (((((nb / dBank4) + ((4 * sqBank4) * eb)) + (dBank4 * (up (entryWidth4 * eb)))) + (32 * mb)) + dBank4)) / ((3 * dBank4) * (up (bridgeHeight4 * eb)))) + (((1 / ((3 * bridgeDegree4) * b)) * (1 + (((up (entryWidth4 * eb)) + 1) / ((nb / dBank4) - 2)))) / bridgeParent3)) : Q) < ((entry4Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth4 * eb))) - ((up (bridgeParent4 * eb)) + (up (bridgeHeight4 * eb)))) - (up ((entry4Joint + xi) * ((dBank4 * mb) / bridgeDegree4)))) : Q) ≥ ((xi * ((dBank4 * mb) / bridgeDegree4)) : Q) ∧
    ((15 * ((nb / dBank4) + (dBank4 * ((up (entryWidth4 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank4) + (3 * (up (entryWidth4 * eb)))) + ((up (bridgeParent4 * eb)) + (up (bridgeHeight4 * eb))))) + (32 * dBank4)) : Q) ∧
    ((up (entryWidth4 * eb)) : Q) > (((max (up (bridgeParent4 * eb)) (up (bridgeHeight4 * eb))) + 6) : Q) ∧
    (((up (entryWidth4 * eb)) + 3) : Q) < ((nb / dBank4) : Q) := by decide +kernel

theorem roundedBank4cleanup :
    ((2 * (((((nb / dBank4) + ((4 * sqBank4) * eb)) + (dBank4 * (up (cleanWidth4 * eb)))) + (32 * mb)) + dBank4)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight4 * eb)) + 2) : Q) < ((nb / dBank4) : Q) ∧
    (((4 * sqBank4) * eb) : Q) < ((nb / dBank4) : Q) ∧
    ((((bridgeDegree4 * (((((nb / dBank4) + ((4 * sqBank4) * eb)) + (dBank4 * (up (cleanWidth4 * eb)))) + (32 * mb)) + dBank4)) / ((3 * dBank4) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree4) * b)) * (1 + (((up (cleanWidth4 * eb)) + 1) / ((nb / dBank4) - 2)))) / bridgeParent3)) : Q) < ((cleanup4Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth4 * eb))) - (up (bridgeHeight4 * eb))) - (up ((cleanup4Joint + xi) * ((dBank4 * mb) / bridgeDegree4)))) : Q) ≥ ((xi * ((dBank4 * mb) / bridgeDegree4)) : Q) ∧
    ((15 * ((nb / dBank4) + (dBank4 * ((up (cleanWidth4 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank4) + (3 * (up (cleanWidth4 * eb)))) + (up (bridgeHeight4 * eb)))) + (32 * dBank4)) : Q) ∧
    ((up (cleanWidth4 * eb)) : Q) > (((max (up (bridgeHeight4 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth4 * eb)) + 3) : Q) < ((nb / dBank4) : Q) := by decide +kernel

def dBank5 : Q := 17834899941882004975640457057382233619622396955968255203424825219630596645374215
theorem dBank5Bracket :
    ((((dBank5 - 2) ^ 3) * mb) : Q) < (((bridgeDegree5 ^ 3) * nb) : Q) ∧
    (((bridgeDegree5 ^ 3) * nb) : Q) ≤ (((dBank5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank5 / 2))) + 1) : Q) = (dBank5 : Q) := by decide +kernel

def sqBank5 : Q := 4223138636355904072611859828662338712081
theorem sqrtBank5 :
    ((sqBank5 ^ 2) : Q) ≤ (dBank5 : Q) ∧
    (dBank5 : Q) < (((sqBank5 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank5Capacity :
    (((4 * sqBank5) * eb) : Q) > ((((3 * (up (bridgeHeight5 * eb))) + (2 * (up (entryWidth5 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight5 * eb)) : Q) < ((up (bridgeParent4 * eb)) : Q) ∧
    ((up (bridgeParent4 * eb)) : Q) < ((up (bridgeParent5 * eb)) : Q) ∧
    (((up (bridgeParent5 * eb)) + 3) : Q) < ((nb / dBank5) : Q) := by decide +kernel

theorem roundedBank5entry :
    ((2 * (((((nb / dBank5) + ((4 * sqBank5) * eb)) + (dBank5 * (up (entryWidth5 * eb)))) + (32 * mb)) + dBank5)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent5 * eb)) + 2) : Q) < ((nb / dBank5) : Q) ∧
    (((4 * sqBank5) * eb) : Q) < ((nb / dBank5) : Q) ∧
    ((((bridgeDegree5 * (((((nb / dBank5) + ((4 * sqBank5) * eb)) + (dBank5 * (up (entryWidth5 * eb)))) + (32 * mb)) + dBank5)) / ((3 * dBank5) * (up (bridgeHeight5 * eb)))) + (((1 / ((3 * bridgeDegree5) * b)) * (1 + (((up (entryWidth5 * eb)) + 1) / ((nb / dBank5) - 2)))) / bridgeParent4)) : Q) < ((entry5Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth5 * eb))) - ((up (bridgeParent5 * eb)) + (up (bridgeHeight5 * eb)))) - (up ((entry5Joint + xi) * ((dBank5 * mb) / bridgeDegree5)))) : Q) ≥ ((xi * ((dBank5 * mb) / bridgeDegree5)) : Q) ∧
    ((15 * ((nb / dBank5) + (dBank5 * ((up (entryWidth5 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank5) + (3 * (up (entryWidth5 * eb)))) + ((up (bridgeParent5 * eb)) + (up (bridgeHeight5 * eb))))) + (32 * dBank5)) : Q) ∧
    ((up (entryWidth5 * eb)) : Q) > (((max (up (bridgeParent5 * eb)) (up (bridgeHeight5 * eb))) + 6) : Q) ∧
    (((up (entryWidth5 * eb)) + 3) : Q) < ((nb / dBank5) : Q) := by decide +kernel

theorem roundedBank5cleanup :
    ((2 * (((((nb / dBank5) + ((4 * sqBank5) * eb)) + (dBank5 * (up (cleanWidth5 * eb)))) + (32 * mb)) + dBank5)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight5 * eb)) + 2) : Q) < ((nb / dBank5) : Q) ∧
    (((4 * sqBank5) * eb) : Q) < ((nb / dBank5) : Q) ∧
    ((((bridgeDegree5 * (((((nb / dBank5) + ((4 * sqBank5) * eb)) + (dBank5 * (up (cleanWidth5 * eb)))) + (32 * mb)) + dBank5)) / ((3 * dBank5) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree5) * b)) * (1 + (((up (cleanWidth5 * eb)) + 1) / ((nb / dBank5) - 2)))) / bridgeParent4)) : Q) < ((cleanup5Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth5 * eb))) - (up (bridgeHeight5 * eb))) - (up ((cleanup5Joint + xi) * ((dBank5 * mb) / bridgeDegree5)))) : Q) ≥ ((xi * ((dBank5 * mb) / bridgeDegree5)) : Q) ∧
    ((15 * ((nb / dBank5) + (dBank5 * ((up (cleanWidth5 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank5) + (3 * (up (cleanWidth5 * eb)))) + (up (bridgeHeight5 * eb)))) + (32 * dBank5)) : Q) ∧
    ((up (cleanWidth5 * eb)) : Q) > (((max (up (bridgeHeight5 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth5 * eb)) + 3) : Q) < ((nb / dBank5) : Q) := by decide +kernel

#print axioms dOldBracket
#print axioms allBandEndpoints
#print axioms activeStepGaps
#print axioms allNearEndpoints
#print axioms allFarEndpoints
#print axioms symbolicTuple
#print axioms splitRace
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
#print axioms dBank1Bracket
#print axioms sqrtBank1
#print axioms Bank1Capacity
#print axioms roundedBank1entry
#print axioms roundedBank1cleanup
#print axioms dBank2Bracket
#print axioms sqrtBank2
#print axioms Bank2Capacity
#print axioms roundedBank2entry
#print axioms roundedBank2cleanup
#print axioms dBank3Bracket
#print axioms sqrtBank3
#print axioms Bank3Capacity
#print axioms roundedBank3entry
#print axioms roundedBank3cleanup
#print axioms dBank4Bracket
#print axioms sqrtBank4
#print axioms Bank4Capacity
#print axioms roundedBank4entry
#print axioms roundedBank4cleanup
#print axioms dBank5Bracket
#print axioms sqrtBank5
#print axioms Bank5Capacity
#print axioms roundedBank5entry
#print axioms roundedBank5cleanup
end Rounded16
