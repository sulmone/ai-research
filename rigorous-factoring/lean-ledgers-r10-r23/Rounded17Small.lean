import Round17Small

open Ledger
open Round17Small
namespace Rounded17Small
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 22183778157255914779814240324851642358370776431890605432459937714662793722833761
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4709965833979681298874346301174910891878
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

def tupleBits : Q := (2 ^ 28)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((29 + 3) : Q) ∧
    ((1 / (2 ^ 42)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 22)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 42) - 22) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 42) - 1) : Q) > (24 : Q) ∧
    ((((tupleBits / 4) - 22) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def yBits : Q := (1 + (up (v * eb)))
def ell : Q := 4641074391686701498160531965328934408585160
theorem splitRace :
    ((2 ^ 275) : Q) ≤ (yBits : Q) ∧
    (yBits : Q) < ((2 ^ 276) : Q) ∧
    (yBits : Q) < (nb : Q) ∧
    (((ell - 1) ^ 2) : Q) < ((yBits * 276) : Q) ∧
    ((yBits * 276) : Q) ≤ ((ell ^ 2) : Q) ∧
    (ell : Q) ≥ (1200 : Q) ∧
    ((ell + (up ((101 * ell) / 100))) : Q) < ((xi * scaleOld) : Q) := by decide +kernel

def dTier1 : Q := 28986770420135120264201912351809659255493364375774607619228647863622477884019663
theorem dTier1Bracket :
    ((((dTier1 - 2) ^ 3) * mb) : Q) < (((degree1 ^ 3) * nb) : Q) ∧
    (((degree1 ^ 3) * nb) : Q) ≤ (((dTier1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier1 / 2))) + 1) : Q) = (dTier1 : Q) := by decide +kernel

def sqTier1 : Q := 5383936331359716243371054509602880697408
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

def dTier2 : Q := 28986712709122901255066144726488535227081271744221897191174015763447588959962875
theorem dTier2Bracket :
    ((((dTier2 - 2) ^ 3) * mb) : Q) < (((degree2 ^ 3) * nb) : Q) ∧
    (((degree2 ^ 3) * nb) : Q) ≤ (((dTier2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier2 / 2))) + 1) : Q) = (dTier2 : Q) := by decide +kernel

def sqTier2 : Q := 5383930971801449578375716446366184434514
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

def dTier3 : Q := 28986644224385591556474594508878895577640765334888156277313278489684838786972843
theorem dTier3Bracket :
    ((((dTier3 - 2) ^ 3) * mb) : Q) < (((degree3 ^ 3) * nb) : Q) ∧
    (((degree3 ^ 3) * nb) : Q) ≤ (((dTier3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier3 / 2))) + 1) : Q) = (dTier3 : Q) := by decide +kernel

def sqTier3 : Q := 5383924611692254328725720195011047685460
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

def dTier4 : Q := 28986562955126710680222382645795057862084699604407181482628329492878629677991871
theorem dTier4Bracket :
    ((((dTier4 - 2) ^ 3) * mb) : Q) < (((degree4 ^ 3) * nb) : Q) ∧
    (((degree4 ^ 3) * nb) : Q) ≤ (((dTier4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier4 / 2))) + 1) : Q) = (dTier4 : Q) := by decide +kernel

def sqTier4 : Q := 5383917064287553703681986687573334994615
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

def dTier5 : Q := 28986466515455128424305182742260723696682391080283661898197657930246445563551915
theorem dTier5Bracket :
    ((((dTier5 - 2) ^ 3) * mb) : Q) < (((degree5 ^ 3) * nb) : Q) ∧
    (((degree5 ^ 3) * nb) : Q) ≤ (((dTier5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier5 / 2))) + 1) : Q) = (dTier5 : Q) := by decide +kernel

def sqTier5 : Q := 5383908108006221202048898717840615722027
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

def dTier6 : Q := 28986352074495763406851057220339068777922403458245562620948013677137961100267905
theorem dTier6Bracket :
    ((((dTier6 - 2) ^ 3) * mb) : Q) < (((degree6 ^ 3) * nb) : Q) ∧
    (((degree6 ^ 3) * nb) : Q) ≤ (((dTier6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier6 / 2))) + 1) : Q) = (dTier6 : Q) := by decide +kernel

def sqTier6 : Q := 5383897479939208817071249437351581215852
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

def dTier7 : Q := 28986216273511367793678905351970870818937661412248221712081706426133753438634897
theorem dTier7Bracket :
    ((((dTier7 - 2) ^ 3) * mb) : Q) < (((degree7 ^ 3) * nb) : Q) ∧
    (((degree7 ^ 3) * nb) : Q) ≤ (((dTier7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier7 / 2))) + 1) : Q) = (dTier7 : Q) := by decide +kernel

def sqTier7 : Q := 5383884868151562524985994384101188830154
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

def dTier8 : Q := 28986055127634856130251807353734402483195532022040269794139237801454282424440893
theorem dTier8Bracket :
    ((((dTier8 - 2) ^ 3) * mb) : Q) < (((degree8 ^ 3) * nb) : Q) ∧
    (((degree8 ^ 3) * nb) : Q) ≤ (((dTier8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier8 / 2))) + 1) : Q) = (dTier8 : Q) := by decide +kernel

def sqTier8 : Q := 5383869902554746551706707976940256983957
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

def dTier9 : Q := 28985863909373176388885038347033534132108444296552903994624319824984170279568267
theorem dTier9Bracket :
    ((((dTier9 - 2) ^ 3) * mb) : Q) < (((degree9 ^ 3) * nb) : Q) ∧
    (((degree9 ^ 3) * nb) : Q) ≤ (((dTier9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier9 / 2))) + 1) : Q) = (dTier9 : Q) := by decide +kernel

def sqTier9 : Q := 5383852144085420218486384730600736240095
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

def dTier10 : Q := 28985637010528469112379808981884932145873827074380368500168871947967084351372507
theorem dTier10Bracket :
    ((((dTier10 - 2) ^ 3) * mb) : Q) < (((degree10 ^ 3) * nb) : Q) ∧
    (((degree10 ^ 3) * nb) : Q) ≤ (((dTier10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier10 / 2))) + 1) : Q) = (dTier10 : Q) := by decide +kernel

def sqTier10 : Q := 5383831071878878065248212384737218947559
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

def dTier11 : Q := 28985367778576409545556707801013282473643803455115547571679521752478407347376863
theorem dTier11Bracket :
    ((((dTier11 - 2) ^ 3) * mb) : Q) < (((degree11 ^ 3) * nb) : Q) ∧
    (((degree11 ^ 3) * nb) : Q) ≤ (((dTier11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier11 / 2))) + 1) : Q) = (dTier11 : Q) := by decide +kernel

def sqTier11 : Q := 5383806068068983625354458909945847452047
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

def dTier12 : Q := 28985048322827939440912485977811579334826862053874985938091593323485755123014677
theorem dTier12Bracket :
    ((((dTier12 - 2) ^ 3) * mb) : Q) < (((degree12 ^ 3) * nb) : Q) ∧
    (((degree12 ^ 3) * nb) : Q) ≤ (((dTier12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier12 / 2))) + 1) : Q) = (dTier12 : Q) := by decide +kernel

def sqTier12 : Q := 5383776399779985238694541575186822533071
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

def dTier13 : Q := 28984669284871140289500591983652483370488440936679850187369369437319634397072781
theorem dTier13Bracket :
    ((((dTier13 - 2) ^ 3) * mb) : Q) < (((degree13 ^ 3) * nb) : Q) ∧
    (((degree13 ^ 3) * nb) : Q) ≤ (((dTier13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier13 / 2))) + 1) : Q) = (dTier13 : Q) := by decide +kernel

def sqTier13 : Q := 5383741197798343304898580542891584265973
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

def dTier14 : Q := 28984219566814029015996334388456968992481378300477836472039350028232116989859721
theorem dTier14Bracket :
    ((((dTier14 - 2) ^ 3) * mb) : Q) < (((degree14 ^ 3) * nb) : Q) ∧
    (((degree14 ^ 3) * nb) : Q) ≤ (((dTier14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier14 / 2))) + 1) : Q) = (dTier14 : Q) := by decide +kernel

def sqTier14 : Q := 5383699431321740217790105825533905466586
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

def dTier15 : Q := 28983686009720938443941722982865840084200389551663997945313000358205797966627579
theorem dTier15Bracket :
    ((((dTier15 - 2) ^ 3) * mb) : Q) < (((degree15 ^ 3) * nb) : Q) ∧
    (((degree15 ^ 3) * nb) : Q) ≤ (((dTier15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier15 / 2))) + 1) : Q) = (dTier15 : Q) := by decide +kernel

def sqTier15 : Q := 5383649878077226749396699810058065909177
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

def dTier16 : Q := 28983053013321541574163036518164259378750973779740891043420877545381940447276615
theorem dTier16Bracket :
    ((((dTier16 - 2) ^ 3) * mb) : Q) < (((degree16 ^ 3) * nb) : Q) ∧
    (((degree16 ^ 3) * nb) : Q) ≤ (((dTier16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier16 / 2))) + 1) : Q) = (dTier16 : Q) := by decide +kernel

def sqTier16 : Q := 5383591088977834094111911216775217803857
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

def dTier17 : Q := 28982302086561218649872377046192142641788916120778658926077922875429217031419393
theorem dTier17Bracket :
    ((((dTier17 - 2) ^ 3) * mb) : Q) < (((degree17 ^ 3) * nb) : Q) ∧
    (((degree17 ^ 3) * nb) : Q) ≤ (((dTier17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier17 / 2))) + 1) : Q) = (dTier17 : Q) := by decide +kernel

def sqTier17 : Q := 5383521346345830051971412636555894198228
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

def dTier18 : Q := 28981411316829458504508525337262574534795859797723314510753934765256745143236719
theorem dTier18Bracket :
    ((((dTier18 - 2) ^ 3) * mb) : Q) < (((degree18 ^ 3) * nb) : Q) ∧
    (((degree18 ^ 3) * nb) : Q) ≤ (((dTier18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier18 / 2))) + 1) : Q) = (dTier18 : Q) := by decide +kernel

def sqTier18 : Q := 5383438614568708770288682228471613571236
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

def dTier19 : Q := 28980354743733215248898123437199007678472469660588513095108864457793106881755433
theorem dTier19Bracket :
    ((((dTier19 - 2) ^ 3) * mb) : Q) < (((degree19 ^ 3) * nb) : Q) ∧
    (((degree19 ^ 3) * nb) : Q) ≤ (((dTier19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier19 / 2))) + 1) : Q) = (dTier19 : Q) := by decide +kernel

def sqTier19 : Q := 5383340481869339764053312515329525801498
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

def dTier20 : Q := 28979101621068701339941261896298500497898818015825663204250201264154655451421057
theorem dTier20Bracket :
    ((((dTier20 - 2) ^ 3) * mb) : Q) < (((degree20 ^ 3) * nb) : Q) ∧
    (((degree20 ^ 3) * nb) : Q) ≤ (((dTier20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier20 / 2))) + 1) : Q) = (dTier20 : Q) := by decide +kernel

def sqTier20 : Q := 5383224091663721678468459602328443290046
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

def dTier21 : Q := 28977615548182169711826689926382693896028470357468630213719306513681272172874301
theorem dTier21Bracket :
    ((((dTier21 - 2) ^ 3) * mb) : Q) < (((degree21 ^ 3) * nb) : Q) ∧
    (((degree21 ^ 3) * nb) : Q) ≤ (((dTier21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier21 / 2))) + 1) : Q) = (dTier21 : Q) := by decide +kernel

def sqTier21 : Q := 5383086061747682082271251786906293245902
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

def dTier22 : Q := 28975853449228778752713893435512500205433858110865832372896603111004331563033295
theorem dTier22Bracket :
    ((((dTier22 - 2) ^ 3) * mb) : Q) < (((degree22 ^ 3) * nb) : Q) ∧
    (((degree22 ^ 3) * nb) : Q) ≤ (((dTier22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier22 / 2))) + 1) : Q) = (dTier22 : Q) := by decide +kernel

def sqTier22 : Q := 5382922389300144716764539495621440081780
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

def dTier23 : Q := 28973764375976504014353853946486439194904800897193983088840039888816337671198529
theorem dTier23Bracket :
    ((((dTier23 - 2) ^ 3) * mb) : Q) < (((degree23 ^ 3) * nb) : Q) ∧
    (((degree23 ^ 3) * nb) : Q) ≤ (((dTier23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier23 / 2))) + 1) : Q) = (dTier23 : Q) := by decide +kernel

def sqTier23 : Q := 5382728339418264197038730492763400931219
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

def dTier24 : Q := 28971288106861744647021528262027677557271558984630401113172603113800242073465875
theorem dTier24Bracket :
    ((((dTier24 - 2) ^ 3) * mb) : Q) < (((degree24 ^ 3) * nb) : Q) ∧
    (((degree24 ^ 3) * nb) : Q) ≤ (((dTier24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier24 / 2))) + 1) : Q) = (dTier24 : Q) := by decide +kernel

def sqTier24 : Q := 5382498314617640885585240519453059821913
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

def dTier25 : Q := 28968353512139117066530342584892177005811835418302591477175559305426186219549023
theorem dTier25Bracket :
    ((((dTier25 - 2) ^ 3) * mb) : Q) < (((degree25 ^ 3) * nb) : Q) ∧
    (((degree25 ^ 3) * nb) : Q) ≤ (((dTier25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier25 / 2))) + 1) : Q) = (dTier25 : Q) := by decide +kernel

def sqTier25 : Q := 5382225702452389451125779486068298383996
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

def dTier26 : Q := 28964876652421721807016983945017324556919117870567875834599323606346889936123127
theorem dTier26Bracket :
    ((((dTier26 - 2) ^ 3) * mb) : Q) < (((degree26 ^ 3) * nb) : Q) ∧
    (((degree26 ^ 3) * nb) : Q) ≤ (((dTier26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier26 / 2))) + 1) : Q) = (dTier26 : Q) := by decide +kernel

def sqTier26 : Q := 5381902698156268395898130759318007798976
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

def dTier27 : Q := 28960758576070491711585427897650053640121997088225063969299055293689920425704135
theorem dTier27Bracket :
    ((((dTier27 - 2) ^ 3) * mb) : Q) < (((degree27 ^ 3) * nb) : Q) ∧
    (((degree27 ^ 3) * nb) : Q) ≤ (((dTier27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier27 / 2))) + 1) : Q) = (dTier27 : Q) := by decide +kernel

def sqTier27 : Q := 5381520099012033952136437340995800262575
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

def dTier28 : Q := 28955882780305840941349050156632948105206104691471432723647242992835497223867273
theorem dTier28Bracket :
    ((((dTier28 - 2) ^ 3) * mb) : Q) < (((degree28 ^ 3) * nb) : Q) ∧
    (((degree28 ^ 3) * nb) : Q) ≤ (((dTier28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier28 / 2))) + 1) : Q) = (dTier28 : Q) := by decide +kernel

def sqTier28 : Q := 5381067067070047301302678925727386759262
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

def dTier29 : Q := 28950112302383897279867949029678704475524032105159137481186387494569536861117691
theorem dTier29Bracket :
    ((((dTier29 - 2) ^ 3) * mb) : Q) < (((degree29 ^ 3) * nb) : Q) ∧
    (((degree29 ^ 3) * nb) : Q) ≤ (((dTier29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier29 / 2))) + 1) : Q) = (dTier29 : Q) := by decide +kernel

def sqTier29 : Q := 5380530856930745014855989773641717021972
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

def dTier30 : Q := 28943286411824293013384281235857054910277809287980981855037145458796148494874653
theorem dTier30Bracket :
    ((((dTier30 - 2) ^ 3) * mb) : Q) < (((degree30 ^ 3) * nb) : Q) ∧
    (((degree30 ^ 3) * nb) : Q) ≤ (((dTier30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier30 / 2))) + 1) : Q) = (dTier30 : Q) := by decide +kernel

def sqTier30 : Q := 5379896505679667162846502916472483348992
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

def dTier31 : Q := 28935216884030650449338656664557664866777949041079141962747596659253095091194737
theorem dTier31Bracket :
    ((((dTier31 - 2) ^ 3) * mb) : Q) < (((degree31 ^ 3) * nb) : Q) ∧
    (((degree31 ^ 3) * nb) : Q) ≤ (((dTier31 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier31 / 2))) + 1) : Q) = (dTier31 : Q) := by decide +kernel

def sqTier31 : Q := 5379146482856797091829461301514176029518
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

def dTier32 : Q := 28925683851770639383983045833958717074851794802840198200859701515584754928399501
theorem dTier32Bracket :
    ((((dTier32 - 2) ^ 3) * mb) : Q) < (((degree32 ^ 3) * nb) : Q) ∧
    (((degree32 ^ 3) * nb) : Q) ≤ (((dTier32 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier32 / 2))) + 1) : Q) = (dTier32 : Q) := by decide +kernel

def sqTier32 : Q := 5378260299741045388219308420512505538704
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

def dTier33 : Q := 28914431256582027558228163846004935219631562212664098348173684364196469577003281
theorem dTier33Bracket :
    ((((dTier33 - 2) ^ 3) * mb) : Q) < (((degree33 ^ 3) * nb) : Q) ∧
    (((degree33 ^ 3) * nb) : Q) ≤ (((dTier33 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier33 / 2))) + 1) : Q) = (dTier33 : Q) := by decide +kernel

def sqTier33 : Q := 5377214079482239431125651578979337040331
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

def dTier34 : Q := 28901161960662901448827708640327923264849895620679276458570101074355786057448831
theorem dTier34Bracket :
    ((((dTier34 - 2) ^ 3) * mb) : Q) < (((degree34 ^ 3) * nb) : Q) ∧
    (((degree34 ^ 3) * nb) : Q) ≤ (((dTier34 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier34 / 2))) + 1) : Q) = (dTier34 : Q) := by decide +kernel

def sqTier34 : Q := 5375980093030749072179159493670398539594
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

def dTier35 : Q := 28885532635366967488280108779769671313812313364939125475404515993258403997897581
theorem dTier35Bracket :
    ((((dTier35 - 2) ^ 3) * mb) : Q) < (((degree35 ^ 3) * nb) : Q) ∧
    (((degree35 ^ 3) * nb) : Q) ≤ (((dTier35 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier35 / 2))) + 1) : Q) = (dTier35 : Q) := by decide +kernel

def sqTier35 : Q := 5374526270785823174296493923222395324349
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

def dTier36 : Q := 28867148619888619598649432839459234732119852940356550647805178988483846583701407
theorem dTier36Bracket :
    ((((dTier36 - 2) ^ 3) * mb) : Q) < (((degree36 ^ 3) * nb) : Q) ∧
    (((degree36 ^ 3) * nb) : Q) ≤ (((dTier36 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier36 / 2))) + 1) : Q) = (dTier36 : Q) := by decide +kernel

def sqTier36 : Q := 5372815706860660561238008731895699099718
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

def dTier37 : Q := 28845559048211881031452463817719142686415554599106456477975093961841129882294469
theorem dTier37Bracket :
    ((((dTier37 - 2) ^ 3) * mb) : Q) < (((degree37 ^ 3) * nb) : Q) ∧
    (((degree37 ^ 3) * nb) : Q) ≤ (((dTier37 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier37 / 2))) + 1) : Q) = (dTier37 : Q) := by decide +kernel

def sqTier37 : Q := 5370806182335374596034900044923420613345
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

def dTier38 : Q := 28820252678607938598534688379450963087806468865643205134947243290383645854082175
theorem dTier38Bracket :
    ((((dTier38 - 2) ^ 3) * mb) : Q) < (((degree38 ^ 3) * nb) : Q) ∧
    (((degree38 ^ 3) * nb) : Q) ≤ (((dTier38 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier38 / 2))) + 1) : Q) = (dTier38 : Q) := by decide +kernel

def sqTier38 : Q := 5368449746305532717791164933614161790707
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

def dTier39 : Q := 28790655030776365082159649208981465702786075843741763909393119138466175949919427
theorem dTier39Bracket :
    ((((dTier39 - 2) ^ 3) * mb) : Q) < (((degree39 ^ 3) * nb) : Q) ∧
    (((degree39 ^ 3) * nb) : Q) ≤ (((dTier39 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier39 / 2))) + 1) : Q) = (dTier39 : Q) := by decide +kernel

def sqTier39 : Q := 5365692409258693714574119074426179049650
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

def dTier40 : Q := 28756127639964979064821327047963377415248982790414846922205311080756117113459655
theorem dTier40Bracket :
    ((((dTier40 - 2) ^ 3) * mb) : Q) < (((degree40 ^ 3) * nb) : Q) ∧
    (((degree40 ^ 3) * nb) : Q) ≤ (((dTier40 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier40 / 2))) + 1) : Q) = (dTier40 : Q) := by decide +kernel

def sqTier40 : Q := 5362474022311434849569545885106105204034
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

def dTier41 : Q := 28715970466500781353893884599512043368828250632537244538700432858876473360126029
theorem dTier41Bracket :
    ((((dTier41 - 2) ^ 3) * mb) : Q) < (((degree41 ^ 3) * nb) : Q) ∧
    (((degree41 ^ 3) * nb) : Q) ≤ (((dTier41 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier41 / 2))) + 1) : Q) = (dTier41 : Q) := by decide +kernel

def sqTier41 : Q := 5358728437465438624416456083088257500752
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

def dTier42 : Q := 28669428732574108061780637213478895966612749721552406427192190769890078754899061
theorem dTier42Bracket :
    ((((dTier42 - 2) ^ 3) * mb) : Q) < (((degree42 ^ 3) * nb) : Q) ∧
    (((degree42 ^ 3) * nb) : Q) ≤ (((dTier42 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier42 / 2))) + 1) : Q) = (dTier42 : Q) := by decide +kernel

def sqTier42 : Q := 5354384066591983655569749015928844721345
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

def dTier43 : Q := 28615705657825240027184172402976406415647567139373019924386086860204174800050239
theorem dTier43Bracket :
    ((((dTier43 - 2) ^ 3) * mb) : Q) < (((degree43 ^ 3) * nb) : Q) ∧
    (((degree43 ^ 3) * nb) : Q) ≤ (((dTier43 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier43 / 2))) + 1) : Q) = (dTier43 : Q) := by decide +kernel

def sqTier43 : Q := 5349364977062720481876389133144167586485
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

def dTier44 : Q := 28553982670432161767972012817627430564381353757127619421927032697537182931603965
theorem dTier44Bracket :
    ((((dTier44 - 2) ^ 3) * mb) : Q) < (((degree44 ^ 3) * nb) : Q) ∧
    (((degree44 ^ 3) * nb) : Q) ≤ (((dTier44 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier44 / 2))) + 1) : Q) = (dTier44 : Q) := by decide +kernel

def sqTier44 : Q := 5343592674449668583007138371479452222241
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

def dTier45 : Q := 28483448594225429643985464345608594494175837231485833807608416178583345865182989
theorem dTier45Bracket :
    ((((dTier45 - 2) ^ 3) * mb) : Q) < (((degree45 ^ 3) * nb) : Q) ∧
    (((degree45 ^ 3) * nb) : Q) ≤ (((dTier45 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier45 / 2))) + 1) : Q) = (dTier45 : Q) := by decide +kernel

def sqTier45 : Q := 5336988719701909735711096513236097505262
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

def dTier46 : Q := 28403338945316110442122963479547916485614728842251934328591498252247921283354153
theorem dTier46Bracket :
    ((((dTier46 - 2) ^ 3) * mb) : Q) < (((degree46 ^ 3) * nb) : Q) ∧
    (((degree46 ^ 3) * nb) : Q) ≤ (((dTier46 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier46 / 2))) + 1) : Q) = (dTier46 : Q) := by decide +kernel

def sqTier46 : Q := 5329478299544535197930678814624676355438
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

def dTier47 : Q := 28312985696038503433125238916898438709033790244776556210945572453494629660895081
theorem dTier47Bracket :
    ((((dTier47 - 2) ^ 3) * mb) : Q) < (((degree47 ^ 3) * nb) : Q) ∧
    (((degree47 ^ 3) * nb) : Q) ≤ (((dTier47 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier47 / 2))) + 1) : Q) = (dTier47 : Q) := by decide +kernel

def sqTier47 : Q := 5320994803233555445559668475657019303045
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

def dTier48 : Q := 28211876585161609872374830762109912434616111442312713748400776793455952228297803
theorem dTier48Bracket :
    ((((dTier48 - 2) ^ 3) * mb) : Q) < (((degree48 ^ 3) * nb) : Q) ∧
    (((degree48 ^ 3) * nb) : Q) ≤ (((dTier48 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier48 / 2))) + 1) : Q) = (dTier48 : Q) := by decide +kernel

def sqTier48 : Q := 5311485346413149041210226717610997134813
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

def dTier49 : Q := 28099721251139458871279466371662847754021561497563548492783013131253590911420253
theorem dTier49Bracket :
    ((((dTier49 - 2) ^ 3) * mb) : Q) < (((degree49 ^ 3) * nb) : Q) ∧
    (((degree49 ^ 3) * nb) : Q) ≤ (((dTier49 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier49 / 2))) + 1) : Q) = (dTier49 : Q) := by decide +kernel

def sqTier49 : Q := 5300917019831517686278654488504514438145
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

def dTier50 : Q := 27976519258961109808777328910840983948720908621825061948511322579905138194268389
theorem dTier50Bracket :
    ((((dTier50 - 2) ^ 3) * mb) : Q) < (((degree50 ^ 3) * nb) : Q) ∧
    (((degree50 ^ 3) * nb) : Q) ≤ (((dTier50 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier50 / 2))) + 1) : Q) = (dTier50 : Q) := by decide +kernel

def sqTier50 : Q := 5289283435302092960507614464231555104437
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

def dTier51 : Q := 27842622799634238656174632604307062520078200842297661405475297677088150533909479
theorem dTier51Bracket :
    ((((dTier51 - 2) ^ 3) * mb) : Q) < (((degree51 ^ 3) * nb) : Q) ∧
    (((degree51 ^ 3) * nb) : Q) ≤ (((dTier51 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier51 / 2))) + 1) : Q) = (dTier51 : Q) := by decide +kernel

def sqTier51 : Q := 5276610919864590381448505287889485057880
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

def dTier52 : Q := 27698785001891306436703247453480312537990407621445922964750560111314336245800959
theorem dTier52Bracket :
    ((((dTier52 - 2) ^ 3) * mb) : Q) < (((degree52 ^ 3) * nb) : Q) ∧
    (((degree52 ^ 3) * nb) : Q) ≤ (((dTier52 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier52 / 2))) + 1) : Q) = (dTier52 : Q) := by decide +kernel

def sqTier52 : Q := 5262963518958810571008781382018514604985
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

def dTier53 : Q := 27546184099417837074796851436483392044194437453367338111602678215018777023287599
theorem dTier53Bracket :
    ((((dTier53 - 2) ^ 3) * mb) : Q) < (((degree53 ^ 3) * nb) : Q) ∧
    (((degree53 ^ 3) * nb) : Q) ≤ (((dTier53 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier53 / 2))) + 1) : Q) = (dTier53 : Q) := by decide +kernel

def sqTier53 : Q := 5248445874677363677651792230779651072629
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

def dTier54 : Q := 27386414810297637072401921176384323139740717492778203357887698992378524620635921
theorem dTier54Bracket :
    ((((dTier54 - 2) ^ 3) * mb) : Q) < (((degree54 ^ 3) * nb) : Q) ∧
    (((degree54 ^ 3) * nb) : Q) ≤ (((dTier54 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier54 / 2))) + 1) : Q) = (dTier54 : Q) := by decide +kernel

def sqTier54 : Q := 5233203111890234771417933144707134936179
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

def dTier55 : Q := 27221441577718068569680945666858223773866296543824130077011020387604328024555725
theorem dTier55Bracket :
    ((((dTier55 - 2) ^ 3) * mb) : Q) < (((degree55 ^ 3) * nb) : Q) ∧
    (((degree55 ^ 3) * nb) : Q) ≤ (((dTier55 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier55 / 2))) + 1) : Q) = (dTier55 : Q) := by decide +kernel

def sqTier55 : Q := 5217417136641277657013248694312739147408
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

def dTier56 : Q := 27053513587828296240077726866335067725376944224571071207059119179042018175723247
theorem dTier56Bracket :
    ((((dTier56 - 2) ^ 3) * mb) : Q) < (((degree56 ^ 3) * nb) : Q) ∧
    (((degree56 ^ 3) * nb) : Q) ≤ (((dTier56 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier56 / 2))) + 1) : Q) = (dTier56 : Q) := by decide +kernel

def sqTier56 : Q := 5201299221139685234142215378392830804661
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

def dTier57 : Q := 26885047810852125971062653508193671805406605350901242813668970804946396577079363
theorem dTier57Bracket :
    ((((dTier57 - 2) ^ 3) * mb) : Q) < (((degree57 ^ 3) * nb) : Q) ∧
    (((degree57 ^ 3) * nb) : Q) ≤ (((dTier57 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier57 / 2))) + 1) : Q) = (dTier57 : Q) := by decide +kernel

def sqTier57 : Q := 5185079344701691830713312425147709745728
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

def dTier58 : Q := 26718492230559884008930861940708364169317091215320958211708539801700243788833259
theorem dTier58Bracket :
    ((((dTier58 - 2) ^ 3) * mb) : Q) < (((degree58 ^ 3) * nb) : Q) ∧
    (((degree58 ^ 3) * nb) : Q) ≤ (((dTier58 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier58 / 2))) + 1) : Q) = (dTier58 : Q) := by decide +kernel

def sqTier58 : Q := 5168993347892787142441430681435120517304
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

def dTier59 : Q := 26556185335717983253498845382971768905543371739986813301959806949848928496256513
theorem dTier59Bracket :
    ((((dTier59 - 2) ^ 3) * mb) : Q) < (((degree59 ^ 3) * nb) : Q) ∧
    (((degree59 ^ 3) * nb) : Q) ≤ (((dTier59 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier59 / 2))) + 1) : Q) = (dTier59 : Q) := by decide +kernel

def sqTier59 : Q := 5153269383189470258522185468691158572635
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

def dTier60 : Q := 26400228703563903718672907007104224696013930908899513614920156312390162226820733
theorem dTier60Bracket :
    ((((dTier60 - 2) ^ 3) * mb) : Q) < (((degree60 ^ 3) * nb) : Q) ∧
    (((degree60 ^ 3) * nb) : Q) ≤ (((dTier60 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier60 / 2))) + 1) : Q) = (dTier60 : Q) := by decide +kernel

def sqTier60 : Q := 5138115287103229617321571267928993303771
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

def dTier61 : Q := 26252386882042132001123198217912199433619471582960242451286940239999831160982789
theorem dTier61Bracket :
    ((((dTier61 - 2) ^ 3) * mb) : Q) < (((degree61 ^ 3) * nb) : Q) ∧
    (((degree61 ^ 3) * nb) : Q) ≤ (((dTier61 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier61 / 2))) + 1) : Q) = (dTier61 : Q) := by decide +kernel

def sqTier61 : Q := 5123708313520797214227753842821537146305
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

def dTier62 : Q := 26114023554922952025485251021842129287891558182548657078161735783164874535172801
theorem dTier62Bracket :
    ((((dTier62 - 2) ^ 3) * mb) : Q) < (((degree62 ^ 3) * nb) : Q) ∧
    (((degree62 ^ 3) * nb) : Q) ≤ (((dTier62 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier62 / 2))) + 1) : Q) = (dTier62 : Q) := by decide +kernel

def sqTier62 : Q := 5110188211301316837779623141273046308971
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

def dTier63 : Q := 25986076621983231647430765512132934096339466973083689532266864161054036303783185
theorem dTier63Bracket :
    ((((dTier63 - 2) ^ 3) * mb) : Q) < (((degree63 ^ 3) * nb) : Q) ∧
    (((degree63 ^ 3) * nb) : Q) ≤ (((dTier63 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier63 / 2))) + 1) : Q) = (dTier63 : Q) := by decide +kernel

def sqTier63 : Q := 5097654031217029507389853670618300493617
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

def dTier64 : Q := 25869068942108419199939924507064654028495786478723851071797889644131330896175783
theorem dTier64Bracket :
    ((((dTier64 - 2) ^ 3) * mb) : Q) < (((degree64 ^ 3) * nb) : Q) ∧
    (((degree64 ^ 3) * nb) : Q) ≤ (((dTier64 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier64 / 2))) + 1) : Q) = (dTier64 : Q) := by decide +kernel

def sqTier64 : Q := 5086164462746797494668018268362300673726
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

def dTier65 : Q := 25763147264588439713974320839483115452229751148238862753207388915127234950636647
theorem dTier65Bracket :
    ((((dTier65 - 2) ^ 3) * mb) : Q) < (((degree65 ^ 3) * nb) : Q) ∧
    (((degree65 ^ 3) * nb) : Q) ≤ (((dTier65 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier65 / 2))) + 1) : Q) = (dTier65 : Q) := by decide +kernel

def sqTier65 : Q := 5075741055706884631299875773264319345826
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

def dTier66 : Q := 25668139824328005781175456376408845832248064239862548372772460740866559452856907
theorem dTier66Bracket :
    ((((dTier66 - 2) ^ 3) * mb) : Q) < (((degree66 ^ 3) * nb) : Q) ∧
    (((degree66 ^ 3) * nb) : Q) ≤ (((dTier66 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier66 / 2))) + 1) : Q) = (dTier66 : Q) := by decide +kernel

def sqTier66 : Q := 5066373439091122286116891304168792168513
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

def dTier67 : Q := 25583623052663649920178579326727585302441099547393928032116481161321879678931691
theorem dTier67Bracket :
    ((((dTier67 - 2) ^ 3) * mb) : Q) < (((degree67 ^ 3) * nb) : Q) ∧
    (((degree67 ^ 3) * nb) : Q) ≤ (((dTier67 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier67 / 2))) + 1) : Q) = (dTier67 : Q) := by decide +kernel

def sqTier67 : Q := 5058025608146290308793270395032048530603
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

def dTier68 : Q := 25508989283792183710182156360227000860352980323883052239472616630226884203766831
theorem dTier68Bracket :
    ((((dTier68 - 2) ^ 3) * mb) : Q) < (((degree68 ^ 3) * nb) : Q) ∧
    (((degree68 ^ 3) * nb) : Q) ≤ (((dTier68 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier68 / 2))) + 1) : Q) = (dTier68 : Q) := by decide +kernel

def sqTier68 : Q := 5050642462478628442057503849366778592284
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

def dTier69 : Q := 25443509508447676024295396542179675482751587920513212302563617510057273909981947
theorem dTier69Bracket :
    ((((dTier69 - 2) ^ 3) * mb) : Q) < (((degree69 ^ 3) * nb) : Q) ∧
    (((degree69 ^ 3) * nb) : Q) ≤ (((dTier69 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier69 / 2))) + 1) : Q) = (dTier69 : Q) := by decide +kernel

def sqTier69 : Q := 5044155975824664764516458530839214332739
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

def dTier70 : Q := 25386387522402985981787872794320335167058688931267198166295909282305174860841469
theorem dTier70Bracket :
    ((((dTier70 - 2) ^ 3) * mb) : Q) < (((degree70 ^ 3) * nb) : Q) ∧
    (((degree70 ^ 3) * nb) : Q) ≤ (((dTier70 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier70 / 2))) + 1) : Q) = (dTier70 : Q) := by decide +kernel

def sqTier70 : Q := 5038490599614430756468932298173109162318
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

def dTier71 : Q := 25336803821629832394551973031407828440088921119945031013773755810583715703819465
theorem dTier71Bracket :
    ((((dTier71 - 2) ^ 3) * mb) : Q) < (((degree71 ^ 3) * nb) : Q) ∧
    (((degree71 ^ 3) * nb) : Q) ≤ (((dTier71 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier71 / 2))) + 1) : Q) = (dTier71 : Q) := by decide +kernel

def sqTier71 : Q := 5033567703093883329013321801339959528202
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

def dTier72 : Q := 25293949107926634643584161175041173904165829849041557283650400983234592077956537
theorem dTier72Bracket :
    ((((dTier72 - 2) ^ 3) * mb) : Q) < (((degree72 ^ 3) * nb) : Q) ∧
    (((degree72 ^ 3) * nb) : Q) ≤ (((dTier72 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier72 / 2))) + 1) : Q) = (dTier72 : Q) := by decide +kernel

def sqTier72 : Q := 5029309008991855000630375348052753017684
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

def dTier73 : Q := 25257048256007274237818851915036034612887997006958108601224198001159934611073585
theorem dTier73Bracket :
    ((((dTier73 - 2) ^ 3) * mb) : Q) < (((degree73 ^ 3) * nb) : Q) ∧
    (((degree73 ^ 3) * nb) : Q) ≤ (((dTier73 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier73 / 2))) + 1) : Q) = (dTier73 : Q) := by decide +kernel

def sqTier73 : Q := 5025639089310659426734089404048855044091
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

def dTier74 : Q := 25225376124803965735583410144010388622734146687324333436611192242471022647231623
theorem dTier74Bracket :
    ((((dTier74 - 2) ^ 3) * mb) : Q) < (((degree74 ^ 3) * nb) : Q) ∧
    (((degree74 ^ 3) * nb) : Q) ≤ (((dTier74 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier74 / 2))) + 1) : Q) = (dTier74 : Q) := by decide +kernel

def sqTier74 : Q := 5022487045757705658751907470445822381296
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

def dTier75 : Q := 25198266784694661667905637353704152301119699207360785030320544768654125249862949
theorem dTier75Bracket :
    ((((dTier75 - 2) ^ 3) * mb) : Q) < (((degree75 ^ 3) * nb) : Q) ∧
    (((degree75 ^ 3) * nb) : Q) ≤ (((dTier75 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier75 / 2))) + 1) : Q) = (dTier75 : Q) := by decide +kernel

def sqTier75 : Q := 5019787523859417465244677745111858733663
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

def dTier76 : Q := 25175117694357615623136679909101115766870072431821246588654812000322652732527891
theorem dTier76Bracket :
    ((((dTier76 - 2) ^ 3) * mb) : Q) < (((degree76 ^ 3) * nb) : Q) ∧
    (((degree76 ^ 3) * nb) : Q) ≤ (((dTier76 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier76 / 2))) + 1) : Q) = (dTier76 : Q) := by decide +kernel

def sqTier76 : Q := 5017481210164878696487385044392197786575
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

def dTier77 : Q := 25155390193622362427369950049627287877526710360262873685967536121986460612641973
theorem dTier77Bracket :
    ((((dTier77 - 2) ^ 3) * mb) : Q) < (((degree77 ^ 3) * nb) : Q) ∧
    (((degree77 ^ 3) * nb) : Q) ≤ (((dTier77 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier77 / 2))) + 1) : Q) = (dTier77 : Q) := by decide +kernel

def sqTier77 : Q := 5015514948001088594439769663367119684646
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

def dTier78 : Q := 25138607454111797825560129147122417547254092468654783280512913728382401996808031
theorem dTier78Bracket :
    ((((dTier78 - 2) ^ 3) * mb) : Q) < (((degree78 ^ 3) * nb) : Q) ∧
    (((degree78 ^ 3) * nb) : Q) ≤ (((dTier78 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier78 / 2))) + 1) : Q) = (dTier78 : Q) := by decide +kernel

def sqTier78 : Q := 5013841586459607902473216444687507515156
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

def dTier79 : Q := 25124350795057986305052939280053407563779494015494691794212581561839562635723749
theorem dTier79Bracket :
    ((((dTier79 - 2) ^ 3) * mb) : Q) < (((degree79 ^ 3) * nb) : Q) ∧
    (((degree79 ^ 3) * nb) : Q) ≤ (((dTier79 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier79 / 2))) + 1) : Q) = (dTier79 : Q) := by decide +kernel

def sqTier79 : Q := 5012419654723453650049225716355378812365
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

def dTier80 : Q := 25112255054919297014665765846472038100498019887172066447108946034200476993357409
theorem dTier80Bracket :
    ((((dTier80 - 2) ^ 3) * mb) : Q) < (((degree80 ^ 3) * nb) : Q) ∧
    (((degree80 ^ 3) * nb) : Q) ≤ (((dTier80 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier80 / 2))) + 1) : Q) = (dTier80 : Q) := by decide +kernel

def sqTier80 : Q := 5011212932506390414783649288591762610869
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

def dTier81 : Q := 25102003523499000116032665335826107363038595925292927964619204489752188967165579
theorem dTier81Bracket :
    ((((dTier81 - 2) ^ 3) * mb) : Q) < (((degree81 ^ 3) * nb) : Q) ∧
    (((degree81 ^ 3) * nb) : Q) ≤ (((dTier81 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier81 / 2))) + 1) : Q) = (dTier81 : Q) := by decide +kernel

def sqTier81 : Q := 5010189968803478425250310564270343497491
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

def dTier82 : Q := 25093322788097576002485618028678315244730632491842060868847804540529233589109465
theorem dTier82Bracket :
    ((((dTier82 - 2) ^ 3) * mb) : Q) < (((degree82 ^ 3) * nb) : Q) ∧
    (((degree82 ^ 3) * nb) : Q) ≤ (((dTier82 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier82 / 2))) + 1) : Q) = (dTier82 : Q) := by decide +kernel

def sqTier82 : Q := 5009323585884383253183621625649750220165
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

def dTier83 : Q := 25085977729373384209639464630308746330650483297102621472802561139423134396292849
theorem dTier83Bracket :
    ((((dTier83 - 2) ^ 3) * mb) : Q) < (((degree83 ^ 3) * nb) : Q) ∧
    (((degree83 ^ 3) * nb) : Q) ≤ (((dTier83 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier83 / 2))) + 1) : Q) = (dTier83 : Q) := by decide +kernel

def sqTier83 : Q := 5008590393451373480925387245080119432265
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

def dTier84 : Q := 25079766813926854151970271612499028486757454502238829515160834685555425852398007
theorem dTier84Bracket :
    ((((dTier84 - 2) ^ 3) * mb) : Q) < (((degree84 ^ 3) * nb) : Q) ∧
    (((degree84 ^ 3) * nb) : Q) ≤ (((dTier84 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier84 / 2))) + 1) : Q) = (dTier84 : Q) := by decide +kernel

def sqTier84 : Q := 5007970328778601514845482057095302050141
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

def dTier85 : Q := 25074517766103019678480513187336591244071714976015609835021973527116805101796009
theorem dTier85Bracket :
    ((((dTier85 - 2) ^ 3) * mb) : Q) < (((degree85 ^ 3) * nb) : Q) ∧
    (((degree85 ^ 3) * nb) : Q) ≤ (((dTier85 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier85 / 2))) + 1) : Q) = (dTier85 : Q) := by decide +kernel

def sqTier85 : Q := 5007446231973242034651546229386153316099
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

def dTier86 : Q := 25070083656102843170925070260156749366303266042696881678973330121088581671452147
theorem dTier86Bracket :
    ((((dTier86 - 2) ^ 3) * mb) : Q) < (((degree86 ^ 3) * nb) : Q) ∧
    (((degree86 ^ 3) * nb) : Q) ≤ (((dTier86 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier86 / 2))) + 1) : Q) = (dTier86 : Q) := by decide +kernel

def sqTier86 : Q := 5007003460764017004528028454462938189622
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

def dTier87 : Q := 25066339410720738879023449353399431084966007562898324472563288534039042460208997
theorem dTier87Bracket :
    ((((dTier87 - 2) ^ 3) * mb) : Q) < (((degree87 ^ 3) * nb) : Q) ∧
    (((degree87 ^ 3) * nb) : Q) ≤ (((dTier87 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier87 / 2))) + 1) : Q) = (dTier87 : Q) := by decide +kernel

def sqTier87 : Q := 5006629545984078386915587049071856906994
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

def dTier88 : Q := 25063178733127078179138141971096787343085519002325057605575365710916402226501173
theorem dTier88Bracket :
    ((((dTier88 - 2) ^ 3) * mb) : Q) < (((degree88 ^ 3) * nb) : Q) ∧
    (((degree88 ^ 3) * nb) : Q) ≤ (((dTier88 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier88 / 2))) + 1) : Q) = (dTier88 : Q) := by decide +kernel

def sqTier88 : Q := 5006313886796060471237542944708386229733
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

def dTier89 : Q := 25060511406088069107817132769177168515280350057632021826452220021225276768777423
theorem dTier89Bracket :
    ((((dTier89 - 2) ^ 3) * mb) : Q) < (((degree89 ^ 3) * nb) : Q) ∧
    (((degree89 ^ 3) * nb) : Q) ≤ (((dTier89 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier89 / 2))) + 1) : Q) = (dTier89 : Q) := by decide +kernel

def sqTier89 : Q := 5006047483403255645533248496109273875769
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

def dTier90 : Q := 25058260946526384679600317464606886831091697917681440340659608346776949604661101
theorem dTier90Bracket :
    ((((dTier90 - 2) ^ 3) * mb) : Q) < (((degree90 ^ 3) * nb) : Q) ∧
    (((degree90 ^ 3) * nb) : Q) ≤ (((dTier90 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier90 / 2))) + 1) : Q) = (dTier90 : Q) := by decide +kernel

def sqTier90 : Q := 5005822704264143700237065524547586743839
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

def dTier91 : Q := 25056362576629097793871975758663762463740459376910120625581018183305671433001767
theorem dTier91Bracket :
    ((((dTier91 - 2) ^ 3) * mb) : Q) < (((degree91 ^ 3) * nb) : Q) ∧
    (((degree91 ^ 3) * nb) : Q) ≤ (((dTier91 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier91 / 2))) + 1) : Q) = (dTier91 : Q) := by decide +kernel

def sqTier91 : Q := 5005633084498812702991073011495073261873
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

def dTier92 : Q := 25054761476508642508674514268137124345475576434089466491178280258051482952012691
theorem dTier92Bracket :
    ((((dTier92 - 2) ^ 3) * mb) : Q) < (((degree92 ^ 3) * nb) : Q) ∧
    (((degree92 ^ 3) * nb) : Q) ≤ (((dTier92 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier92 / 2))) + 1) : Q) = (dTier92 : Q) := by decide +kernel

def sqTier92 : Q := 5005473152111460732160380067634752579927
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

def dTier93 : Q := 25053411284795768798889634219458241056635447471333001093120340051583048900831377
theorem dTier93Bracket :
    ((((dTier93 - 2) ^ 3) * mb) : Q) < (((degree93 ^ 3) * nb) : Q) ∧
    (((degree93 ^ 3) * nb) : Q) ≤ (((dTier93 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier93 / 2))) + 1) : Q) = (dTier93 : Q) := by decide +kernel

def sqTier93 : Q := 5005338278757567530215559754083551874538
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

def dTier94 : Q := 25052272815835027198424681512269311757863277135953481747388793431337238964115761
theorem dTier94Bracket :
    ((((dTier94 - 2) ^ 3) * mb) : Q) < (((degree94 ^ 3) * nb) : Q) ∧
    (((degree94 ^ 3) * nb) : Q) ≤ (((dTier94 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier94 / 2))) + 1) : Q) = (dTier94 : Q) := by decide +kernel

def sqTier94 : Q := 5005224551989153982558879196133114734748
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

def dTier95 : Q := 25051312964913017705286650453177266271682450457500751318049743028251379154496525
theorem dTier95Bracket :
    ((((dTier95 - 2) ^ 3) * mb) : Q) < (((degree95 ^ 3) * nb) : Q) ∧
    (((degree95 ^ 3) * nb) : Q) ≤ (((dTier95 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier95 / 2))) + 1) : Q) = (dTier95 : Q) := by decide +kernel

def sqTier95 : Q := 5005128666169633815888987460216093411529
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

def dTier96 : Q := 25050503775884488034051136823149450388747990378872435062106765331753480166735733
theorem dTier96Bracket :
    ((((dTier96 - 2) ^ 3) * mb) : Q) < (((degree96 ^ 3) * nb) : Q) ∧
    (((degree96 ^ 3) * nb) : Q) ≤ (((dTier96 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier96 / 2))) + 1) : Q) = (dTier96 : Q) := by decide +kernel

def sqTier96 : Q := 5005047829530152255690869183993100023946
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

def dTier97 : Q := 25049821648469209535501534205632956500934742626572826620068825863817539394860811
theorem dTier97Bracket :
    ((((dTier97 - 2) ^ 3) * mb) : Q) < (((degree97 ^ 3) * nb) : Q) ∧
    (((degree97 ^ 3) * nb) : Q) ≤ (((dTier97 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier97 / 2))) + 1) : Q) = (dTier97 : Q) := by decide +kernel

def sqTier97 : Q := 5004979685120530989776335774091807661556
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

def dTier98 : Q := 25049246665262876890305752441424358860285858088499460801593715760972136098995383
theorem dTier98Bracket :
    ((((dTier98 - 2) ^ 3) * mb) : Q) < (((degree98 ^ 3) * nb) : Q) ∧
    (((degree98 ^ 3) * nb) : Q) ≤ (((dTier98 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier98 / 2))) + 1) : Q) = (dTier98 : Q) := by decide +kernel

def sqTier98 : Q := 5004922243678005122890583686412576637264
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

def dTier99 : Q := 25048762021067725002376311013811968958069956658425803275096716075932236138414733
theorem dTier99Bracket :
    ((((dTier99 - 2) ^ 3) * mb) : Q) < (((degree99 ^ 3) * nb) : Q) ∧
    (((degree99 ^ 3) * nb) : Q) ≤ (((dTier99 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier99 / 2))) + 1) : Q) = (dTier99 : Q) := by decide +kernel

def sqTier99 : Q := 5004873826688113923084422852208515790565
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

def dTier100 : Q := 25048353539471361173940642295723435460832019573076338588841389949121867304656745
theorem dTier100Bracket :
    ((((dTier100 - 2) ^ 3) * mb) : Q) < (((degree100 ^ 3) * nb) : Q) ∧
    (((degree100 ^ 3) * nb) : Q) ≤ (((dTier100 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier100 / 2))) + 1) : Q) = (dTier100 : Q) := by decide +kernel

def sqTier100 : Q := 5004833018140701282625773854019009108271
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

def dBank1 : Q := 23955513331027874865007977547529318339083719547675542784600162965458369585036731
theorem dBank1Bracket :
    ((((dBank1 - 2) ^ 3) * mb) : Q) < (((bridgeDegree1 ^ 3) * nb) : Q) ∧
    (((bridgeDegree1 ^ 3) * nb) : Q) ≤ (((dBank1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank1 / 2))) + 1) : Q) = (dBank1 : Q) := by decide +kernel

def sqBank1 : Q := 4894436977940146576446978935359202106203
theorem sqrtBank1 :
    ((sqBank1 ^ 2) : Q) ≤ (dBank1 : Q) ∧
    (dBank1 : Q) < (((sqBank1 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank1Capacity :
    (((4 * sqBank1) * eb) : Q) > ((((3 * (up (bridgeHeight1 * eb))) + (2 * (up (entryWidth1 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight1 * eb)) : Q) < ((up (ceiling100 * eb)) : Q) ∧
    ((up (ceiling100 * eb)) : Q) < ((up (bridgeParent1 * eb)) : Q) ∧
    (((up (bridgeParent1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1entry :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (bridgeHeight1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (entryWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling100)) : Q) < ((entry1Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth1 * eb))) - ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb)))) - (up ((entry1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (entryWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (entryWidth1 * eb)))) + ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb))))) + (32 * dBank1)) : Q) ∧
    ((up (entryWidth1 * eb)) : Q) > (((max (up (bridgeParent1 * eb)) (up (bridgeHeight1 * eb))) + 6) : Q) ∧
    (((up (entryWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1cleanup :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (cleanWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling100)) : Q) < ((cleanup1Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth1 * eb))) - (up (bridgeHeight1 * eb))) - (up ((cleanup1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (cleanWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (cleanWidth1 * eb)))) + (up (bridgeHeight1 * eb)))) + (32 * dBank1)) : Q) ∧
    ((up (cleanWidth1 * eb)) : Q) > (((max (up (bridgeHeight1 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

def dBank2 : Q := 21381612998506267328750775222202564168979123623348305954105898416716226660079315
theorem dBank2Bracket :
    ((((dBank2 - 2) ^ 3) * mb) : Q) < (((bridgeDegree2 ^ 3) * nb) : Q) ∧
    (((bridgeDegree2 ^ 3) * nb) : Q) ≤ (((dBank2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank2 / 2))) + 1) : Q) = (dBank2 : Q) := by decide +kernel

def sqBank2 : Q := 4624025626930095997254070652299464566872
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

def dBank3 : Q := 18883080909516626503450386588412775288214847393944024262712336027923213808047723
theorem dBank3Bracket :
    ((((dBank3 - 2) ^ 3) * mb) : Q) < (((bridgeDegree3 ^ 3) * nb) : Q) ∧
    (((bridgeDegree3 ^ 3) * nb) : Q) ≤ (((dBank3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank3 / 2))) + 1) : Q) = (dBank3 : Q) := by decide +kernel

def sqBank3 : Q := 4345466707905679778992508885229949081917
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

def dBank4 : Q := 17868620673162980623760074582672228872889446570924996311783725596337146472946951
theorem dBank4Bracket :
    ((((dBank4 - 2) ^ 3) * mb) : Q) < (((bridgeDegree4 ^ 3) * nb) : Q) ∧
    (((bridgeDegree4 ^ 3) * nb) : Q) ≤ (((dBank4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank4 / 2))) + 1) : Q) = (dBank4 : Q) := by decide +kernel

def sqBank4 : Q := 4227129128990854547509612042344942395251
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

def dBank5 : Q := 17429183453239672976856148882830289726804078004662393200226677357483964193075887
theorem dBank5Bracket :
    ((((dBank5 - 2) ^ 3) * mb) : Q) < (((bridgeDegree5 ^ 3) * nb) : Q) ∧
    (((bridgeDegree5 ^ 3) * nb) : Q) ≤ (((dBank5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank5 / 2))) + 1) : Q) = (dBank5 : Q) := by decide +kernel

def sqBank5 : Q := 4174827356099851103980140087961069327041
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

def dBank6 : Q := 17267652419682646753607134063093135489862695333139632546698413174818722680028623
theorem dBank6Bracket :
    ((((dBank6 - 2) ^ 3) * mb) : Q) < (((bridgeDegree6 ^ 3) * nb) : Q) ∧
    (((bridgeDegree6 ^ 3) * nb) : Q) ≤ (((dBank6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank6 / 2))) + 1) : Q) = (dBank6 : Q) := by decide +kernel

def sqBank6 : Q := 4155436489670206324522405370068369699509
theorem sqrtBank6 :
    ((sqBank6 ^ 2) : Q) ≤ (dBank6 : Q) ∧
    (dBank6 : Q) < (((sqBank6 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank6Capacity :
    (((4 * sqBank6) * eb) : Q) > ((((3 * (up (bridgeHeight6 * eb))) + (2 * (up (entryWidth6 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight6 * eb)) : Q) < ((up (bridgeParent5 * eb)) : Q) ∧
    ((up (bridgeParent5 * eb)) : Q) < ((up (bridgeParent6 * eb)) : Q) ∧
    (((up (bridgeParent6 * eb)) + 3) : Q) < ((nb / dBank6) : Q) := by decide +kernel

theorem roundedBank6entry :
    ((2 * (((((nb / dBank6) + ((4 * sqBank6) * eb)) + (dBank6 * (up (entryWidth6 * eb)))) + (32 * mb)) + dBank6)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent6 * eb)) + 2) : Q) < ((nb / dBank6) : Q) ∧
    (((4 * sqBank6) * eb) : Q) < ((nb / dBank6) : Q) ∧
    ((((bridgeDegree6 * (((((nb / dBank6) + ((4 * sqBank6) * eb)) + (dBank6 * (up (entryWidth6 * eb)))) + (32 * mb)) + dBank6)) / ((3 * dBank6) * (up (bridgeHeight6 * eb)))) + (((1 / ((3 * bridgeDegree6) * b)) * (1 + (((up (entryWidth6 * eb)) + 1) / ((nb / dBank6) - 2)))) / bridgeParent5)) : Q) < ((entry6Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth6 * eb))) - ((up (bridgeParent6 * eb)) + (up (bridgeHeight6 * eb)))) - (up ((entry6Joint + xi) * ((dBank6 * mb) / bridgeDegree6)))) : Q) ≥ ((xi * ((dBank6 * mb) / bridgeDegree6)) : Q) ∧
    ((15 * ((nb / dBank6) + (dBank6 * ((up (entryWidth6 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank6) + (3 * (up (entryWidth6 * eb)))) + ((up (bridgeParent6 * eb)) + (up (bridgeHeight6 * eb))))) + (32 * dBank6)) : Q) ∧
    ((up (entryWidth6 * eb)) : Q) > (((max (up (bridgeParent6 * eb)) (up (bridgeHeight6 * eb))) + 6) : Q) ∧
    (((up (entryWidth6 * eb)) + 3) : Q) < ((nb / dBank6) : Q) := by decide +kernel

theorem roundedBank6cleanup :
    ((2 * (((((nb / dBank6) + ((4 * sqBank6) * eb)) + (dBank6 * (up (cleanWidth6 * eb)))) + (32 * mb)) + dBank6)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight6 * eb)) + 2) : Q) < ((nb / dBank6) : Q) ∧
    (((4 * sqBank6) * eb) : Q) < ((nb / dBank6) : Q) ∧
    ((((bridgeDegree6 * (((((nb / dBank6) + ((4 * sqBank6) * eb)) + (dBank6 * (up (cleanWidth6 * eb)))) + (32 * mb)) + dBank6)) / ((3 * dBank6) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree6) * b)) * (1 + (((up (cleanWidth6 * eb)) + 1) / ((nb / dBank6) - 2)))) / bridgeParent5)) : Q) < ((cleanup6Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth6 * eb))) - (up (bridgeHeight6 * eb))) - (up ((cleanup6Joint + xi) * ((dBank6 * mb) / bridgeDegree6)))) : Q) ≥ ((xi * ((dBank6 * mb) / bridgeDegree6)) : Q) ∧
    ((15 * ((nb / dBank6) + (dBank6 * ((up (cleanWidth6 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank6) + (3 * (up (cleanWidth6 * eb)))) + (up (bridgeHeight6 * eb)))) + (32 * dBank6)) : Q) ∧
    ((up (cleanWidth6 * eb)) : Q) > (((max (up (bridgeHeight6 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth6 * eb)) + 3) : Q) < ((nb / dBank6) : Q) := by decide +kernel

def dBank7 : Q := 17212187185961310948661941521832642153917869245828588472369880689586379403381057
theorem dBank7Bracket :
    ((((dBank7 - 2) ^ 3) * mb) : Q) < (((bridgeDegree7 ^ 3) * nb) : Q) ∧
    (((bridgeDegree7 ^ 3) * nb) : Q) ≤ (((dBank7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank7 / 2))) + 1) : Q) = (dBank7 : Q) := by decide +kernel

def sqBank7 : Q := 4148757306225722207213992069436693844111
theorem sqrtBank7 :
    ((sqBank7 ^ 2) : Q) ≤ (dBank7 : Q) ∧
    (dBank7 : Q) < (((sqBank7 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank7Capacity :
    (((4 * sqBank7) * eb) : Q) > ((((3 * (up (bridgeHeight7 * eb))) + (2 * (up (entryWidth7 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight7 * eb)) : Q) < ((up (bridgeParent6 * eb)) : Q) ∧
    ((up (bridgeParent6 * eb)) : Q) < ((up (bridgeParent7 * eb)) : Q) ∧
    (((up (bridgeParent7 * eb)) + 3) : Q) < ((nb / dBank7) : Q) := by decide +kernel

theorem roundedBank7entry :
    ((2 * (((((nb / dBank7) + ((4 * sqBank7) * eb)) + (dBank7 * (up (entryWidth7 * eb)))) + (32 * mb)) + dBank7)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent7 * eb)) + 2) : Q) < ((nb / dBank7) : Q) ∧
    (((4 * sqBank7) * eb) : Q) < ((nb / dBank7) : Q) ∧
    ((((bridgeDegree7 * (((((nb / dBank7) + ((4 * sqBank7) * eb)) + (dBank7 * (up (entryWidth7 * eb)))) + (32 * mb)) + dBank7)) / ((3 * dBank7) * (up (bridgeHeight7 * eb)))) + (((1 / ((3 * bridgeDegree7) * b)) * (1 + (((up (entryWidth7 * eb)) + 1) / ((nb / dBank7) - 2)))) / bridgeParent6)) : Q) < ((entry7Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth7 * eb))) - ((up (bridgeParent7 * eb)) + (up (bridgeHeight7 * eb)))) - (up ((entry7Joint + xi) * ((dBank7 * mb) / bridgeDegree7)))) : Q) ≥ ((xi * ((dBank7 * mb) / bridgeDegree7)) : Q) ∧
    ((15 * ((nb / dBank7) + (dBank7 * ((up (entryWidth7 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank7) + (3 * (up (entryWidth7 * eb)))) + ((up (bridgeParent7 * eb)) + (up (bridgeHeight7 * eb))))) + (32 * dBank7)) : Q) ∧
    ((up (entryWidth7 * eb)) : Q) > (((max (up (bridgeParent7 * eb)) (up (bridgeHeight7 * eb))) + 6) : Q) ∧
    (((up (entryWidth7 * eb)) + 3) : Q) < ((nb / dBank7) : Q) := by decide +kernel

theorem roundedBank7cleanup :
    ((2 * (((((nb / dBank7) + ((4 * sqBank7) * eb)) + (dBank7 * (up (cleanWidth7 * eb)))) + (32 * mb)) + dBank7)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight7 * eb)) + 2) : Q) < ((nb / dBank7) : Q) ∧
    (((4 * sqBank7) * eb) : Q) < ((nb / dBank7) : Q) ∧
    ((((bridgeDegree7 * (((((nb / dBank7) + ((4 * sqBank7) * eb)) + (dBank7 * (up (cleanWidth7 * eb)))) + (32 * mb)) + dBank7)) / ((3 * dBank7) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree7) * b)) * (1 + (((up (cleanWidth7 * eb)) + 1) / ((nb / dBank7) - 2)))) / bridgeParent6)) : Q) < ((cleanup7Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth7 * eb))) - (up (bridgeHeight7 * eb))) - (up ((cleanup7Joint + xi) * ((dBank7 * mb) / bridgeDegree7)))) : Q) ≥ ((xi * ((dBank7 * mb) / bridgeDegree7)) : Q) ∧
    ((15 * ((nb / dBank7) + (dBank7 * ((up (cleanWidth7 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank7) + (3 * (up (cleanWidth7 * eb)))) + (up (bridgeHeight7 * eb)))) + (32 * dBank7)) : Q) ∧
    ((up (cleanWidth7 * eb)) : Q) > (((max (up (bridgeHeight7 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth7 * eb)) + 3) : Q) < ((nb / dBank7) : Q) := by decide +kernel

def dBank8 : Q := 17193605562654599605590108599516279648802467551703150123450793665627500735440589
theorem dBank8Bracket :
    ((((dBank8 - 2) ^ 3) * mb) : Q) < (((bridgeDegree8 ^ 3) * nb) : Q) ∧
    (((bridgeDegree8 ^ 3) * nb) : Q) ≤ (((dBank8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank8 / 2))) + 1) : Q) = (dBank8 : Q) := by decide +kernel

def sqBank8 : Q := 4146517281123352511909487054338638303534
theorem sqrtBank8 :
    ((sqBank8 ^ 2) : Q) ≤ (dBank8 : Q) ∧
    (dBank8 : Q) < (((sqBank8 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank8Capacity :
    (((4 * sqBank8) * eb) : Q) > ((((3 * (up (bridgeHeight8 * eb))) + (2 * (up (entryWidth8 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight8 * eb)) : Q) < ((up (bridgeParent7 * eb)) : Q) ∧
    ((up (bridgeParent7 * eb)) : Q) < ((up (bridgeParent8 * eb)) : Q) ∧
    (((up (bridgeParent8 * eb)) + 3) : Q) < ((nb / dBank8) : Q) := by decide +kernel

theorem roundedBank8entry :
    ((2 * (((((nb / dBank8) + ((4 * sqBank8) * eb)) + (dBank8 * (up (entryWidth8 * eb)))) + (32 * mb)) + dBank8)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent8 * eb)) + 2) : Q) < ((nb / dBank8) : Q) ∧
    (((4 * sqBank8) * eb) : Q) < ((nb / dBank8) : Q) ∧
    ((((bridgeDegree8 * (((((nb / dBank8) + ((4 * sqBank8) * eb)) + (dBank8 * (up (entryWidth8 * eb)))) + (32 * mb)) + dBank8)) / ((3 * dBank8) * (up (bridgeHeight8 * eb)))) + (((1 / ((3 * bridgeDegree8) * b)) * (1 + (((up (entryWidth8 * eb)) + 1) / ((nb / dBank8) - 2)))) / bridgeParent7)) : Q) < ((entry8Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth8 * eb))) - ((up (bridgeParent8 * eb)) + (up (bridgeHeight8 * eb)))) - (up ((entry8Joint + xi) * ((dBank8 * mb) / bridgeDegree8)))) : Q) ≥ ((xi * ((dBank8 * mb) / bridgeDegree8)) : Q) ∧
    ((15 * ((nb / dBank8) + (dBank8 * ((up (entryWidth8 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank8) + (3 * (up (entryWidth8 * eb)))) + ((up (bridgeParent8 * eb)) + (up (bridgeHeight8 * eb))))) + (32 * dBank8)) : Q) ∧
    ((up (entryWidth8 * eb)) : Q) > (((max (up (bridgeParent8 * eb)) (up (bridgeHeight8 * eb))) + 6) : Q) ∧
    (((up (entryWidth8 * eb)) + 3) : Q) < ((nb / dBank8) : Q) := by decide +kernel

theorem roundedBank8cleanup :
    ((2 * (((((nb / dBank8) + ((4 * sqBank8) * eb)) + (dBank8 * (up (cleanWidth8 * eb)))) + (32 * mb)) + dBank8)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight8 * eb)) + 2) : Q) < ((nb / dBank8) : Q) ∧
    (((4 * sqBank8) * eb) : Q) < ((nb / dBank8) : Q) ∧
    ((((bridgeDegree8 * (((((nb / dBank8) + ((4 * sqBank8) * eb)) + (dBank8 * (up (cleanWidth8 * eb)))) + (32 * mb)) + dBank8)) / ((3 * dBank8) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree8) * b)) * (1 + (((up (cleanWidth8 * eb)) + 1) / ((nb / dBank8) - 2)))) / bridgeParent7)) : Q) < ((cleanup8Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth8 * eb))) - (up (bridgeHeight8 * eb))) - (up ((cleanup8Joint + xi) * ((dBank8 * mb) / bridgeDegree8)))) : Q) ≥ ((xi * ((dBank8 * mb) / bridgeDegree8)) : Q) ∧
    ((15 * ((nb / dBank8) + (dBank8 * ((up (cleanWidth8 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank8) + (3 * (up (cleanWidth8 * eb)))) + (up (bridgeHeight8 * eb)))) + (32 * dBank8)) : Q) ∧
    ((up (cleanWidth8 * eb)) : Q) > (((max (up (bridgeHeight8 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth8 * eb)) + 3) : Q) < ((nb / dBank8) : Q) := by decide +kernel

def dBank9 : Q := 17187432567053965675157654943161138722336915493853909569818305627210631516556299
theorem dBank9Bracket :
    ((((dBank9 - 2) ^ 3) * mb) : Q) < (((bridgeDegree9 ^ 3) * nb) : Q) ∧
    (((bridgeDegree9 ^ 3) * nb) : Q) ≤ (((dBank9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank9 / 2))) + 1) : Q) = (dBank9 : Q) := by decide +kernel

def sqBank9 : Q := 4145772855216981816543657917608049115072
theorem sqrtBank9 :
    ((sqBank9 ^ 2) : Q) ≤ (dBank9 : Q) ∧
    (dBank9 : Q) < (((sqBank9 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank9Capacity :
    (((4 * sqBank9) * eb) : Q) > ((((3 * (up (bridgeHeight9 * eb))) + (2 * (up (entryWidth9 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight9 * eb)) : Q) < ((up (bridgeParent8 * eb)) : Q) ∧
    ((up (bridgeParent8 * eb)) : Q) < ((up (bridgeParent9 * eb)) : Q) ∧
    (((up (bridgeParent9 * eb)) + 3) : Q) < ((nb / dBank9) : Q) := by decide +kernel

theorem roundedBank9entry :
    ((2 * (((((nb / dBank9) + ((4 * sqBank9) * eb)) + (dBank9 * (up (entryWidth9 * eb)))) + (32 * mb)) + dBank9)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent9 * eb)) + 2) : Q) < ((nb / dBank9) : Q) ∧
    (((4 * sqBank9) * eb) : Q) < ((nb / dBank9) : Q) ∧
    ((((bridgeDegree9 * (((((nb / dBank9) + ((4 * sqBank9) * eb)) + (dBank9 * (up (entryWidth9 * eb)))) + (32 * mb)) + dBank9)) / ((3 * dBank9) * (up (bridgeHeight9 * eb)))) + (((1 / ((3 * bridgeDegree9) * b)) * (1 + (((up (entryWidth9 * eb)) + 1) / ((nb / dBank9) - 2)))) / bridgeParent8)) : Q) < ((entry9Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth9 * eb))) - ((up (bridgeParent9 * eb)) + (up (bridgeHeight9 * eb)))) - (up ((entry9Joint + xi) * ((dBank9 * mb) / bridgeDegree9)))) : Q) ≥ ((xi * ((dBank9 * mb) / bridgeDegree9)) : Q) ∧
    ((15 * ((nb / dBank9) + (dBank9 * ((up (entryWidth9 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank9) + (3 * (up (entryWidth9 * eb)))) + ((up (bridgeParent9 * eb)) + (up (bridgeHeight9 * eb))))) + (32 * dBank9)) : Q) ∧
    ((up (entryWidth9 * eb)) : Q) > (((max (up (bridgeParent9 * eb)) (up (bridgeHeight9 * eb))) + 6) : Q) ∧
    (((up (entryWidth9 * eb)) + 3) : Q) < ((nb / dBank9) : Q) := by decide +kernel

theorem roundedBank9cleanup :
    ((2 * (((((nb / dBank9) + ((4 * sqBank9) * eb)) + (dBank9 * (up (cleanWidth9 * eb)))) + (32 * mb)) + dBank9)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight9 * eb)) + 2) : Q) < ((nb / dBank9) : Q) ∧
    (((4 * sqBank9) * eb) : Q) < ((nb / dBank9) : Q) ∧
    ((((bridgeDegree9 * (((((nb / dBank9) + ((4 * sqBank9) * eb)) + (dBank9 * (up (cleanWidth9 * eb)))) + (32 * mb)) + dBank9)) / ((3 * dBank9) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree9) * b)) * (1 + (((up (cleanWidth9 * eb)) + 1) / ((nb / dBank9) - 2)))) / bridgeParent8)) : Q) < ((cleanup9Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth9 * eb))) - (up (bridgeHeight9 * eb))) - (up ((cleanup9Joint + xi) * ((dBank9 * mb) / bridgeDegree9)))) : Q) ≥ ((xi * ((dBank9 * mb) / bridgeDegree9)) : Q) ∧
    ((15 * ((nb / dBank9) + (dBank9 * ((up (cleanWidth9 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank9) + (3 * (up (cleanWidth9 * eb)))) + (up (bridgeHeight9 * eb)))) + (32 * dBank9)) : Q) ∧
    ((up (cleanWidth9 * eb)) : Q) > (((max (up (bridgeHeight9 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth9 * eb)) + 3) : Q) < ((nb / dBank9) : Q) := by decide +kernel

def dBank10 : Q := 17185387424643145978792112909855639275421600076506622757716135446238238674889633
theorem dBank10Bracket :
    ((((dBank10 - 2) ^ 3) * mb) : Q) < (((bridgeDegree10 ^ 3) * nb) : Q) ∧
    (((bridgeDegree10 ^ 3) * nb) : Q) ≤ (((dBank10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank10 / 2))) + 1) : Q) = (dBank10 : Q) := by decide +kernel

def sqBank10 : Q := 4145526193940058314197751261894308967364
theorem sqrtBank10 :
    ((sqBank10 ^ 2) : Q) ≤ (dBank10 : Q) ∧
    (dBank10 : Q) < (((sqBank10 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank10Capacity :
    (((4 * sqBank10) * eb) : Q) > ((((3 * (up (bridgeHeight10 * eb))) + (2 * (up (entryWidth10 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight10 * eb)) : Q) < ((up (bridgeParent9 * eb)) : Q) ∧
    ((up (bridgeParent9 * eb)) : Q) < ((up (bridgeParent10 * eb)) : Q) ∧
    (((up (bridgeParent10 * eb)) + 3) : Q) < ((nb / dBank10) : Q) := by decide +kernel

theorem roundedBank10entry :
    ((2 * (((((nb / dBank10) + ((4 * sqBank10) * eb)) + (dBank10 * (up (entryWidth10 * eb)))) + (32 * mb)) + dBank10)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent10 * eb)) + 2) : Q) < ((nb / dBank10) : Q) ∧
    (((4 * sqBank10) * eb) : Q) < ((nb / dBank10) : Q) ∧
    ((((bridgeDegree10 * (((((nb / dBank10) + ((4 * sqBank10) * eb)) + (dBank10 * (up (entryWidth10 * eb)))) + (32 * mb)) + dBank10)) / ((3 * dBank10) * (up (bridgeHeight10 * eb)))) + (((1 / ((3 * bridgeDegree10) * b)) * (1 + (((up (entryWidth10 * eb)) + 1) / ((nb / dBank10) - 2)))) / bridgeParent9)) : Q) < ((entry10Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth10 * eb))) - ((up (bridgeParent10 * eb)) + (up (bridgeHeight10 * eb)))) - (up ((entry10Joint + xi) * ((dBank10 * mb) / bridgeDegree10)))) : Q) ≥ ((xi * ((dBank10 * mb) / bridgeDegree10)) : Q) ∧
    ((15 * ((nb / dBank10) + (dBank10 * ((up (entryWidth10 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank10) + (3 * (up (entryWidth10 * eb)))) + ((up (bridgeParent10 * eb)) + (up (bridgeHeight10 * eb))))) + (32 * dBank10)) : Q) ∧
    ((up (entryWidth10 * eb)) : Q) > (((max (up (bridgeParent10 * eb)) (up (bridgeHeight10 * eb))) + 6) : Q) ∧
    (((up (entryWidth10 * eb)) + 3) : Q) < ((nb / dBank10) : Q) := by decide +kernel

theorem roundedBank10cleanup :
    ((2 * (((((nb / dBank10) + ((4 * sqBank10) * eb)) + (dBank10 * (up (cleanWidth10 * eb)))) + (32 * mb)) + dBank10)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight10 * eb)) + 2) : Q) < ((nb / dBank10) : Q) ∧
    (((4 * sqBank10) * eb) : Q) < ((nb / dBank10) : Q) ∧
    ((((bridgeDegree10 * (((((nb / dBank10) + ((4 * sqBank10) * eb)) + (dBank10 * (up (cleanWidth10 * eb)))) + (32 * mb)) + dBank10)) / ((3 * dBank10) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree10) * b)) * (1 + (((up (cleanWidth10 * eb)) + 1) / ((nb / dBank10) - 2)))) / bridgeParent9)) : Q) < ((cleanup10Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth10 * eb))) - (up (bridgeHeight10 * eb))) - (up ((cleanup10Joint + xi) * ((dBank10 * mb) / bridgeDegree10)))) : Q) ≥ ((xi * ((dBank10 * mb) / bridgeDegree10)) : Q) ∧
    ((15 * ((nb / dBank10) + (dBank10 * ((up (cleanWidth10 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank10) + (3 * (up (cleanWidth10 * eb)))) + (up (bridgeHeight10 * eb)))) + (32 * dBank10)) : Q) ∧
    ((up (cleanWidth10 * eb)) : Q) > (((max (up (bridgeHeight10 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth10 * eb)) + 3) : Q) < ((nb / dBank10) : Q) := by decide +kernel

def dBank11 : Q := 17184710608824503652599113963739187799254606629176833073066899125720989973964301
theorem dBank11Bracket :
    ((((dBank11 - 2) ^ 3) * mb) : Q) < (((bridgeDegree11 ^ 3) * nb) : Q) ∧
    (((bridgeDegree11 ^ 3) * nb) : Q) ≤ (((dBank11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank11 / 2))) + 1) : Q) = (dBank11 : Q) := by decide +kernel

def sqBank11 : Q := 4145444561060309687445784744790774630890
theorem sqrtBank11 :
    ((sqBank11 ^ 2) : Q) ≤ (dBank11 : Q) ∧
    (dBank11 : Q) < (((sqBank11 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank11Capacity :
    (((4 * sqBank11) * eb) : Q) > ((((3 * (up (bridgeHeight11 * eb))) + (2 * (up (entryWidth11 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight11 * eb)) : Q) < ((up (bridgeParent10 * eb)) : Q) ∧
    ((up (bridgeParent10 * eb)) : Q) < ((up (bridgeParent11 * eb)) : Q) ∧
    (((up (bridgeParent11 * eb)) + 3) : Q) < ((nb / dBank11) : Q) := by decide +kernel

theorem roundedBank11entry :
    ((2 * (((((nb / dBank11) + ((4 * sqBank11) * eb)) + (dBank11 * (up (entryWidth11 * eb)))) + (32 * mb)) + dBank11)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent11 * eb)) + 2) : Q) < ((nb / dBank11) : Q) ∧
    (((4 * sqBank11) * eb) : Q) < ((nb / dBank11) : Q) ∧
    ((((bridgeDegree11 * (((((nb / dBank11) + ((4 * sqBank11) * eb)) + (dBank11 * (up (entryWidth11 * eb)))) + (32 * mb)) + dBank11)) / ((3 * dBank11) * (up (bridgeHeight11 * eb)))) + (((1 / ((3 * bridgeDegree11) * b)) * (1 + (((up (entryWidth11 * eb)) + 1) / ((nb / dBank11) - 2)))) / bridgeParent10)) : Q) < ((entry11Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth11 * eb))) - ((up (bridgeParent11 * eb)) + (up (bridgeHeight11 * eb)))) - (up ((entry11Joint + xi) * ((dBank11 * mb) / bridgeDegree11)))) : Q) ≥ ((xi * ((dBank11 * mb) / bridgeDegree11)) : Q) ∧
    ((15 * ((nb / dBank11) + (dBank11 * ((up (entryWidth11 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank11) + (3 * (up (entryWidth11 * eb)))) + ((up (bridgeParent11 * eb)) + (up (bridgeHeight11 * eb))))) + (32 * dBank11)) : Q) ∧
    ((up (entryWidth11 * eb)) : Q) > (((max (up (bridgeParent11 * eb)) (up (bridgeHeight11 * eb))) + 6) : Q) ∧
    (((up (entryWidth11 * eb)) + 3) : Q) < ((nb / dBank11) : Q) := by decide +kernel

theorem roundedBank11cleanup :
    ((2 * (((((nb / dBank11) + ((4 * sqBank11) * eb)) + (dBank11 * (up (cleanWidth11 * eb)))) + (32 * mb)) + dBank11)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight11 * eb)) + 2) : Q) < ((nb / dBank11) : Q) ∧
    (((4 * sqBank11) * eb) : Q) < ((nb / dBank11) : Q) ∧
    ((((bridgeDegree11 * (((((nb / dBank11) + ((4 * sqBank11) * eb)) + (dBank11 * (up (cleanWidth11 * eb)))) + (32 * mb)) + dBank11)) / ((3 * dBank11) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree11) * b)) * (1 + (((up (cleanWidth11 * eb)) + 1) / ((nb / dBank11) - 2)))) / bridgeParent10)) : Q) < ((cleanup11Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth11 * eb))) - (up (bridgeHeight11 * eb))) - (up ((cleanup11Joint + xi) * ((dBank11 * mb) / bridgeDegree11)))) : Q) ≥ ((xi * ((dBank11 * mb) / bridgeDegree11)) : Q) ∧
    ((15 * ((nb / dBank11) + (dBank11 * ((up (cleanWidth11 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank11) + (3 * (up (cleanWidth11 * eb)))) + (up (bridgeHeight11 * eb)))) + (32 * dBank11)) : Q) ∧
    ((up (cleanWidth11 * eb)) : Q) > (((max (up (bridgeHeight11 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth11 * eb)) + 3) : Q) < ((nb / dBank11) : Q) := by decide +kernel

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
#print axioms dBank6Bracket
#print axioms sqrtBank6
#print axioms Bank6Capacity
#print axioms roundedBank6entry
#print axioms roundedBank6cleanup
#print axioms dBank7Bracket
#print axioms sqrtBank7
#print axioms Bank7Capacity
#print axioms roundedBank7entry
#print axioms roundedBank7cleanup
#print axioms dBank8Bracket
#print axioms sqrtBank8
#print axioms Bank8Capacity
#print axioms roundedBank8entry
#print axioms roundedBank8cleanup
#print axioms dBank9Bracket
#print axioms sqrtBank9
#print axioms Bank9Capacity
#print axioms roundedBank9entry
#print axioms roundedBank9cleanup
#print axioms dBank10Bracket
#print axioms sqrtBank10
#print axioms Bank10Capacity
#print axioms roundedBank10entry
#print axioms roundedBank10cleanup
#print axioms dBank11Bracket
#print axioms sqrtBank11
#print axioms Bank11Capacity
#print axioms roundedBank11entry
#print axioms roundedBank11cleanup
end Rounded17Small
