import Round13

open Ledger
open Round13
namespace Rounded13
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 24367117614490637951918966984460892617379544449171071846222386880256224712403317
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4936306069774304214879045009970332768437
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

def tupleBits : Q := (2 ^ 70)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((71 + 3) : Q) ∧
    ((1 / (2 ^ 120)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 60)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 120) - 60) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 120) - 1) : Q) > (62 : Q) ∧
    ((((tupleBits / 4) - 60) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def dTier1 : Q := 27418631915151417257593537490940196972771002372056014714348390782545580925373581
theorem dTier1Bracket :
    ((((dTier1 - 2) ^ 3) * mb) : Q) < (((degree1 ^ 3) * nb) : Q) ∧
    (((degree1 ^ 3) * nb) : Q) ≤ (((dTier1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier1 / 2))) + 1) : Q) = (dTier1 : Q) := by decide +kernel

def sqTier1 : Q := 5236280351084290182860229427010447139645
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

def dTier2 : Q := 25113177068058881231457190855811493730183840595969115673234580627518105545609719
theorem dTier2Bracket :
    ((((dTier2 - 2) ^ 3) * mb) : Q) < (((degree2 ^ 3) * nb) : Q) ∧
    (((degree2 ^ 3) * nb) : Q) ≤ (((dTier2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier2 / 2))) + 1) : Q) = (dTier2 : Q) := by decide +kernel

def sqTier2 : Q := 5011304926669188550093167643360812104555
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

def dTier3 : Q := 23201903403039860359446330290956852460421867262636731977155122542609126789308155
theorem dTier3Bracket :
    ((((dTier3 - 2) ^ 3) * mb) : Q) < (((degree3 ^ 3) * nb) : Q) ∧
    (((degree3 ^ 3) * nb) : Q) ≤ (((dTier3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier3 / 2))) + 1) : Q) = (dTier3 : Q) := by decide +kernel

def sqTier3 : Q := 4816835413737930527033952117747836168710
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

def dTier4 : Q := 21863095298452644931895104638949895192851151620436796954831142381801719671100025
theorem dTier4Bracket :
    ((((dTier4 - 2) ^ 3) * mb) : Q) < (((degree4 ^ 3) * nb) : Q) ∧
    (((degree4 ^ 3) * nb) : Q) ≤ (((dTier4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier4 / 2))) + 1) : Q) = (dTier4 : Q) := by decide +kernel

def sqTier4 : Q := 4675798894141261603185103730256311306243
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

def dTier5 : Q := 21032105406362023477676031706932651681728351874939295059758813445815023643430775
theorem dTier5Bracket :
    ((((dTier5 - 2) ^ 3) * mb) : Q) < (((degree5 ^ 3) * nb) : Q) ∧
    (((degree5 ^ 3) * nb) : Q) ≤ (((dTier5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier5 / 2))) + 1) : Q) = (dTier5 : Q) := by decide +kernel

def sqTier5 : Q := 4586077344132131345674332026095779454554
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

def dTier6 : Q := 20554427052975816990202932541302563332421229520143360631061743375881536266744915
theorem dTier6Bracket :
    ((((dTier6 - 2) ^ 3) * mb) : Q) < (((degree6 ^ 3) * nb) : Q) ∧
    (((degree6 ^ 3) * nb) : Q) ≤ (((dTier6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier6 / 2))) + 1) : Q) = (dTier6 : Q) := by decide +kernel

def sqTier6 : Q := 4533699047463981920433331899413741632822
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

def dTier7 : Q := 20291884039449551371538478669146439874894520917085777689710070582010749502697925
theorem dTier7Bracket :
    ((((dTier7 - 2) ^ 3) * mb) : Q) < (((degree7 ^ 3) * nb) : Q) ∧
    (((degree7 ^ 3) * nb) : Q) ≤ (((dTier7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier7 / 2))) + 1) : Q) = (dTier7 : Q) := by decide +kernel

def sqTier7 : Q := 4504651378236672309193120525564413148294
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

def dTier8 : Q := 20151132358514295647922972523536164349099667340167817605476694345438615723916429
theorem dTier8Bracket :
    ((((dTier8 - 2) ^ 3) * mb) : Q) < (((degree8 ^ 3) * nb) : Q) ∧
    (((degree8 ^ 3) * nb) : Q) ≤ (((dTier8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier8 / 2))) + 1) : Q) = (dTier8 : Q) := by decide +kernel

def sqTier8 : Q := 4489001265149553914516507287082369933353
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

def dTier9 : Q := 20076680254970748124937243346351294473193385032719829544625437412911604757823897
theorem dTier9Bracket :
    ((((dTier9 - 2) ^ 3) * mb) : Q) < (((degree9 ^ 3) * nb) : Q) ∧
    (((degree9 ^ 3) * nb) : Q) ≤ (((dTier9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier9 / 2))) + 1) : Q) = (dTier9 : Q) := by decide +kernel

def sqTier9 : Q := 4480700866490726596152159954765903511652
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

def dTier10 : Q := 20037577540693922217890520267122657389532906458867320827807830844148787693934145
theorem dTier10Bracket :
    ((((dTier10 - 2) ^ 3) * mb) : Q) < (((degree10 ^ 3) * nb) : Q) ∧
    (((degree10 ^ 3) * nb) : Q) ≤ (((dTier10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier10 / 2))) + 1) : Q) = (dTier10 : Q) := by decide +kernel

def sqTier10 : Q := 4476335280192260377092838789158212565717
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

def dTier11 : Q := 20017117363539360701217993288227858253687175789723274863894533253488890944201153
theorem dTier11Bracket :
    ((((dTier11 - 2) ^ 3) * mb) : Q) < (((degree11 ^ 3) * nb) : Q) ∧
    (((degree11 ^ 3) * nb) : Q) ≤ (((dTier11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier11 / 2))) + 1) : Q) = (dTier11 : Q) := by decide +kernel

def sqTier11 : Q := 4474049325112471388120575031331610232907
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

def dTier12 : Q := 20006432731608126509463298070075550561927930111088640169139855754704434369438043
theorem dTier12Bracket :
    ((((dTier12 - 2) ^ 3) * mb) : Q) < (((degree12 ^ 3) * nb) : Q) ∧
    (((degree12 ^ 3) * nb) : Q) ≤ (((dTier12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier12 / 2))) + 1) : Q) = (dTier12 : Q) := by decide +kernel

def sqTier12 : Q := 4472855098436358524895913060922749948575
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

def dTier13 : Q := 20000858763952931584552213186027517006972396271609003491626969634708697094407027
theorem dTier13Bracket :
    ((((dTier13 - 2) ^ 3) * mb) : Q) < (((degree13 ^ 3) * nb) : Q) ∧
    (((degree13 ^ 3) * nb) : Q) ≤ (((dTier13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier13 / 2))) + 1) : Q) = (dTier13 : Q) := by decide +kernel

def sqTier13 : Q := 4472231966697717210948601752332900051767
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

def dTier14 : Q := 19997952487239719842289540555226577263208950032571881580791051713638193463644953
theorem dTier14Bracket :
    ((((dTier14 - 2) ^ 3) * mb) : Q) < (((degree14 ^ 3) * nb) : Q) ∧
    (((degree14 ^ 3) * nb) : Q) ≤ (((dTier14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier14 / 2))) + 1) : Q) = (dTier14 : Q) := by decide +kernel

def sqTier14 : Q := 4471907030254510986806535277279829863684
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

def dTier15 : Q := 19996437572080982559825036678877837731810905726915361185943852551964137810004319
theorem dTier15Bracket :
    ((((dTier15 - 2) ^ 3) * mb) : Q) < (((degree15 ^ 3) * nb) : Q) ∧
    (((degree15 ^ 3) * nb) : Q) ≤ (((dTier15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier15 / 2))) + 1) : Q) = (dTier15 : Q) := by decide +kernel

def sqTier15 : Q := 4471737645712344623061803284400059557625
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

def dTier16 : Q := 19995648027792228772192119869707486739973195657724145154472802223367476025846153
theorem dTier16Bracket :
    ((((dTier16 - 2) ^ 3) * mb) : Q) < (((degree16 ^ 3) * nb) : Q) ∧
    (((degree16 ^ 3) * nb) : Q) ≤ (((dTier16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier16 / 2))) + 1) : Q) = (dTier16 : Q) := by decide +kernel

def sqTier16 : Q := 4471649363243078428859028671020030610271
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

def dTier17 : Q := 19995236563871187013598940800834184390639090490460470830273368269205512204508975
theorem dTier17Bracket :
    ((((dTier17 - 2) ^ 3) * mb) : Q) < (((degree17 ^ 3) * nb) : Q) ∧
    (((degree17 ^ 3) * nb) : Q) ≤ (((dTier17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier17 / 2))) + 1) : Q) = (dTier17 : Q) := by decide +kernel

def sqTier17 : Q := 4471603354935585855265867115218714940268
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

def dTier18 : Q := 19995022141611973904947517746162040564900038622192825590388565878053706951178993
theorem dTier18Bracket :
    ((((dTier18 - 2) ^ 3) * mb) : Q) < (((degree18 ^ 3) * nb) : Q) ∧
    (((degree18 ^ 3) * nb) : Q) ≤ (((dTier18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier18 / 2))) + 1) : Q) = (dTier18 : Q) := by decide +kernel

def sqTier18 : Q := 4471579378878560610914380261182941646528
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

def dTier19 : Q := 19994910404090470808531792732864530500181870144228920255696534970368916071074049
theorem dTier19Bracket :
    ((((dTier19 - 2) ^ 3) * mb) : Q) < (((degree19 ^ 3) * nb) : Q) ∧
    (((degree19 ^ 3) * nb) : Q) ≤ (((dTier19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier19 / 2))) + 1) : Q) = (dTier19 : Q) := by decide +kernel

def sqTier19 : Q := 4471566884671465004087024574309257114077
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

def dTier20 : Q := 19994852177207618877269842630135875612441120650765230368964886420407111537651617
theorem dTier20Bracket :
    ((((dTier20 - 2) ^ 3) * mb) : Q) < (((degree20 ^ 3) * nb) : Q) ∧
    (((degree20 ^ 3) * nb) : Q) ≤ (((dTier20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier20 / 2))) + 1) : Q) = (dTier20 : Q) := by decide +kernel

def sqTier20 : Q := 4471560373874831053914131425867183040140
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

def dTier21 : Q := 19994821835108678591000196436629478294829448965908786531236350885840151853988361
theorem dTier21Bracket :
    ((((dTier21 - 2) ^ 3) * mb) : Q) < (((degree21 ^ 3) * nb) : Q) ∧
    (((degree21 ^ 3) * nb) : Q) ≤ (((dTier21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier21 / 2))) + 1) : Q) = (dTier21 : Q) := by decide +kernel

def sqTier21 : Q := 4471556981087088706830974407052064231145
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

def dTier22 : Q := 19994806023850356486704170398092623607404683108101927034983007665073147372192091
theorem dTier22Bracket :
    ((((dTier22 - 2) ^ 3) * mb) : Q) < (((degree22 ^ 3) * nb) : Q) ∧
    (((degree22 ^ 3) * nb) : Q) ≤ (((dTier22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier22 / 2))) + 1) : Q) = (dTier22 : Q) := by decide +kernel

def sqTier22 : Q := 4471555213105431004737663596119016585623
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

def dTier23 : Q := 19994797784621069614768985842627918428876955925536073244345451461996854980290181
theorem dTier23Bracket :
    ((((dTier23 - 2) ^ 3) * mb) : Q) < (((degree23 ^ 3) * nb) : Q) ∧
    (((degree23 ^ 3) * nb) : Q) ≤ (((dTier23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier23 / 2))) + 1) : Q) = (dTier23 : Q) := by decide +kernel

def sqTier23 : Q := 4471554291811860536695636008725829455279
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

def dTier24 : Q := 19994793491171164686658474512131278783985126322863931097837961536157835444336313
theorem dTier24Bracket :
    ((((dTier24 - 2) ^ 3) * mb) : Q) < (((degree24 ^ 3) * nb) : Q) ∧
    (((degree24 ^ 3) * nb) : Q) ≤ (((dTier24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier24 / 2))) + 1) : Q) = (dTier24 : Q) := by decide +kernel

def sqTier24 : Q := 4471553811727100828925907216003593498107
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

def dTier25 : Q := 19994791253861842971754879021090670005129112655097819719155719992267273918112813
theorem dTier25Bracket :
    ((((dTier25 - 2) ^ 3) * mb) : Q) < (((degree25 ^ 3) * nb) : Q) ∧
    (((degree25 ^ 3) * nb) : Q) ≤ (((dTier25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier25 / 2))) + 1) : Q) = (dTier25 : Q) := by decide +kernel

def sqTier25 : Q := 4471553561555742225005859613411908598956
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

def dTier26 : Q := 19994790088004074364362237263322479265909575530032314751768992803552222954680877
theorem dTier26Bracket :
    ((((dTier26 - 2) ^ 3) * mb) : Q) < (((degree26 ^ 3) * nb) : Q) ∧
    (((degree26 ^ 3) * nb) : Q) ≤ (((dTier26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier26 / 2))) + 1) : Q) = (dTier26 : Q) := by decide +kernel

def sqTier26 : Q := 4471553431191902280695951140249963351523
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

def dTier27 : Q := 19994789480477805519081354563073554932903801291090418862308894797568920153553179
theorem dTier27Bracket :
    ((((dTier27 - 2) ^ 3) * mb) : Q) < (((degree27 ^ 3) * nb) : Q) ∧
    (((degree27 ^ 3) * nb) : Q) ≤ (((dTier27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier27 / 2))) + 1) : Q) = (dTier27 : Q) := by decide +kernel

def sqTier27 : Q := 4471553363259551386462341055691325248875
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

def dTier28 : Q := 19994789163897039197217578251748038835142453057546312605933786688230711988704267
theorem dTier28Bracket :
    ((((dTier28 - 2) ^ 3) * mb) : Q) < (((degree28 ^ 3) * nb) : Q) ∧
    (((degree28 ^ 3) * nb) : Q) ≤ (((dTier28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier28 / 2))) + 1) : Q) = (dTier28 : Q) := by decide +kernel

def sqTier28 : Q := 4471553327860134018868847062877996252950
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

def dTier29 : Q := 19994788998927417802806349127423528272216239621520281221470072475182976427947975
theorem dTier29Bracket :
    ((((dTier29 - 2) ^ 3) * mb) : Q) < (((degree29 ^ 3) * nb) : Q) ∧
    (((degree29 ^ 3) * nb) : Q) ≤ (((dTier29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier29 / 2))) + 1) : Q) = (dTier29 : Q) := by decide +kernel

def sqTier29 : Q := 4471553309413566390250913138367591548093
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

def dTier30 : Q := 19994788912962070418807251709125884346246011229783089776311987592382806316121081
theorem dTier30Bracket :
    ((((dTier30 - 2) ^ 3) * mb) : Q) < (((degree30 ^ 3) * nb) : Q) ∧
    (((degree30 ^ 3) * nb) : Q) ≤ (((dTier30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier30 / 2))) + 1) : Q) = (dTier30 : Q) := by decide +kernel

def sqTier30 : Q := 4471553299801096010503518868050646748388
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

def dTier31 : Q := 19994788868165696229478994272235939444952141619418462381239177235031592937560141
theorem dTier31Bracket :
    ((((dTier31 - 2) ^ 3) * mb) : Q) < (((degree31 ^ 3) * nb) : Q) ∧
    (((degree31 ^ 3) * nb) : Q) ≤ (((dTier31 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier31 / 2))) + 1) : Q) = (dTier31 : Q) := by decide +kernel

def sqTier31 : Q := 4471553294792056510022626687401695107118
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

def dTier32 : Q := 19994788844822393457542682441931004193932053220730823574107121019696717762609293
theorem dTier32Bracket :
    ((((dTier32 - 2) ^ 3) * mb) : Q) < (((degree32 ^ 3) * nb) : Q) ∧
    (((degree32 ^ 3) * nb) : Q) ≤ (((dTier32 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier32 / 2))) + 1) : Q) = (dTier32 : Q) := by decide +kernel

def sqTier32 : Q := 4471553292181855843742185114275925546225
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

def dTier33 : Q := 19994788832658244172201219603927909369584694941842855881428362726925483729044793
theorem dTier33Bracket :
    ((((dTier33 - 2) ^ 3) * mb) : Q) < (((degree33 ^ 3) * nb) : Q) ∧
    (((degree33 ^ 3) * nb) : Q) ≤ (((dTier33 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier33 / 2))) + 1) : Q) = (dTier33 : Q) := by decide +kernel

def sqTier33 : Q := 4471553290821685395985301196528107142147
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

def dTier34 : Q := 19994788826319529847630638618900772659403869642591862974957749319151559296475537
theorem dTier34Bracket :
    ((((dTier34 - 2) ^ 3) * mb) : Q) < (((degree34 ^ 3) * nb) : Q) ∧
    (((degree34 ^ 3) * nb) : Q) ≤ (((dTier34 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier34 / 2))) + 1) : Q) = (dTier34 : Q) := by decide +kernel

def sqTier34 : Q := 4471553290112903244368791977016981217966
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

def dTier35 : Q := 19994788823016438252685999014515017260828992985571166661585383095515457055590309
theorem dTier35Bracket :
    ((((dTier35 - 2) ^ 3) * mb) : Q) < (((degree35 ^ 3) * nb) : Q) ∧
    (((degree35 ^ 3) * nb) : Q) ≤ (((dTier35 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier35 / 2))) + 1) : Q) = (dTier35 : Q) := by decide +kernel

def sqTier35 : Q := 4471553289743558256086470194621520977092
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

def dTier36 : Q := 19994788821295203705351679692919534802488735384878262230418906034901360273446755
theorem dTier36Bracket :
    ((((dTier36 - 2) ^ 3) * mb) : Q) < (((degree36 ^ 3) * nb) : Q) ∧
    (((degree36 ^ 3) * nb) : Q) ≤ (((dTier36 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier36 / 2))) + 1) : Q) = (dTier36 : Q) := by decide +kernel

def sqTier36 : Q := 4471553289551093307573011443906307096457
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

def dTier37 : Q := 19994788820398271761053833517480999881502089806628584054747089136561743657173743
theorem dTier37Bracket :
    ((((dTier37 - 2) ^ 3) * mb) : Q) < (((degree37 ^ 3) * nb) : Q) ∧
    (((degree37 ^ 3) * nb) : Q) ≤ (((dTier37 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier37 / 2))) + 1) : Q) = (dTier37 : Q) := by decide +kernel

def sqTier37 : Q := 4471553289450800200656024508418811323023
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

def dTier38 : Q := 19994788819930882285355391199300636990618736978124430541770596778044569591288355
theorem dTier38Bracket :
    ((((dTier38 - 2) ^ 3) * mb) : Q) < (((degree38 ^ 3) * nb) : Q) ∧
    (((degree38 ^ 3) * nb) : Q) ≤ (((dTier38 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier38 / 2))) + 1) : Q) = (dTier38 : Q) := by decide +kernel

def sqTier38 : Q := 4471553289398537659493445761020217517583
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

def dTier39 : Q := 19994788819687326546960015389705171272947191543808055435794419139010357731218255
theorem dTier39Bracket :
    ((((dTier39 - 2) ^ 3) * mb) : Q) < (((degree39 ^ 3) * nb) : Q) ∧
    (((degree39 ^ 3) * nb) : Q) ≤ (((dTier39 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier39 / 2))) + 1) : Q) = (dTier39 : Q) := by decide +kernel

def sqTier39 : Q := 4471553289371303751874190055475968764398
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

def dTier40 : Q := 19994788819560410129735847195993196860641426355354447103858596120042291539613509
theorem dTier40Bracket :
    ((((dTier40 - 2) ^ 3) * mb) : Q) < (((degree40 ^ 3) * nb) : Q) ∧
    (((degree40 ^ 3) * nb) : Q) ≤ (((dTier40 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier40 / 2))) + 1) : Q) = (dTier40 : Q) := by decide +kernel

def sqTier40 : Q := 4471553289357112216068718985709004420421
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

def dTier41 : Q := 19994788819494274233833963154073220023965324914988427909293233744114195044922159
theorem dTier41Bracket :
    ((((dTier41 - 2) ^ 3) * mb) : Q) < (((degree41 ^ 3) * nb) : Q) ∧
    (((degree41 ^ 3) * nb) : Q) ≤ (((dTier41 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier41 / 2))) + 1) : Q) = (dTier41 : Q) := by decide +kernel

def sqTier41 : Q := 4471553289349717034615849923036969586994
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

def dTier42 : Q := 19994788819459810948292333505283496477801463484967503901593546151670631933219953
theorem dTier42Bracket :
    ((((dTier42 - 2) ^ 3) * mb) : Q) < (((degree42 ^ 3) * nb) : Q) ∧
    (((degree42 ^ 3) * nb) : Q) ≤ (((dTier42 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier42 / 2))) + 1) : Q) = (dTier42 : Q) := by decide +kernel

def sqTier42 : Q := 4471553289345863420076163158069960326166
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

def dTier43 : Q := 19994788819441852197841865690908156666760591146071456665951857499686857112722065
theorem dTier43Bracket :
    ((((dTier43 - 2) ^ 3) * mb) : Q) < (((degree43 ^ 3) * nb) : Q) ∧
    (((degree43 ^ 3) * nb) : Q) ≤ (((dTier43 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier43 / 2))) + 1) : Q) = (dTier43 : Q) := by decide +kernel

def sqTier43 : Q := 4471553289343855309103488268560529415243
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

def dTier44 : Q := 19994788819432493928231964134877506714719424430984863890312964567078864684150197
theorem dTier44Bracket :
    ((((dTier44 - 2) ^ 3) * mb) : Q) < (((degree44 ^ 3) * nb) : Q) ∧
    (((degree44 ^ 3) * nb) : Q) ≤ (((dTier44 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier44 / 2))) + 1) : Q) = (dTier44 : Q) := by decide +kernel

def sqTier44 : Q := 4471553289342808886417192176088915145239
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

def dTier45 : Q := 19994788819427617352306872041309380491187911765194166750647346711966375421475051
theorem dTier45Bracket :
    ((((dTier45 - 2) ^ 3) * mb) : Q) < (((degree45 ^ 3) * nb) : Q) ∧
    (((degree45 ^ 3) * nb) : Q) ≤ (((dTier45 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier45 / 2))) + 1) : Q) = (dTier45 : Q) := by decide +kernel

def sqTier45 : Q := 4471553289342263597609305788490281782721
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

def dTier46 : Q := 19994788819425076178164160254797737840721391537784821489765221419432244212975441
theorem dTier46Bracket :
    ((((dTier46 - 2) ^ 3) * mb) : Q) < (((degree46 ^ 3) * nb) : Q) ∧
    (((degree46 ^ 3) * nb) : Q) ≤ (((dTier46 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier46 / 2))) + 1) : Q) = (dTier46 : Q) := by decide +kernel

def sqTier46 : Q := 4471553289341979448681821391067516284982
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

def dTier47 : Q := 19994788819423751977306268955023782544861515970361877243259501869890925391688543
theorem dTier47Bracket :
    ((((dTier47 - 2) ^ 3) * mb) : Q) < (((degree47 ^ 3) * nb) : Q) ∧
    (((degree47 ^ 3) * nb) : Q) ≤ (((dTier47 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier47 / 2))) + 1) : Q) = (dTier47 : Q) := by decide +kernel

def sqTier47 : Q := 4471553289341831379233443399448117853516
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

def dTier48 : Q := 19994788819423061938838393739841890539605318898709182311521092107550696475094459
theorem dTier48Bracket :
    ((((dTier48 - 2) ^ 3) * mb) : Q) < (((degree48 ^ 3) * nb) : Q) ∧
    (((degree48 ^ 3) * nb) : Q) ≤ (((dTier48 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier48 / 2))) + 1) : Q) = (dTier48 : Q) := by decide +kernel

def sqTier48 : Q := 4471553289341754220534527749490131136300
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

def dTier49 : Q := 19994788819422702361147207081325279779990425661133729758417487289499535576498971
theorem dTier49Bracket :
    ((((dTier49 - 2) ^ 3) * mb) : Q) < (((degree49 ^ 3) * nb) : Q) ∧
    (((degree49 ^ 3) * nb) : Q) ≤ (((dTier49 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier49 / 2))) + 1) : Q) = (dTier49 : Q) := by decide +kernel

def sqTier49 : Q := 4471553289341714013287971643632569903491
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

def dTier50 : Q := 19994788819422514985918117522460123786400194551416146630776887002505267677520111
theorem dTier50Bracket :
    ((((dTier50 - 2) ^ 3) * mb) : Q) < (((degree50 ^ 3) * nb) : Q) ∧
    (((degree50 ^ 3) * nb) : Q) ≤ (((dTier50 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier50 / 2))) + 1) : Q) = (dTier50 : Q) := by decide +kernel

def sqTier50 : Q := 4471553289341693061370711014942713266005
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

def dTier51 : Q := 19994788819422417345054025588637352683028144440186172025800700217294136631858115
theorem dTier51Bracket :
    ((((dTier51 - 2) ^ 3) * mb) : Q) < (((degree51 ^ 3) * nb) : Q) ∧
    (((degree51 ^ 3) * nb) : Q) ≤ (((dTier51 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier51 / 2))) + 1) : Q) = (dTier51 : Q) := by decide +kernel

def sqTier51 : Q := 4471553289341682143367751655295208971683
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

def dTier52 : Q := 19994788819422366464591397837011278427769411824983694140076989921592176161203853
theorem dTier52Bracket :
    ((((dTier52 - 2) ^ 3) * mb) : Q) < (((degree52 ^ 3) * nb) : Q) ∧
    (((degree52 ^ 3) * nb) : Q) ≤ (((dTier52 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier52 / 2))) + 1) : Q) = (dTier52 : Q) := by decide +kernel

def sqTier52 : Q := 4471553289341676454017839508496247022111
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

def dTier53 : Q := 19994788819422339950882190469732312593424859591257847744926956017114606454222601
theorem dTier53Bracket :
    ((((dTier53 - 2) ^ 3) * mb) : Q) < (((degree53 ^ 3) * nb) : Q) ∧
    (((degree53 ^ 3) * nb) : Q) ≤ (((dTier53 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier53 / 2))) + 1) : Q) = (dTier53 : Q) := by decide +kernel

def sqTier53 : Q := 4471553289341673489308767320433009856612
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

def dTier54 : Q := 19994788819422326134640365382071690244294541610280924163199383609583800385452611
theorem dTier54Bracket :
    ((((dTier54 - 2) ^ 3) * mb) : Q) < (((degree54 ^ 3) * nb) : Q) ∧
    (((degree54 ^ 3) * nb) : Q) ≤ (((dTier54 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier54 / 2))) + 1) : Q) = (dTier54 : Q) := by decide +kernel

def sqTier54 : Q := 4471553289341671944404689131334023252394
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

def dTier55 : Q := 19994788819422318935023868266858686891613205756628840389035163397137340674120563
theorem dTier55Bracket :
    ((((dTier55 - 2) ^ 3) * mb) : Q) < (((degree55 ^ 3) * nb) : Q) ∧
    (((degree55 ^ 3) * nb) : Q) ≤ (((dTier55 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier55 / 2))) + 1) : Q) = (dTier55 : Q) := by decide +kernel

def sqTier55 : Q := 4471553289341671139358206259698267468079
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

def dTier56 : Q := 19994788819422315183317843569614654960428967007950809636041360390463763742980653
theorem dTier56Bracket :
    ((((dTier56 - 2) ^ 3) * mb) : Q) < (((degree56 ^ 3) * nb) : Q) ∧
    (((degree56 ^ 3) * nb) : Q) ≤ (((dTier56 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier56 / 2))) + 1) : Q) = (dTier56 : Q) := by decide +kernel

def sqTier56 : Q := 4471553289341670719850064241156781826039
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

def dTier57 : Q := 19994788819422313228311197847178444854039525306035760942855326870660290445513971
theorem dTier57Bracket :
    ((((dTier57 - 2) ^ 3) * mb) : Q) < (((degree57 ^ 3) * nb) : Q) ∧
    (((degree57 ^ 3) * nb) : Q) ≤ (((dTier57 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier57 / 2))) + 1) : Q) = (dTier57 : Q) := by decide +kernel

def sqTier57 : Q := 4471553289341670501245194834550176169112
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

def dTier58 : Q := 19994788819422312209561071632162375860818203330897947372065322444093801889671185
theorem dTier58Bracket :
    ((((dTier58 - 2) ^ 3) * mb) : Q) < (((degree58 ^ 3) * nb) : Q) ∧
    (((degree58 ^ 3) * nb) : Q) ≤ (((dTier58 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier58 / 2))) + 1) : Q) = (dTier58 : Q) := by decide +kernel

def sqTier58 : Q := 4471553289341670387330626417877820753330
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

def dTier59 : Q := 19994788819422311678692380568386894282961654301187243855378404351168279922432849
theorem dTier59Bracket :
    ((((dTier59 - 2) ^ 3) * mb) : Q) < (((degree59 ^ 3) * nb) : Q) ∧
    (((degree59 ^ 3) * nb) : Q) ≤ (((dTier59 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier59 / 2))) + 1) : Q) = (dTier59 : Q) := by decide +kernel

def sqTier59 : Q := 4471553289341670327969968419107415505872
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

def dTier60 : Q := 19994788819422311402057748488006502579906530823527054137805161095534320318891575
theorem dTier60Bracket :
    ((((dTier60 - 2) ^ 3) * mb) : Q) < (((degree60 ^ 3) * nb) : Q) ∧
    (((degree60 ^ 3) * nb) : Q) ≤ (((dTier60 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier60 / 2))) + 1) : Q) = (dTier60 : Q) := by decide +kernel

def sqTier60 : Q := 4471553289341670297037246143409315698433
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

def dTier61 : Q := 19994788819422311257903984313488871196589338242307246166326501365116076655213605
theorem dTier61Bracket :
    ((((dTier61 - 2) ^ 3) * mb) : Q) < (((degree61 ^ 3) * nb) : Q) ∧
    (((degree61 ^ 3) * nb) : Q) ≤ (((dTier61 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier61 / 2))) + 1) : Q) = (dTier61 : Q) := by decide +kernel

def sqTier61 : Q := 4471553289341670280918265238259369529969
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

def dTier62 : Q := 19994788819422311182785742779185233219959610870918085248549553701207726216979261
theorem dTier62Bracket :
    ((((dTier62 - 2) ^ 3) * mb) : Q) < (((degree62 ^ 3) * nb) : Q) ∧
    (((degree62 ^ 3) * nb) : Q) ≤ (((dTier62 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier62 / 2))) + 1) : Q) = (dTier62 : Q) := by decide +kernel

def sqTier62 : Q := 4471553289341670272518696154138825597204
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

def dTier63 : Q := 19994788819422311143641772355409304632525602417922222874780401864705575708995189
theorem dTier63Bracket :
    ((((dTier63 - 2) ^ 3) * mb) : Q) < (((degree63 ^ 3) * nb) : Q) ∧
    (((degree63 ^ 3) * nb) : Q) ≤ (((dTier63 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier63 / 2))) + 1) : Q) = (dTier63 : Q) := by decide +kernel

def sqTier63 : Q := 4471553289341670268141696944817209081267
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

def dTier64 : Q := 19994788819422311123243926516452691700781224320329237069802314861434891964261819
theorem dTier64Bracket :
    ((((dTier64 - 2) ^ 3) * mb) : Q) < (((degree64 ^ 3) * nb) : Q) ∧
    (((degree64 ^ 3) * nb) : Q) ≤ (((dTier64 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier64 / 2))) + 1) : Q) = (dTier64 : Q) := by decide +kernel

def sqTier64 : Q := 4471553289341670265860851283469884518549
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
end Rounded13
