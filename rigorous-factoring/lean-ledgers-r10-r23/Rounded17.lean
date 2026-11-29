import Round17

open Ledger
open Round17
namespace Rounded17
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 22183428301633264636484573428600256484187673297873438021984000243803206212855943
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4709928693901136401416059253133492334070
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

def tupleBits : Q := (2 ^ 74)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((75 + 3) : Q) ∧
    ((1 / (2 ^ 132)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 67)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 132) - 67) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 132) - 1) : Q) > (69 : Q) ∧
    ((((tupleBits / 4) - 67) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def yBits : Q := (1 + (up (v * eb)))
def ell : Q := 4641543891837377989062595860389527344973587
theorem splitRace :
    ((2 ^ 275) : Q) ≤ (yBits : Q) ∧
    (yBits : Q) < ((2 ^ 276) : Q) ∧
    (yBits : Q) < (nb : Q) ∧
    (((ell - 1) ^ 2) : Q) < ((yBits * 276) : Q) ∧
    ((yBits * 276) : Q) ≤ ((ell ^ 2) : Q) ∧
    (ell : Q) ≥ (1200 : Q) ∧
    ((ell + (up ((101 * ell) / 100))) : Q) < ((xi * scaleOld) : Q) := by decide +kernel

def dTier1 : Q := 28986841474133405173450588264566025696403439322255835864840927185692899480553383
theorem dTier1Bracket :
    ((((dTier1 - 2) ^ 3) * mb) : Q) < (((degree1 ^ 3) * nb) : Q) ∧
    (((degree1 ^ 3) * nb) : Q) ≤ (((dTier1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier1 / 2))) + 1) : Q) = (dTier1 : Q) := by decide +kernel

def sqTier1 : Q := 5383942930059103549361647397237444436093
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

def dTier2 : Q := 28986841474133401921228377230033186336977915965007945219091715323035829192856761
theorem dTier2Bracket :
    ((((dTier2 - 2) ^ 3) * mb) : Q) < (((degree2 ^ 3) * nb) : Q) ∧
    (((degree2 ^ 3) * nb) : Q) ≤ (((dTier2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier2 / 2))) + 1) : Q) = (dTier2 : Q) := by decide +kernel

def sqTier2 : Q := 5383942930059103247331866130700981872785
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

def dTier3 : Q := 28986841474133398061890089637707421284257269740474786440961754769483973403754983
theorem dTier3Bracket :
    ((((dTier3 - 2) ^ 3) * mb) : Q) < (((degree3 ^ 3) * nb) : Q) ∧
    (((degree3 ^ 3) * nb) : Q) ≤ (((dTier3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier3 / 2))) + 1) : Q) = (dTier3 : Q) := by decide +kernel

def sqTier3 : Q := 5383942930059102888919979365961512324625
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

def dTier4 : Q := 28986841474133393482100932691356321028783360906860126387286663635432459786857165
theorem dTier4Bracket :
    ((((dTier4 - 2) ^ 3) * mb) : Q) < (((degree4 ^ 3) * nb) : Q) ∧
    (((degree4 ^ 3) * nb) : Q) ≤ (((dTier4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier4 / 2))) + 1) : Q) = (dTier4 : Q) := by decide +kernel

def sqTier4 : Q := 5383942930059102463600727616753605307619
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

def dTier5 : Q := 28986841474133388047369079949722028883231053984800370631668558837108512010655503
theorem dTier5Bracket :
    ((((dTier5 - 2) ^ 3) * mb) : Q) < (((degree5 ^ 3) * nb) : Q) ∧
    (((degree5 ^ 3) * nb) : Q) ≤ (((dTier5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier5 / 2))) + 1) : Q) = (dTier5 : Q) := by decide +kernel

def sqTier5 : Q := 5383942930059101958884024324917769882583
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

def dTier6 : Q := 28986841474133381598096133310760276735461678456007741553810117041031695720873943
theorem dTier6Bracket :
    ((((dTier6 - 2) ^ 3) * mb) : Q) < (((degree6 ^ 3) * nb) : Q) ∧
    (((degree6 ^ 3) * nb) : Q) ≤ (((dTier6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier6 / 2))) + 1) : Q) = (dTier6 : Q) := by decide +kernel

def sqTier6 : Q := 5383942930059101359948167238467789062249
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

def dTier7 : Q := 28986841474133373944890295884420525641815734685212777023929576684746574922003713
theorem dTier7Bracket :
    ((((dTier7 - 2) ^ 3) * mb) : Q) < (((degree7 ^ 3) * nb) : Q) ∧
    (((degree7 ^ 3) * nb) : Q) ≤ (((dTier7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier7 / 2))) + 1) : Q) = (dTier7 : Q) := by decide +kernel

def sqTier7 : Q := 5383942930059100649204578678333438703022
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

def dTier8 : Q := 28986841474133364863004620609795141401461068813423948200860671519452679273824271
theorem dTier8Bracket :
    ((((dTier8 - 2) ^ 3) * mb) : Q) < (((degree8 ^ 3) * nb) : Q) ∧
    (((degree8 ^ 3) * nb) : Q) ≤ (((dTier8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier8 / 2))) + 1) : Q) = (dTier8 : Q) := by decide +kernel

def sqTier8 : Q := 5383942930059099805781292691261100986860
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

def dTier9 : Q := 28986841474133354085737006114876182674286574280588104702018080784169402815039715
theorem dTier9Bracket :
    ((((dTier9 - 2) ^ 3) * mb) : Q) < (((degree9 ^ 3) * nb) : Q) ∧
    (((degree9 ^ 3) * nb) : Q) ≤ (((dTier9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier9 / 2))) + 1) : Q) = (dTier9 : Q) := by decide +kernel

def sqTier9 : Q := 5383942930059098804910020976590700038753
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

def dTier10 : Q := 28986841474133341296598121592566424906591449639375997506238104714461875253086707
theorem dTier10Bracket :
    ((((dTier10 - 2) ^ 3) * mb) : Q) < (((degree10 ^ 3) * nb) : Q) ∧
    (((degree10 ^ 3) * nb) : Q) ≤ (((dTier10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier10 / 2))) + 1) : Q) = (dTier10 : Q) := by decide +kernel

def sqTier10 : Q := 5383942930059097617198797932299762439107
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

def dTier11 : Q := 28986841474133326120017261002522954657263277208450677080942085349492548629911661
theorem dTier11Bracket :
    ((((dTier11 - 2) ^ 3) * mb) : Q) < (((degree11 ^ 3) * nb) : Q) ∧
    (((degree11 ^ 3) * nb) : Q) ≤ (((dTier11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier11 / 2))) + 1) : Q) = (dTier11 : Q) := by decide +kernel

def sqTier11 : Q := 5383942930059096207768845038700131258315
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

def dTier12 : Q := 28986841474133308110313191186207032533544245866685869784947008976119831681749027
theorem dTier12Bracket :
    ((((dTier12 - 2) ^ 3) * mb) : Q) < (((degree12 ^ 3) * nb) : Q) ∧
    (((degree12 ^ 3) * nb) : Q) ≤ (((dTier12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier12 / 2))) + 1) : Q) = (dTier12 : Q) := by decide +kernel

def sqTier12 : Q := 5383942930059094535230307411719996304797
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

def dTier13 : Q := 28986841474133286738606107635136824638466753645935567039362744615710435247985383
theorem dTier13Bracket :
    ((((dTier13 - 2) ^ 3) * mb) : Q) < (((degree13 ^ 3) * nb) : Q) ∧
    (((degree13 ^ 3) * nb) : Q) ≤ (((dTier13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier13 / 2))) + 1) : Q) = (dTier13 : Q) := by decide +kernel

def sqTier13 : Q := 5383942930059092550466783616669591561758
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

def dTier14 : Q := 28986841474133261377286349438528647069438217170146327675506363400055105161346363
theorem dTier14Bracket :
    ((((dTier14 - 2) ^ 3) * mb) : Q) < (((degree14 ^ 3) * nb) : Q) ∧
    (((degree14 ^ 3) * nb) : Q) ≤ (((dTier14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier14 / 2))) + 1) : Q) = (dTier14 : Q) := by decide +kernel

def sqTier14 : Q := 5383942930059090195192954783731400508438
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

def dTier15 : Q := 28986841474133231281583775799280047688612130684084164082077391097474170247487741
theorem dTier15Bracket :
    ((((dTier15 - 2) ^ 3) * mb) : Q) < (((degree15 ^ 3) * nb) : Q) ∧
    (((degree15 ^ 3) * nb) : Q) ≤ (((dTier15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier15 / 2))) + 1) : Q) = (dTier15 : Q) := by decide +kernel

def sqTier15 : Q := 5383942930059087400242955814393502164572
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

def dTier16 : Q := 28986841474133195567696563434437353608032402675603087725827160555885220738477235
theorem dTier16Bracket :
    ((((dTier16 - 2) ^ 3) * mb) : Q) < (((degree16 ^ 3) * nb) : Q) ∧
    (((degree16 ^ 3) * nb) : Q) ≤ (((dTier16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier16 / 2))) + 1) : Q) = (dTier16 : Q) := by decide +kernel

def sqTier16 : Q := 5383942930059084083539224338092090768841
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

def dTier17 : Q := 28986841474133153186837146824422301166257203342886687280355545538711005881484609
theorem dTier17Bracket :
    ((((dTier17 - 2) ^ 3) * mb) : Q) < (((degree17 ^ 3) * nb) : Q) ∧
    (((degree17 ^ 3) * nb) : Q) ≤ (((dTier17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier17 / 2))) + 1) : Q) = (dTier17 : Q) := by decide +kernel

def sqTier17 : Q := 5383942930059080147682179866695963750045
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

def dTier18 : Q := 28986841474133102894433124542664682938979236864374668155567718594452587886721221
theorem dTier18Bracket :
    ((((dTier18 - 2) ^ 3) * mb) : Q) < (((degree18 ^ 3) * nb) : Q) ∧
    (((degree18 ^ 3) * nb) : Q) ≤ (((dTier18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier18 / 2))) + 1) : Q) = (dTier18 : Q) := by decide +kernel

def sqTier18 : Q := 5383942930059075477089950750153222523388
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

def dTier19 : Q := 28986841474133043213578673792384560730833969589769467058902305859798679604842965
theorem dTier19Bracket :
    ((((dTier19 - 2) ^ 3) * mb) : Q) < (((degree19 ^ 3) * nb) : Q) ∧
    (((degree19 ^ 3) * nb) : Q) ≤ (((dTier19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier19 / 2))) + 1) : Q) = (dTier19 : Q) := by decide +kernel

def sqTier19 : Q := 5383942930059069934604153069580403391328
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

def dTier20 : Q := 28986841474132972391663173519535694599575866516315878548895479491313720755324699
theorem dTier20Bracket :
    ((((dTier20 - 2) ^ 3) * mb) : Q) < (((degree20 ^ 3) * nb) : Q) ∧
    (((degree20 ^ 3) * nb) : Q) ≤ (((dTier20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier20 / 2))) + 1) : Q) = (dTier20 : Q) := by decide +kernel

def sqTier20 : Q := 5383942930059063357462045482653454244153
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

def dTier21 : Q := 28986841474132888348903375788442852733658267342483798761000154566468279631089989
theorem dTier21Bracket :
    ((((dTier21 - 2) ^ 3) * mb) : Q) < (((degree21 ^ 3) * nb) : Q) ∧
    (((degree21 ^ 3) * nb) : Q) ≤ (((dTier21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier21 / 2))) + 1) : Q) = (dTier21 : Q) := by decide +kernel

def sqTier21 : Q := 5383942930059055552516776791889191789035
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

def dTier22 : Q := 28986841474132788617267701632438820878516628957250205539040510297212414647364597
theorem dTier22Bracket :
    ((((dTier22 - 2) ^ 3) * mb) : Q) < (((degree22 ^ 3) * nb) : Q) ∧
    (((degree22 ^ 3) * nb) : Q) ≤ (((dTier22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier22 / 2))) + 1) : Q) = (dTier22 : Q) := by decide +kernel

def sqTier22 : Q := 5383942930059046290565362211966211508110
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

def dTier23 : Q := 28986841474132670267999089072868378076119132490471776104077964648129261897344703
theorem dTier23Bracket :
    ((((dTier23 - 2) ^ 3) * mb) : Q) < (((degree23 ^ 3) * nb) : Q) ∧
    (((degree23 ^ 3) * nb) : Q) ≤ (((dTier23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier23 / 2))) + 1) : Q) = (dTier23 : Q) := by decide +kernel

def sqTier23 : Q := 5383942930059035299617821534585565537996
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

def dTier24 : Q := 28986841474132529825608001755869526732806259930823474523078567469335052228432661
theorem dTier24Bracket :
    ((((dTier24 - 2) ^ 3) * mb) : Q) < (((degree24 ^ 3) * nb) : Q) ∧
    (((degree24 ^ 3) * nb) : Q) ≤ (((dTier24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier24 / 2))) + 1) : Q) = (dTier24 : Q) := by decide +kernel

def sqTier24 : Q := 5383942930059022256909818147817811114568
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

def dTier25 : Q := 28986841474132363165809884258416067693535813652700678604587296117029853130991515
theorem dTier25Bracket :
    ((((dTier25 - 2) ^ 3) * mb) : Q) < (((degree25 ^ 3) * nb) : Q) ∧
    (((degree25 ^ 3) * nb) : Q) ≤ (((dTier25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier25 / 2))) + 1) : Q) = (dTier25 : Q) := by decide +kernel

def sqTier25 : Q := 5383942930059006779424239036129423356857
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

def dTier26 : Q := 28986841474132165394409856642832151148333464743447028972693334324254775779563571
theorem dTier26Bracket :
    ((((dTier26 - 2) ^ 3) * mb) : Q) < (((degree26 ^ 3) * nb) : Q) ∧
    (((degree26 ^ 3) * nb) : Q) ≤ (((dTier26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier26 / 2))) + 1) : Q) = (dTier26 : Q) := by decide +kernel

def sqTier26 : Q := 5383942930058988412643368882255775209947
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

def dTier27 : Q := 28986841474131930703577930236110818342275559115268947551390308998593684405224555
theorem dTier27Bracket :
    ((((dTier27 - 2) ^ 3) * mb) : Q) < (((degree27 ^ 3) * nb) : Q) ∧
    (((degree27 ^ 3) * nb) : Q) ≤ (((dTier27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier27 / 2))) + 1) : Q) = (dTier27 : Q) := by decide +kernel

def sqTier27 : Q := 5383942930058966617201350346981357002947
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

def dTier28 : Q := 28986841474131652201294068076292305458205562725201486957480485331096335638904711
theorem dTier28Bracket :
    ((((dTier28 - 2) ^ 3) * mb) : Q) < (((degree28 ^ 3) * nb) : Q) ∧
    (((degree28 ^ 3) * nb) : Q) ≤ (((dTier28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier28 / 2))) + 1) : Q) = (dTier28 : Q) := by decide +kernel

def sqTier28 : Q := 5383942930058940753044961609940653504188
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

def dTier29 : Q := 28986841474131321708954508944399750265803164153179262756065922658736096635594719
theorem dTier29Bracket :
    ((((dTier29 - 2) ^ 3) * mb) : Q) < (((degree29 ^ 3) * nb) : Q) ∧
    (((degree29 ^ 3) * nb) : Q) ≤ (((dTier29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier29 / 2))) + 1) : Q) = (dTier29 : Q) := by decide +kernel

def sqTier29 : Q := 5383942930058910060637570553627267741697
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

def dTier30 : Q := 28986841474130929521195785484113665987025984958865866578322327808518306348869987
theorem dTier30Bracket :
    ((((dTier30 - 2) ^ 3) * mb) : Q) < (((degree30 ^ 3) * nb) : Q) ∧
    (((degree30 ^ 3) * nb) : Q) ≤ (((dTier30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier30 / 2))) + 1) : Q) = (dTier30 : Q) := by decide +kernel

def sqTier30 : Q := 5383942930058873638654293775991536154040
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

def dTier31 : Q := 28986841474130464120883337377180447544831230182533386426389314759187121268041261
theorem dTier31Bracket :
    ((((dTier31 - 2) ^ 3) * mb) : Q) < (((degree31 ^ 3) * nb) : Q) ∧
    (((degree31 ^ 3) * nb) : Q) ≤ (((dTier31 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier31 / 2))) + 1) : Q) = (dTier31 : Q) := by decide +kernel

def sqTier31 : Q := 5383942930058830417513348006379745624551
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

def dTier32 : Q := 28986841474129911840894967025952550315192193691744489573593095142055492097901755
theorem dTier32Bracket :
    ((((dTier32 - 2) ^ 3) * mb) : Q) < (((degree32 ^ 3) * nb) : Q) ∧
    (((degree32 ^ 3) * nb) : Q) ≤ (((dTier32 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier32 / 2))) + 1) : Q) = (dTier32 : Q) := by decide +kernel

def sqTier32 : Q := 5383942930058779127966305545522198820233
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

def dTier33 : Q := 28986841474129256462766942347939562021982657797873664349684385452857200679310325
theorem dTier33Bracket :
    ((((dTier33 - 2) ^ 3) * mb) : Q) < (((degree33 ^ 3) * nb) : Q) ∧
    (((degree33 ^ 3) * nb) : Q) ≤ (((dTier33 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier33 / 2))) + 1) : Q) = (dTier33 : Q) := by decide +kernel

def sqTier33 : Q := 5383942930058718263824863250680199518544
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

def dTier34 : Q := 28986841474128478740416435821447004380814387368434140219776579346026090786702499
theorem dTier34Bracket :
    ((((dTier34 - 2) ^ 3) * mb) : Q) < (((degree34 ^ 3) * nb) : Q) ∧
    (((degree34 ^ 3) * nb) : Q) ≤ (((dTier34 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier34 / 2))) + 1) : Q) = (dTier34 : Q) := by decide +kernel

def sqTier34 : Q := 5383942930058646037729545218610408741787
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

def dTier35 : Q := 28986841474127555834953752178303138543256276623252787191859351558812616385100747
theorem dTier35Bracket :
    ((((dTier35 - 2) ^ 3) * mb) : Q) < (((degree35 ^ 3) * nb) : Q) ∧
    (((degree35 ^ 3) * nb) : Q) ≤ (((dTier35 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier35 / 2))) + 1) : Q) = (dTier35 : Q) := by decide +kernel

def sqTier35 : Q := 5383942930058560328661426103397626867089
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

def dTier36 : Q := 28986841474126460643986826131282961819454708120381254957440152473857933362546243
theorem dTier36Bracket :
    ((((dTier36 - 2) ^ 3) * mb) : Q) < (((degree36 ^ 3) * nb) : Q) ∧
    (((degree36 ^ 3) * nb) : Q) ≤ (((dTier36 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier36 / 2))) + 1) : Q) = (dTier36 : Q) := by decide +kernel

def sqTier36 : Q := 5383942930058458619655484416610535768669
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

def dTier37 : Q := 28986841474125161005722091485736078055346780246831829702988856143135302967585001
theorem dTier37Bracket :
    ((((dTier37 - 2) ^ 3) * mb) : Q) < (((degree37 ^ 3) * nb) : Q) ∧
    (((degree37 ^ 3) * nb) : Q) ≤ (((dTier37 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier37 / 2))) + 1) : Q) = (dTier37 : Q) := by decide +kernel

def sqTier37 : Q := 5383942930058337923886452504834843831602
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

def dTier38 : Q := 28986841474123618754489045712240570535420607237797699680837482929473405714704699
theorem dTier38Bracket :
    ((((dTier38 - 2) ^ 3) * mb) : Q) < (((degree38 ^ 3) * nb) : Q) ∧
    (((degree38 ^ 3) * nb) : Q) ≤ (((dTier38 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier38 / 2))) + 1) : Q) = (dTier38 : Q) := by decide +kernel

def sqTier38 : Q := 5383942930058194696956572224427971718758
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

def dTier39 : Q := 28986841474121788599952685913566924508978651280224617746759646447650039145200897
theorem dTier39Bracket :
    ((((dTier39 - 2) ^ 3) * mb) : Q) < (((degree39 ^ 3) * nb) : Q) ∧
    (((degree39 ^ 3) * nb) : Q) ≤ (((dTier39 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier39 / 2))) + 1) : Q) = (dTier39 : Q) := by decide +kernel

def sqTier39 : Q := 5383942930058024732809465259687412276750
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

def dTier40 : Q := 28986841474119616797100343241156529735358747748902697396179381972913804320384049
theorem dTier40Bracket :
    ((((dTier40 - 2) ^ 3) * mb) : Q) < (((degree40 ^ 3) * nb) : Q) ∧
    (((degree40 ^ 3) * nb) : Q) ≤ (((dTier40 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier40 / 2))) + 1) : Q) = (dTier40 : Q) := by decide +kernel

def sqTier40 : Q := 5383942930057823040213485299441779130940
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

def dTier41 : Q := 28986841474117039567945244401045340439333047456859510029229938702985361009974789
theorem dTier41Bracket :
    ((((dTier41 - 2) ^ 3) * mb) : Q) < (((degree41 ^ 3) * nb) : Q) ∧
    (((degree41 ^ 3) * nb) : Q) ≤ (((dTier41 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier41 / 2))) + 1) : Q) = (dTier41 : Q) := by decide +kernel

def sqTier41 : Q := 5383942930057583696187315317528704507153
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

def dTier42 : Q := 28986841474113981228597948075518663259314844842799196531722390559465959439832669
theorem dTier42Bracket :
    ((((dTier42 - 2) ^ 3) * mb) : Q) < (((degree42 ^ 3) * nb) : Q) ∧
    (((degree42 ^ 3) * nb) : Q) ≤ (((dTier42 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier42 / 2))) + 1) : Q) = (dTier42 : Q) := by decide +kernel

def sqTier42 : Q := 5383942930057299672063450422114716239995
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

def dTier43 : Q := 28986841474110351966704525292016584407099209795474466021425432076992987387078365
theorem dTier43Bracket :
    ((((dTier43 - 2) ^ 3) * mb) : Q) < (((degree43 ^ 3) * nb) : Q) ∧
    (((degree43 ^ 3) * nb) : Q) ≤ (((dTier43 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier43 / 2))) + 1) : Q) = (dTier43 : Q) := by decide +kernel

def sqTier43 : Q := 5383942930056962627081680502799510340097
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

def dTier44 : Q := 28986841474106045203982889892527175615156015817875856045205370105591338723080505
theorem dTier44Bracket :
    ((((dTier44 - 2) ^ 3) * mb) : Q) < (((degree44 ^ 3) * nb) : Q) ∧
    (((degree44 ^ 3) * nb) : Q) ≤ (((dTier44 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier44 / 2))) + 1) : Q) = (dTier44 : Q) := by decide +kernel

def sqTier44 : Q := 5383942930056562663451160556565417230463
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

def dTier45 : Q := 28986841474100934466404520084896837337064166573385792786507021083481206866829033
theorem dTier45Bracket :
    ((((dTier45 - 2) ^ 3) * mb) : Q) < (((degree45 ^ 3) * nb) : Q) ∧
    (((degree45 ^ 3) * nb) : Q) ≤ (((dTier45 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier45 / 2))) + 1) : Q) = (dTier45 : Q) := by decide +kernel

def sqTier45 : Q := 5383942930056088035688128497412349480559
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

def dTier46 : Q := 28986841474094869670110139774452911706982753864930316567829725511314149813683323
theorem dTier46Bracket :
    ((((dTier46 - 2) ^ 3) * mb) : Q) < (((degree46 ^ 3) * nb) : Q) ∧
    (((degree46 ^ 3) * nb) : Q) ≤ (((dTier46 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier46 / 2))) + 1) : Q) = (dTier46 : Q) := by decide +kernel

def sqTier46 : Q := 5383942930055524805693571567112209604111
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

def dTier47 : Q := 28986841474087672713990150124551293999486102113808244980936350677946659310555845
theorem dTier47Bracket :
    ((((dTier47 - 2) ^ 3) * mb) : Q) < (((degree47 ^ 3) * nb) : Q) ∧
    (((degree47 ^ 3) * nb) : Q) ≤ (((dTier47 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier47 / 2))) + 1) : Q) = (dTier47 : Q) := by decide +kernel

def sqTier47 : Q := 5383942930054856433441721204895957915635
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

def dTier48 : Q := 28986841474079132249499855753018090394550363758665327450085645961815269186907167
theorem dTier48Bracket :
    ((((dTier48 - 2) ^ 3) * mb) : Q) < (((degree48 ^ 3) * nb) : Q) ∧
    (((degree48 ^ 3) * nb) : Q) ≤ (((dTier48 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier48 / 2))) + 1) : Q) = (dTier48 : Q) := by decide +kernel

def sqTier48 : Q := 5383942930054063291259379388848415403497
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

def dTier49 : Q := 28986841474068997474117894745537881393440975618855462810815329774964003920094833
theorem dTier49Bracket :
    ((((dTier49 - 2) ^ 3) * mb) : Q) < (((degree49 ^ 3) * nb) : Q) ∧
    (((degree49 ^ 3) * nb) : Q) ≤ (((dTier49 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier49 / 2))) + 1) : Q) = (dTier49 : Q) := by decide +kernel

def sqTier49 : Q := 5383942930053122087432218824556218419299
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

def dTier50 : Q := 28986841474056970766184217512611360632565601953168342092941624005317861556307985
theorem dTier50Bracket :
    ((((dTier50 - 2) ^ 3) * mb) : Q) < (((degree50 ^ 3) * nb) : Q) ∧
    (((degree50 ^ 3) * nb) : Q) ≤ (((dTier50 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier50 / 2))) + 1) : Q) = (dTier50 : Q) := by decide +kernel

def sqTier50 : Q := 5383942930052005182211460864578157163622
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

def dTier51 : Q := 28986841474042698944829471722635430525587416393897277644507427487830766179158219
theorem dTier51Bracket :
    ((((dTier51 - 2) ^ 3) * mb) : Q) < (((degree51 ^ 3) * nb) : Q) ∧
    (((degree51 ^ 3) * nb) : Q) ≤ (((dTier51 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier51 / 2))) + 1) : Q) = (dTier51 : Q) := by decide +kernel

def sqTier51 : Q := 5383942930050679776134523707045162260560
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

def dTier52 : Q := 28986841474025762898331563098385932129678823735209188544565832999017958381754765
theorem dTier52Bracket :
    ((((dTier52 - 2) ^ 3) * mb) : Q) < (((degree52 ^ 3) * nb) : Q) ∧
    (((degree52 ^ 3) * nb) : Q) ≤ (((dTier52 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier52 / 2))) + 1) : Q) = (dTier52 : Q) := by decide +kernel

def sqTier52 : Q := 5383942930049106946823557025163303548638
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

def dTier53 : Q := 28986841474005665276321775273983558647395188280111548084503172016497687531089161
theorem dTier53Bracket :
    ((((dTier53 - 2) ^ 3) * mb) : Q) < (((degree53 ^ 3) * nb) : Q) ∧
    (((degree53 ^ 3) * nb) : Q) ≤ (((dTier53 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier53 / 2))) + 1) : Q) = (dTier53 : Q) := by decide +kernel

def sqTier53 : Q := 5383942930047240505976123302683176705396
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

def dTier54 : Q := 28986841473981815884405103498119814860575457722876380657175063258577137932963121
theorem dTier54Bracket :
    ((((dTier54 - 2) ^ 3) * mb) : Q) < (((degree54 ^ 3) * nb) : Q) ∧
    (((degree54 ^ 3) * nb) : Q) ≤ (((dTier54 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier54 / 2))) + 1) : Q) = (dTier54 : Q) := by decide +kernel

def sqTier54 : Q := 5383942930045025642981980511965964885296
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

def dTier55 : Q := 28986841473953514352287681133171255163902814457397916313458413343792865476515045
theorem dTier55Bracket :
    ((((dTier55 - 2) ^ 3) * mb) : Q) < (((degree55 ^ 3) * nb) : Q) ∧
    (((degree55 ^ 3) * nb) : Q) ≤ (((dTier55 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier55 / 2))) + 1) : Q) = (dTier55 : Q) := by decide +kernel

def sqTier55 : Q := 5383942930042397315333901914226246529838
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

def dTier56 : Q := 28986841473919929566436952899383553740473188609773718145160604835072889909134087
theorem dTier56Bracket :
    ((((dTier56 - 2) ^ 3) * mb) : Q) < (((degree56 ^ 3) * nb) : Q) ∧
    (((degree56 ^ 3) * nb) : Q) ≤ (((dTier56 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier56 / 2))) + 1) : Q) = (dTier56 : Q) := by decide +kernel

def sqTier56 : Q := 5383942930039278338564726401316362808030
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

def dTier57 : Q := 28986841473880075263286290184859770456380339163466459273778501594268936626211329
theorem dTier57Bracket :
    ((((dTier57 - 2) ^ 3) * mb) : Q) < (((degree57 ^ 3) * nb) : Q) ∧
    (((degree57 ^ 3) * nb) : Q) ≤ (((dTier57 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier57 / 2))) + 1) : Q) = (dTier57 : Q) := by decide +kernel

def sqTier57 : Q := 5383942930035577119619006107612974399330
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

def dTier58 : Q := 28986841473832781066244835590541827104418100665470016188322097311498151482625711
theorem dTier58Bracket :
    ((((dTier58 - 2) ^ 3) * mb) : Q) < (((degree58 ^ 3) * nb) : Q) ∧
    (((degree58 ^ 3) * nb) : Q) ≤ (((dTier58 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier58 / 2))) + 1) : Q) = (dTier58 : Q) := by decide +kernel

def sqTier58 : Q := 5383942930031184967096583162367307274739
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

def dTier59 : Q := 28986841473776658115974420347526303780179396132519369015115231650868853705688919
theorem dTier59Bracket :
    ((((dTier59 - 2) ^ 3) * mb) : Q) < (((degree59 ^ 3) * nb) : Q) ∧
    (((degree59 ^ 3) * nb) : Q) ≤ (((dTier59 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier59 / 2))) + 1) : Q) = (dTier59 : Q) := by decide +kernel

def sqTier59 : Q := 5383942930025972899379688052899189663228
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

def dTier60 : Q := 28986841473710058284619228922433765963780078076974875765518466000594835745455805
theorem dTier60Bracket :
    ((((dTier60 - 2) ^ 3) * mb) : Q) < (((degree60 ^ 3) * nb) : Q) ∧
    (((degree60 ^ 3) * nb) : Q) ≤ (((dTier60 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier60 / 2))) + 1) : Q) = (dTier60 : Q) := by decide +kernel

def sqTier60 : Q := 5383942930019787856909809161289965872800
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

def dTier61 : Q := 28986841473631025776257808971658668934391187182365065647125796515529592807844455
theorem dTier61Bracket :
    ((((dTier61 - 2) ^ 3) * mb) : Q) < (((degree61 ^ 3) * nb) : Q) ∧
    (((degree61 ^ 3) * nb) : Q) ≤ (((dTier61 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier61 / 2))) + 1) : Q) = (dTier61 : Q) := by decide +kernel

def sqTier61 : Q := 5383942930012448207382619304045225850550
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

def dTier62 : Q := 28986841473537239692257944104206157378784997496865270868731813119837125155747681
theorem dTier62Bracket :
    ((((dTier62 - 2) ^ 3) * mb) : Q) < (((degree62 ^ 3) * nb) : Q) ∧
    (((degree62 ^ 3) * nb) : Q) ≤ (((dTier62 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier62 / 2))) + 1) : Q) = (dTier62 : Q) := by decide +kernel

def sqTier62 : Q := 5383942930003738411864808727502882950889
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

def dTier63 : Q := 28986841473425945874886820267773015308218632807509816888517543873757882614513847
theorem dTier63Bracket :
    ((((dTier63 - 2) ^ 3) * mb) : Q) < (((degree63 ^ 3) * nb) : Q) ∧
    (((degree63 ^ 3) * nb) : Q) ≤ (((dTier63 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier63 / 2))) + 1) : Q) = (dTier63 : Q) := by decide +kernel

def sqTier63 : Q := 5383942929993402695195988708533945982758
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

def dTier64 : Q := 28986841473293876027670099261473485868081393537335907370474976186163297236384345
theorem dTier64Bracket :
    ((((dTier64 - 2) ^ 3) * mb) : Q) < (((degree64 ^ 3) * nb) : Q) ∧
    (((degree64 ^ 3) * nb) : Q) ≤ (((dTier64 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier64 / 2))) + 1) : Q) = (dTier64 : Q) := by decide +kernel

def sqTier64 : Q := 5383942929981137534798288014995731025749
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

def dTier65 : Q := 28986841473137151737357702174239902255493107683911041878848709994165134426112373
theorem dTier65Bracket :
    ((((dTier65 - 2) ^ 3) * mb) : Q) < (((degree65 ^ 3) * nb) : Q) ∧
    (((degree65 ^ 3) * nb) : Q) ≤ (((dTier65 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier65 / 2))) + 1) : Q) = (dTier65 : Q) := by decide +kernel

def sqTier65 : Q := 5383942929966582747317177214345308321166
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

def dTier66 : Q := 28986841472951170578968971553576978375777637037089424628178852681926419375131583
theorem dTier66Bracket :
    ((((dTier66 - 2) ^ 3) * mb) : Q) < (((degree66 ^ 3) * nb) : Q) ∧
    (((degree66 ^ 3) * nb) : Q) ≤ (((dTier66 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier66 / 2))) + 1) : Q) = (dTier66 : Q) := by decide +kernel

def sqTier66 : Q := 5383942929949310911340436716875436986545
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

def dTier67 : Q := 28986841472730470959234809285785679824980555959381356767557392488996848556547911
theorem dTier67Bracket :
    ((((dTier67 - 2) ^ 3) * mb) : Q) < (((degree67 ^ 3) * nb) : Q) ∧
    (((degree67 ^ 3) * nb) : Q) ≤ (((dTier67 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier67 / 2))) + 1) : Q) = (dTier67 : Q) := by decide +kernel

def sqTier67 : Q := 5383942929928814815578825419988673913084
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

def dTier68 : Q := 28986841472468571729378110213210538450351542717661312418837856333028662062274575
theorem dTier68Bracket :
    ((((dTier68 - 2) ^ 3) * mb) : Q) < (((degree68 ^ 3) * nb) : Q) ∧
    (((degree68 ^ 3) * nb) : Q) ≤ (((dTier68 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier68 / 2))) + 1) : Q) = (dTier68 : Q) := by decide +kernel

def sqTier68 : Q := 5383942929904492563906968135605913070541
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

def dTier69 : Q := 28986841472157781857240661842957485996217232697910757994329260759961923998082031
theorem dTier69Bracket :
    ((((dTier69 - 2) ^ 3) * mb) : Q) < (((degree69 ^ 3) * nb) : Q) ∧
    (((degree69 ^ 3) * nb) : Q) ≤ (((dTier69 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier69 / 2))) + 1) : Q) = (dTier69 : Q) := by decide +kernel

def sqTier69 : Q := 5383942929875629899853451262451162668054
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

def dTier70 : Q := 28986841471788974569516138445638594939278791743676848918451194294842510485792991
theorem dTier70Bracket :
    ((((dTier70 - 2) ^ 3) * mb) : Q) < (((degree70 ^ 3) * nb) : Q) ∧
    (((degree70 ^ 3) * nb) : Q) ≤ (((dTier70 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier70 / 2))) + 1) : Q) = (dTier70 : Q) := by decide +kernel

def sqTier70 : Q := 5383942929841379231474411068602369683281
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

def dTier71 : Q := 28986841471351319331464543222933964079178819529348639164072724243775859993310075
theorem dTier71Bracket :
    ((((dTier71 - 2) ^ 3) * mb) : Q) < (((degree71 ^ 3) * nb) : Q) ∧
    (((degree71 ^ 3) * nb) : Q) ≤ (((dTier71 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier71 / 2))) + 1) : Q) = (dTier71 : Q) := by decide +kernel

def sqTier71 : Q := 5383942929800734740647114974094737622514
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

def dTier72 : Q := 28986841470831963793323035171968761823346123811167051394151022058936968684374591
theorem dTier72Bracket :
    ((((dTier72 - 2) ^ 3) * mb) : Q) < (((degree72 ^ 3) * nb) : Q) ∧
    (((degree72 ^ 3) * nb) : Q) ≤ (((dTier72 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier72 / 2))) + 1) : Q) = (dTier72 : Q) := by decide +kernel

def sqTier72 : Q := 5383942929752502845833637052561431348165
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

def dTier73 : Q := 28986841470215656363331241364289726883628668907130579948338132104611189930274929
theorem dTier73Bracket :
    ((((dTier73 - 2) ^ 3) * mb) : Q) < (((degree73 ^ 3) * nb) : Q) ∧
    (((degree73 ^ 3) * nb) : Q) ≤ (((dTier73 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier73 / 2))) + 1) : Q) = (dTier73 : Q) := by decide +kernel

def sqTier73 : Q := 5383942929695267150912981469416972002816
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

def dTier74 : Q := 28986841469484298323707989373716747813003847313310266962342995338004540585657467
theorem dTier74Bracket :
    ((((dTier74 - 2) ^ 3) * mb) : Q) < (((degree74 ^ 3) * nb) : Q) ∧
    (((degree74 ^ 3) * nb) : Q) ≤ (((dTier74 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier74 / 2))) + 1) : Q) = (dTier74 : Q) := by decide +kernel

def sqTier74 : Q := 5383942929627346850755819490463575766426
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

def dTier75 : Q := 28986841468616412336848256639337377214432539304476532782140171919367132817705729
theorem dTier75Bracket :
    ((((dTier75 - 2) ^ 3) * mb) : Q) < (((degree75 ^ 3) * nb) : Q) ∧
    (((degree75 ^ 3) * nb) : Q) ≤ (((dTier75 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier75 / 2))) + 1) : Q) = (dTier75 : Q) := by decide +kernel

def sqTier75 : Q := 5383942929546747372064252053151565970845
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

def dTier76 : Q := 28986841467586511733693017734130244386386384856096028643737514305686739785123711
theorem dTier76Bracket :
    ((((dTier76 - 2) ^ 3) * mb) : Q) < (((degree76 ^ 3) * nb) : Q) ∧
    (((degree76 ^ 3) * nb) : Q) ≤ (((dTier76 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier76 / 2))) + 1) : Q) = (dTier76 : Q) := by decide +kernel

def sqTier76 : Q := 5383942929451101799976892446382379929611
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

def dTier77 : Q := 28986841466364352062556880206581638349186699124779647810855131433346628370177359
theorem dTier77Bracket :
    ((((dTier77 - 2) ^ 3) * mb) : Q) < (((degree77 ^ 3) * nb) : Q) ∧
    (((degree77 ^ 3) * nb) : Q) ≤ (((dTier77 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier77 / 2))) + 1) : Q) = (dTier77 : Q) := by decide +kernel

def sqTier77 : Q := 5383942929337601370350902685183239522648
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

def dTier78 : Q := 28986841464914042919115128725907987871211606998691264332917003478334440036624101
theorem dTier78Bracket :
    ((((dTier78 - 2) ^ 3) * mb) : Q) < (((degree78 ^ 3) * nb) : Q) ∧
    (((degree78 ^ 3) * nb) : Q) ≤ (((dTier78 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier78 / 2))) + 1) : Q) = (dTier78 : Q) := by decide +kernel

def sqTier78 : Q := 5383942929202912986531209480973026587498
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

def dTier79 : Q := 28986841463192993975216438854376521280311824793157896915287004044069043606370789
theorem dTier79Bracket :
    ((((dTier79 - 2) ^ 3) * mb) : Q) < (((degree79 ^ 3) * nb) : Q) ∧
    (((degree79 ^ 3) * nb) : Q) ≤ (((dTier79 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier79 / 2))) + 1) : Q) = (dTier79 : Q) := by decide +kernel

def sqTier79 : Q := 5383942929043081338373394081408591989452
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

def dTier80 : Q := 28986841461150664255208917155119661548538702190453025608278549987007996000264459
theorem dTier80Bracket :
    ((((dTier80 - 2) ^ 3) * mb) : Q) < (((degree80 ^ 3) * nb) : Q) ∧
    (((degree80 ^ 3) * nb) : Q) ≤ (((dTier80 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier80 / 2))) + 1) : Q) = (dTier80 : Q) := by decide +kernel

def sqTier80 : Q := 5383942928853412749110831941082451400429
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

def dTier81 : Q := 28986841458727077930561189731193545497427028788561379555593407688863688104118491
theorem dTier81Bracket :
    ((((dTier81 - 2) ^ 3) * mb) : Q) < (((degree81 ^ 3) * nb) : Q) ∧
    (((degree81 ^ 3) * nb) : Q) ≤ (((dTier81 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier81 / 2))) + 1) : Q) = (dTier81 : Q) := by decide +kernel

def sqTier81 : Q := 5383942928628337339069800585330817231531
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

def dTier82 : Q := 28986841455851063047051085418252448586346594572397774506562891130793188316551505
theorem dTier82Bracket :
    ((((dTier82 - 2) ^ 3) * mb) : Q) < (((degree82 ^ 3) * nb) : Q) ∧
    (((degree82 ^ 3) * nb) : Q) ≤ (((dTier82 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier82 / 2))) + 1) : Q) = (dTier82 : Q) := by decide +kernel

def sqTier82 : Q := 5383942928361245458480887813840825110711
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

def dTier83 : Q := 28986841452438161462331568395935627434382086295391408836532658259347681654343219
theorem dTier83Bracket :
    ((((dTier83 - 2) ^ 3) * mb) : Q) < (((degree83 ^ 3) * nb) : Q) ∧
    (((degree83 ^ 3) * nb) : Q) ≤ (((dTier83 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier83 / 2))) + 1) : Q) = (dTier83 : Q) := by decide +kernel

def sqTier83 : Q := 5383942928044293586011950986469839241049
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

def dTier84 : Q := 28986841448388148616329040629611276914663523914165549748891013185403592558451145
theorem dTier84Bracket :
    ((((dTier84 - 2) ^ 3) * mb) : Q) < (((degree84 ^ 3) * nb) : Q) ∧
    (((degree84 ^ 3) * nb) : Q) ≤ (((dTier84 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier84 / 2))) + 1) : Q) = (dTier84 : Q) := by decide +kernel

def sqTier84 : Q := 5383942927668173992967234898098827714746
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

def dTier85 : Q := 28986841443582090299140897844787375275694464342113151396146772396874856545265617
theorem dTier85Bracket :
    ((((dTier85 - 2) ^ 3) * mb) : Q) < (((degree85 ^ 3) * nb) : Q) ∧
    (((degree85 ^ 3) * nb) : Q) ≤ (((dTier85 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier85 / 2))) + 1) : Q) = (dTier85 : Q) := by decide +kernel

def sqTier85 : Q := 5383942927221841409026853548779117243463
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

def dTier86 : Q := 28986841437878849984404576616321271235113378260561720835503042167587978163807221
theorem dTier86Bracket :
    ((((dTier86 - 2) ^ 3) * mb) : Q) < (((degree86 ^ 3) * nb) : Q) ∧
    (((degree86 ^ 3) * nb) : Q) ≤ (((dTier86 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier86 / 2))) + 1) : Q) = (dTier86 : Q) := by decide +kernel

def sqTier86 : Q := 5383942926692188662692878950437142420347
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

def dTier87 : Q := 28986841431110944161225059084364536746246860183312250157446232154322130401880111
theorem dTier87Bracket :
    ((((dTier87 - 2) ^ 3) * mb) : Q) < (((degree87 ^ 3) * nb) : Q) ∧
    (((degree87 ^ 3) * nb) : Q) ≤ (((dTier87 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier87 / 2))) + 1) : Q) = (dTier87 : Q) := by decide +kernel

def sqTier87 : Q := 5383942926063661771181729486934622629694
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

def dTier88 : Q := 28986841423079623950850825019292458800069450610539774290602973122448913597102693
theorem dTier88Bracket :
    ((((dTier88 - 2) ^ 3) * mb) : Q) < (((degree88 ^ 3) * nb) : Q) ∧
    (((degree88 ^ 3) * nb) : Q) ≤ (((dTier88 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier88 / 2))) + 1) : Q) = (dTier88 : Q) := by decide +kernel

def sqTier88 : Q := 5383942925317803176354235419424660555930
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

def dTier89 : Q := 28986841413549038573107449300205366242725017259393536496320847042329854096461371
theorem dTier89Bracket :
    ((((dTier89 - 2) ^ 3) * mb) : Q) < (((degree89 ^ 3) * nb) : Q) ∧
    (((degree89 ^ 3) * nb) : Q) ≤ (((dTier89 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier89 / 2))) + 1) : Q) = (dTier89 : Q) := by decide +kernel

def sqTier89 : Q := 5383942924432709713187164872359152795254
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

def dTier90 : Q := 28986841402239309264898749826027815769501624362725751067864983786893741825967957
theorem dTier90Bracket :
    ((((dTier90 - 2) ^ 3) * mb) : Q) < (((degree90 ^ 3) * nb) : Q) ∧
    (((degree90 ^ 3) * nb) : Q) ≤ (((dTier90 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier90 / 2))) + 1) : Q) = (dTier90 : Q) := by decide +kernel

def sqTier90 : Q := 5383942923382389393297857606013955150364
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

def dTier91 : Q := 28986841388818310257076554396476097205164597954435929314952295828178856351174057
theorem dTier91Bracket :
    ((((dTier91 - 2) ^ 3) * mb) : Q) < (((degree91 ^ 3) * nb) : Q) ∧
    (((degree91 ^ 3) * nb) : Q) ≤ (((dTier91 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier91 / 2))) + 1) : Q) = (dTier91 : Q) := by decide +kernel

def sqTier91 : Q := 5383942922135998114604274672629987790309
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

def dTier92 : Q := 28986841372891915447063029793558914648898941017354234424576646059579631311406029
theorem dTier92Bracket :
    ((((dTier92 - 2) ^ 3) * mb) : Q) < (((degree92 ^ 3) * nb) : Q) ∧
    (((degree92 ^ 3) * nb) : Q) ≤ (((dTier92 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier92 / 2))) + 1) : Q) = (dTier92 : Q) := by decide +kernel

def sqTier92 : Q := 5383942920656933882076843012679856119986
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

def dTier93 : Q := 28986841353992424347786009526682967947425884235621980338568368424391554834999095
theorem dTier93Bracket :
    ((((dTier93 - 2) ^ 3) * mb) : Q) < (((degree93 ^ 3) * nb) : Q) ∧
    (((degree93 ^ 3) * nb) : Q) ≤ (((dTier93 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier93 / 2))) + 1) : Q) = (dTier93 : Q) := by decide +kernel

def sqTier93 : Q := 5383942918901761940167437983408094701674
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

def dTier94 : Q := 28986841331564827425618336616811927343636514811982523341886887707366681099202195
theorem dTier94Bracket :
    ((((dTier94 - 2) ^ 3) * mb) : Q) < (((degree94 ^ 3) * nb) : Q) ∧
    (((degree94 ^ 3) * nb) : Q) ≤ (((dTier94 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier94 / 2))) + 1) : Q) = (dTier94 : Q) := by decide +kernel

def sqTier94 : Q := 5383942916818939252006333411720670858680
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

def dTier95 : Q := 28986841304950507490962038093136280049126530728200600812429696716742663674852651
theorem dTier95Bracket :
    ((((dTier95 - 2) ^ 3) * mb) : Q) < (((degree95 ^ 3) * nb) : Q) ∧
    (((degree95 ^ 3) * nb) : Q) ≤ (((dTier95 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier95 / 2))) + 1) : Q) = (dTier95 : Q) := by decide +kernel

def sqTier95 : Q := 5383942914347300868023414205929901792885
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

def dTier96 : Q := 28986841273367898511650498629825007704220744705797182994701276730335378047578735
theorem dTier96Bracket :
    ((((dTier96 - 2) ^ 3) * mb) : Q) < (((degree96 ^ 3) * nb) : Q) ∧
    (((degree96 ^ 3) * nb) : Q) ≤ (((dTier96 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier96 / 2))) + 1) : Q) = (dTier96 : Q) := by decide +kernel

def sqTier96 : Q := 5383942911414263734238812417110297466607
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

def dTier97 : Q := 28986841235889533870405525462581510720474036200574674585256114166801104138200949
theorem dTier97Bracket :
    ((((dTier97 - 2) ^ 3) * mb) : Q) < (((degree97 ^ 3) * nb) : Q) ∧
    (((degree97 ^ 3) * nb) : Q) ≤ (((dTier97 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier97 / 2))) + 1) : Q) = (dTier97 : Q) := by decide +kernel

def sqTier97 : Q := 5383942907933695192742665050481259522215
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

def dTier98 : Q := 28986841191414810059390412757953058191791690007084670751465407575597530391807093
theorem dTier98Bracket :
    ((((dTier98 - 2) ^ 3) * mb) : Q) < (((degree98 ^ 3) * nb) : Q) ∧
    (((degree98 ^ 3) * nb) : Q) ≤ (((dTier98 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier98 / 2))) + 1) : Q) = (dTier98 : Q) := by decide +kernel

def sqTier98 : Q := 5383942903803383580175477538961698963325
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

def dTier99 : Q := 28986841138637665983870553152089122314365884083278940580412542479968552307038401
theorem dTier99Bracket :
    ((((dTier99 - 2) ^ 3) * mb) : Q) < (((degree99 ^ 3) * nb) : Q) ∧
    (((degree99 ^ 3) * nb) : Q) ≤ (((dTier99 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier99 / 2))) + 1) : Q) = (dTier99 : Q) := by decide +kernel

def sqTier99 : Q := 5383942898902036645175511577542146374766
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

def dTier100 : Q := 28986841076008228738348396358591801900294094590323639982586185178805453417936583
theorem dTier100Bracket :
    ((((dTier100 - 2) ^ 3) * mb) : Q) < (((degree100 ^ 3) * nb) : Q) ∧
    (((degree100 ^ 3) * nb) : Q) ≤ (((dTier100 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier100 / 2))) + 1) : Q) = (dTier100 : Q) := by decide +kernel

def sqTier100 : Q := 5383942893085719639647471322275270422603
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

def dTier101 : Q := 28986841001687299537803703796270536338737863692037218282329704019767896964457469
theorem dTier101Bracket :
    ((((dTier101 - 2) ^ 3) * mb) : Q) < (((degree101 ^ 3) * nb) : Q) ∧
    (((degree101 ^ 3) * nb) : Q) ≤ (((dTier101 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier101 / 2))) + 1) : Q) = (dTier101 : Q) := by decide +kernel

def sqTier101 : Q := 5383942886183628484146031891624413384700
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

def dTier102 : Q := 28986840913492343230937600472447062056549922906832428822053487185038055626660415
theorem dTier102Bracket :
    ((((dTier102 - 2) ^ 3) * mb) : Q) < (((degree102 ^ 3) * nb) : Q) ∧
    (((degree102 ^ 3) * nb) : Q) ≤ (((dTier102 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier102 / 2))) + 1) : Q) = (dTier102 : Q) := by decide +kernel

def sqTier102 : Q := 5383942877993073881470102820556816824337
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

def dTier103 : Q := 28986840808833395317494040246479163480360012435505831094298653803701522149828495
theorem dTier103Bracket :
    ((((dTier103 - 2) ^ 3) * mb) : Q) < (((degree103 ^ 3) * nb) : Q) ∧
    (((degree103 ^ 3) * nb) : Q) ≤ (((dTier103 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier103 / 2))) + 1) : Q) = (dTier103 : Q) := by decide +kernel

def sqTier103 : Q := 5383942868273529081347155752186238144487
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

def dTier104 : Q := 28986840684637004311259812062331985755806831408799767739032012341574079045394265
theorem dTier104Bracket :
    ((((dTier104 - 2) ^ 3) * mb) : Q) < (((degree104 ^ 3) * nb) : Q) ∧
    (((degree104 ^ 3) * nb) : Q) ≤ (((dTier104 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier104 / 2))) + 1) : Q) = (dTier104 : Q) := by decide +kernel

def sqTier104 : Q := 5383942856739566502441426864468056002294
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

def dTier105 : Q := 28986840537255975940114183571208338968032134690481372032342027795605549168240715
theorem dTier105Bracket :
    ((((dTier105 - 2) ^ 3) * mb) : Q) < (((degree105 ^ 3) * nb) : Q) ∧
    (((degree105 ^ 3) * nb) : Q) ≤ (((dTier105 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier105 / 2))) + 1) : Q) = (dTier105 : Q) := by decide +kernel

def sqTier105 : Q := 5383942843052475788431343666740041562716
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

def dTier106 : Q := 28986840362362268737615476179727507819403125818790732939979653210173349500440891
theorem dTier106Bracket :
    ((((dTier106 - 2) ^ 3) * mb) : Q) < (((degree106 ^ 3) * nb) : Q) ∧
    (((degree106 ^ 3) * nb) : Q) ≤ (((dTier106 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier106 / 2))) + 1) : Q) = (dTier106 : Q) := by decide +kernel

def sqTier106 : Q := 5383942826810317154448814933323131394664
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

def dTier107 : Q := 28986840154819895814538786671913455922278085060608690437196019145297679925787203
theorem dTier107Bracket :
    ((((dTier107 - 2) ^ 3) * mb) : Q) < (((degree107 ^ 3) * nb) : Q) ∧
    (((degree107 ^ 3) * nb) : Q) ≤ (((dTier107 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier107 / 2))) + 1) : Q) = (dTier107 : Q) := by decide +kernel

def sqTier107 : Q := 5383942807536117931801366202283515600127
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

def dTier108 : Q := 28986839908534100475987611479094794729185789897433768395242617781678573456683527
theorem dTier108Bracket :
    ((((dTier108 - 2) ^ 3) * mb) : Q) < (((degree108 ^ 3) * nb) : Q) ∧
    (((degree108 ^ 3) * nb) : Q) ≤ (((dTier108 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier108 / 2))) + 1) : Q) = (dTier108 : Q) := by decide +kernel

def sqTier108 : Q := 5383942784663865693445944114639418360001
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

def dTier109 : Q := 28986839616272376631280475648675802246248492559962052486973365353126793247995715
theorem dTier109Bracket :
    ((((dTier109 - 2) ^ 3) * mb) : Q) < (((degree109 ^ 3) * nb) : Q) ∧
    (((degree109 ^ 3) * nb) : Q) ≤ (((dTier109 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier109 / 2))) + 1) : Q) = (dTier109 : Q) := by decide +kernel

def sqTier109 : Q := 5383942757521886639182938659215590490091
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

def dTier110 : Q := 28986839269452078173549315425882895532964723281219501262901988811249457478139797
theorem dTier110Bracket :
    ((((dTier110 - 2) ^ 3) * mb) : Q) < (((degree110 ^ 3) * nb) : Q) ∧
    (((degree110 ^ 3) * nb) : Q) ≤ (((dTier110 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier110 / 2))) + 1) : Q) = (dTier110 : Q) := by decide +kernel

def sqTier110 : Q := 5383942725313121138231580145447726248940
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

def dTier111 : Q := 28986838857888380410100920533387858956191792668465773594677343558835853934635887
theorem dTier111Bracket :
    ((((dTier111 - 2) ^ 3) * mb) : Q) < (((degree111 ^ 3) * nb) : Q) ∧
    (((degree111 ^ 3) * nb) : Q) ≤ (((dTier111 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier111 / 2))) + 1) : Q) = (dTier111 : Q) := by decide +kernel

def sqTier111 : Q := 5383942687091717213435161191022866849075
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

def dTier112 : Q := 28986838369495192399556294347851351855021383192492375988598871046048958218525669
theorem dTier112Bracket :
    ((((dTier112 - 2) ^ 3) * mb) : Q) < (((degree112 ^ 3) * nb) : Q) ∧
    (((degree112 ^ 3) * nb) : Q) ≤ (((dTier112 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier112 / 2))) + 1) : Q) = (dTier112 : Q) := by decide +kernel

def sqTier112 : Q := 5383942641735254630846622997638093521857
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

def dTier113 : Q := 28986837789930237519370098614774094637945672476750832507049917604142257549876281
theorem dTier113Bracket :
    ((((dTier113 - 2) ^ 3) * mb) : Q) < (((degree113 ^ 3) * nb) : Q) ∧
    (((degree113 ^ 3) * nb) : Q) ≤ (((dTier113 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier113 / 2))) + 1) : Q) = (dTier113 : Q) := by decide +kernel

def sqTier113 : Q := 5383942587911783956727652659776418290023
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

def dTier114 : Q := 28986837102173880192215812577482799215611612135904612514490038561940193643012355
theorem dTier114Bracket :
    ((((dTier114 - 2) ^ 3) * mb) : Q) < (((degree114 ^ 3) * nb) : Q) ∧
    (((degree114 ^ 3) * nb) : Q) ≤ (((dTier114 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier114 / 2))) + 1) : Q) = (dTier114 : Q) := by decide +kernel

def sqTier114 : Q := 5383942524040712694671232624582844283932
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

def dTier115 : Q := 28986836286029331320316427571533493848816625645162521979175838441789475869585455
theorem dTier115Bracket :
    ((((dTier115 - 2) ^ 3) * mb) : Q) < (((degree115 ^ 3) * nb) : Q) ∧
    (((degree115 ^ 3) * nb) : Q) ≤ (((dTier115 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier115 / 2))) + 1) : Q) = (dTier115 : Q) := by decide +kernel

def sqTier115 : Q := 5383942448246389949547220676781611456986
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

def dTier116 : Q := 28986835317529556514650966891448998798637726119386927455664040618330357200326723
theorem dTier116Bracket :
    ((((dTier116 - 2) ^ 3) * mb) : Q) < (((degree116 ^ 3) * nb) : Q) ∧
    (((degree116 ^ 3) * nb) : Q) ≤ (((dTier116 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier116 / 2))) + 1) : Q) = (dTier116 : Q) := by decide +kernel

def sqTier116 : Q := 5383942358303026679484292291058897216015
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

def dTier117 : Q := 28986834168233471912560088456514394549007492198296586068031197896267410923599545
theorem dTier117Bracket :
    ((((dTier117 - 2) ^ 3) * mb) : Q) < (((degree117 ^ 3) * nb) : Q) ∧
    (((degree117 ^ 3) * nb) : Q) ≤ (((dTier117 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier117 / 2))) + 1) : Q) = (dTier117 : Q) := by decide +kernel

def sqTier117 : Q := 5383942251569334200241215312484793059403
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

def dTier118 : Q := 28986832804390761869555530884223596806762873990317943616110483753565521596853209
theorem dTier118Bracket :
    ((((dTier118 - 2) ^ 3) * mb) : Q) < (((degree118 ^ 3) * nb) : Q) ∧
    (((degree118 ^ 3) * nb) : Q) ≤ (((dTier118 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier118 / 2))) + 1) : Q) = (dTier118 : Q) := by decide +kernel

def sqTier118 : Q := 5383942124910961732760788459551897166399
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

def dTier119 : Q := 28986831185950795718062812228594115908745709116096341117106068576491756693905183
theorem dTier119Bracket :
    ((((dTier119 - 2) ^ 3) * mb) : Q) < (((degree119 ^ 3) * nb) : Q) ∧
    (((degree119 ^ 3) * nb) : Q) ≤ (((dTier119 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier119 / 2))) + 1) : Q) = (dTier119 : Q) := by decide +kernel

def sqTier119 : Q := 5383941974608455577096882177439104024915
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

def dTier120 : Q := 28986829265386543957664512635662250460393614672700422577822619025357148133389805
theorem dTier120Bracket :
    ((((dTier120 - 2) ^ 3) * mb) : Q) < (((degree120 ^ 3) * nb) : Q) ∧
    (((degree120 ^ 3) * nb) : Q) ≤ (((dTier120 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier120 / 2))) + 1) : Q) = (dTier120 : Q) := by decide +kernel

def sqTier120 : Q := 5383941796248037445685918226928753338435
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

def dTier121 : Q := 28986826986298963441044986816767627320785660105312084693648565069615619830309935
theorem dTier121Bracket :
    ((((dTier121 - 2) ^ 3) * mb) : Q) < (((degree121 ^ 3) * nb) : Q) ∧
    (((degree121 ^ 3) * nb) : Q) ≤ (((dTier121 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier121 / 2))) + 1) : Q) = (dTier121 : Q) := by decide +kernel

def sqTier121 : Q := 5383941584591995128962614742223043077948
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

def dTier122 : Q := 28986824281760877100550055225260340161971080015720076532338155392526487143241865
theorem dTier122Bracket :
    ((((dTier122 - 2) ^ 3) * mb) : Q) < (((degree122 ^ 3) * nb) : Q) ∧
    (((degree122 ^ 3) * nb) : Q) ≤ (((dTier122 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier122 / 2))) + 1) : Q) = (dTier122 : Q) := by decide +kernel

def sqTier122 : Q := 5383941333424880206562378234158578912369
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

def dTier123 : Q := 28986821072351727617200052785387231123182407425502286250093857261723427215767631
theorem dTier123Bracket :
    ((((dTier123 - 2) ^ 3) * mb) : Q) < (((degree123 ^ 3) * nb) : Q) ∧
    (((degree123 ^ 3) * nb) : Q) ≤ (((dTier123 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier123 / 2))) + 1) : Q) = (dTier123 : Q) := by decide +kernel

def sqTier123 : Q := 5383941035370997413056030405141032927700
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

def dTier124 : Q := 28986817263825512096015442640971269147529410519245778116291776745674868701576055
theorem dTier124Bracket :
    ((((dTier124 - 2) ^ 3) * mb) : Q) < (((degree124 ^ 3) * nb) : Q) ∧
    (((degree124 ^ 3) * nb) : Q) ≤ (((dTier124 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier124 / 2))) + 1) : Q) = (dTier124 : Q) := by decide +kernel

def sqTier124 : Q := 5383940681677827707158201530004925823016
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

def dTier125 : Q := 28986812744343440516522503723058303107037765655262414871332272603432849462559383
theorem dTier125Bracket :
    ((((dTier125 - 2) ^ 3) * mb) : Q) < (((degree125 ^ 3) * nb) : Q) ∧
    (((degree125 ^ 3) * nb) : Q) ≤ (((dTier125 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier125 / 2))) + 1) : Q) = (dTier125 : Q) := by decide +kernel

def sqTier125 : Q := 5383940261959027393877947244635110536457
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

def dTier126 : Q := 28986807381190089295758526720042936754786771352045818336402570758519718183708347
theorem dTier126Bracket :
    ((((dTier126 - 2) ^ 3) * mb) : Q) < (((degree126 ^ 3) * nb) : Q) ∧
    (((degree126 ^ 3) * nb) : Q) ≤ (((dTier126 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier126 / 2))) + 1) : Q) = (dTier126 : Q) := by decide +kernel

def sqTier126 : Q := 5383939763889459535913402496774521528841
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

def dTier127 : Q := 28986801016876668990199002609241709622878217151283685549990219147522505030485795
theorem dTier127Bracket :
    ((((dTier127 - 2) ^ 3) * mb) : Q) < (((degree127 ^ 3) * nb) : Q) ∧
    (((degree127 ^ 3) * nb) : Q) ≤ (((dTier127 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier127 / 2))) + 1) : Q) = (dTier127 : Q) := by decide +kernel

def sqTier127 : Q := 5383939172843306649220055165272486891108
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

def dTier128 : Q := 28986793464517048845969583417218727132225040050667833640668267241508806737534355
theorem dTier128Bracket :
    ((((dTier128 - 2) ^ 3) * mb) : Q) < (((degree128 ^ 3) * nb) : Q) ∧
    (((degree128 ^ 3) * nb) : Q) ≤ (((dTier128 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier128 / 2))) + 1) : Q) = (dTier128 : Q) := by decide +kernel

def sqTier128 : Q := 5383938471464644147746398830751399000023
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

def dTier129 : Q := 28986784502340855277437279706059355780479725721658657455692325069730013376372191
theorem dTier129Bracket :
    ((((dTier129 - 2) ^ 3) * mb) : Q) < (((degree129 ^ 3) * nb) : Q) ∧
    (((degree129 ^ 3) * nb) : Q) ≤ (((dTier129 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier129 / 2))) + 1) : Q) = (dTier129 : Q) := by decide +kernel

def sqTier129 : Q := 5383937639157873388437695804752852580084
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

def dTier130 : Q := 28986773867182663807869029486616947746536349889214693765770322393293430524896901
theorem dTier130Bracket :
    ((((dTier130 - 2) ^ 3) * mb) : Q) < (((degree130 ^ 3) * nb) : Q) ∧
    (((degree130 ^ 3) * nb) : Q) ≤ (((dTier130 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier130 / 2))) + 1) : Q) = (dTier130 : Q) := by decide +kernel

def sqTier130 : Q := 5383936651483063633899699743348685679350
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

def dTier131 : Q := 28986761246756296786628779771542018140957148452449646923850409643406973182570339
theorem dTier131Bracket :
    ((((dTier131 - 2) ^ 3) * mb) : Q) < (((degree131 ^ 3) * nb) : Q) ∧
    (((degree131 ^ 3) * nb) : Q) ≤ (((dTier131 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier131 / 2))) + 1) : Q) = (dTier131 : Q) := by decide +kernel

def sqTier131 : Q := 5383935479438465260574914849087383552861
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

def dTier132 : Q := 28986746270487648341642735791489203790590568543926719128588153768326621272742779
theorem dTier132Bracket :
    ((((dTier132 - 2) ^ 3) * mb) : Q) < (((degree132 ^ 3) * nb) : Q) ∧
    (((degree132 ^ 3) * nb) : Q) ≤ (((dTier132 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier132 / 2))) + 1) : Q) = (dTier132 : Q) := by decide +kernel

def sqTier132 : Q := 5383934088609150900629642976765143732034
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

def dTier133 : Q := 28986728498637248552530371030199206594307899367098882553004353583840431909758861
theorem dTier133Bracket :
    ((((dTier133 - 2) ^ 3) * mb) : Q) < (((degree133 ^ 3) * nb) : Q) ∧
    (((degree133 ^ 3) * nb) : Q) ≤ (((dTier133 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier133 / 2))) + 1) : Q) = (dTier133 : Q) := by decide +kernel

def sqTier133 : Q := 5383932438156820755827784988332055369202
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

def dTier134 : Q := 28986707409393725551623676302782060411892159271363571228897269455867232174946125
theorem dTier134Bracket :
    ((((dTier134 - 2) ^ 3) * mb) : Q) < (((degree134 ^ 3) * nb) : Q) ∧
    (((degree134 ^ 3) * nb) : Q) ≤ (((dTier134 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier134 / 2))) + 1) : Q) = (dTier134 : Q) := by decide +kernel

def sqTier134 : Q := 5383930479621159219674782647448360144944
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

def dTier135 : Q := 28986682383559977500308010261965478678801333046938833497245728820295730149039191
theorem dTier135Bracket :
    ((((dTier135 - 2) ^ 3) * mb) : Q) < (((degree135 ^ 3) * nb) : Q) ∧
    (((degree135 ^ 3) * nb) : Q) ≤ (((dTier135 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier135 / 2))) + 1) : Q) = (dTier135 : Q) := by decide +kernel

def sqTier135 : Q := 5383928155497617475642223452915015711919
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

def dTier136 : Q := 28986652686383511795886093097292730696122613801880468605826604010145090269084515
theorem dTier136Bracket :
    ((((dTier136 - 2) ^ 3) * mb) : Q) < (((degree136 ^ 3) * nb) : Q) ∧
    (((degree136 ^ 3) * nb) : Q) ≤ (((dTier136 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier136 / 2))) + 1) : Q) = (dTier136 : Q) := by decide +kernel

def sqTier136 : Q := 5383925397549961575422590812215468060432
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

def dTier137 : Q := 28986617445999020430233761001717125790119530006488502707281635967059244735396323
theorem dTier137Bracket :
    ((((dTier137 - 2) ^ 3) * mb) : Q) < (((degree137 ^ 3) * nb) : Q) ∧
    (((degree137 ^ 3) * nb) : Q) ≤ (((dTier137 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier137 / 2))) + 1) : Q) = (dTier137 : Q) := by decide +kernel

def sqTier137 : Q := 5383922124808179321055555370690509206331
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

def dTier138 : Q := 28986575627852445710085607237794467987188377746432035603798333871466398925441649
theorem dTier138Bracket :
    ((((dTier138 - 2) ^ 3) * mb) : Q) < (((degree138 ^ 3) * nb) : Q) ∧
    (((degree138 ^ 3) * nb) : Q) ≤ (((dTier138 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier138 / 2))) + 1) : Q) = (dTier138 : Q) := by decide +kernel

def sqTier138 : Q := 5383918241193159659558832496739021702099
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

def dTier139 : Q := 28986526004358727093985310825148706695218849576298485749635708110360607634603615
theorem dTier139Bracket :
    ((((dTier139 - 2) ^ 3) * mb) : Q) < (((degree139 ^ 3) * nb) : Q) ∧
    (((degree139 ^ 3) * nb) : Q) ≤ (((dTier139 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier139 / 2))) + 1) : Q) = (dTier139 : Q) := by decide +kernel

def sqTier139 : Q := 5383913632698682796913889384476412371395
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

def dTier140 : Q := 28986467118906781682556168589131438541655740881216297002176320392278760490474127
theorem dTier140Bracket :
    ((((dTier140 - 2) ^ 3) * mb) : Q) < (((degree140 ^ 3) * nb) : Q) ∧
    (((degree140 ^ 3) * nb) : Q) ≤ (((dTier140 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier140 / 2))) + 1) : Q) = (dTier140 : Q) := by decide +kernel

def sqTier140 : Q := 5383908164048378498544707727857335555948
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

def dTier141 : Q := 28986397243161143837886413336853360606187422981922466539116819009151128568438087
theorem dTier141Bracket :
    ((((dTier141 - 2) ^ 3) * mb) : Q) < (((degree141 ^ 3) * nb) : Q) ∧
    (((degree141 ^ 3) * nb) : Q) ≤ (((dTier141 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier141 / 2))) + 1) : Q) = (dTier141 : Q) := by decide +kernel

def sqTier141 : Q := 5383901674730059911691602882548687645938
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

def dTier142 : Q := 28986314326415474945683992085428481639948207759672583675915805181581511698589815
theorem dTier142Bracket :
    ((((dTier142 - 2) ^ 3) * mb) : Q) < (((degree142 ^ 3) * nb) : Q) ∧
    (((degree142 ^ 3) * nb) : Q) ≤ (((dTier142 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier142 / 2))) + 1) : Q) = (dTier142 : Q) := by decide +kernel

def sqTier142 : Q := 5383893974291792732618070785082269590926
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

def dTier143 : Q := 28986215935523460431497656106851562857432395014544506849864060104235658131178115
theorem dTier143Bracket :
    ((((dTier143 - 2) ^ 3) * mb) : Q) < (((degree143 ^ 3) * nb) : Q) ∧
    (((degree143 ^ 3) * nb) : Q) ≤ (((dTier143 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier143 / 2))) + 1) : Q) = (dTier143 : Q) := by decide +kernel

def sqTier143 : Q := 5383884836762712593701913798352656871497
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

def dTier144 : Q := 28986099183661130544788659448882055571324261070577605299144859159516998309989461
theorem dTier144Bracket :
    ((((dTier144 - 2) ^ 3) * mb) : Q) < (((degree144 ^ 3) * nb) : Q) ∧
    (((degree144 ^ 3) * nb) : Q) ≤ (((dTier144 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier144 / 2))) + 1) : Q) = (dTier144 : Q) := by decide +kernel

def sqTier144 : Q := 5383873994036369583428565722695783448985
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

def dTier145 : Q := 28985960645854017884387499720386556442278151306188180910916368905626917995378293
theorem dTier145Bracket :
    ((((dTier145 - 2) ^ 3) * mb) : Q) < (((degree145 ^ 3) * nb) : Q) ∧
    (((degree145 ^ 3) * nb) : Q) ≤ (((dTier145 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier145 / 2))) + 1) : Q) = (dTier145 : Q) := by decide +kernel

def sqTier145 : Q := 5383861128024572095573830701201703337465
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

def dTier146 : Q := 28985796258824249153375388332172901028776738303390469373452508816756734629885829
theorem dTier146Bracket :
    ((((dTier146 - 2) ^ 3) * mb) : Q) < (((degree146 ^ 3) * nb) : Q) ∧
    (((degree146 ^ 3) * nb) : Q) ≤ (((dTier146 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier146 / 2))) + 1) : Q) = (dTier146 : Q) := by decide +kernel

def sqTier146 : Q := 5383845861354525178729824359455179350495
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

def dTier147 : Q := 28985601202266769851477484067481250536641524855329697104179969182819447445752283
theorem dTier147Bracket :
    ((((dTier147 - 2) ^ 3) * mb) : Q) < (((degree147 ^ 3) * nb) : Q) ∧
    (((degree147 ^ 3) * nb) : Q) ≤ (((dTier147 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier147 / 2))) + 1) : Q) = (dTier147 : Q) := by decide +kernel

def sqTier147 : Q := 5383827746340587543693813805810594094025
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

def dTier148 : Q := 28985369758139036745648560844342704883149201930978236289703995967753470336081995
theorem dTier148Bracket :
    ((((dTier148 - 2) ^ 3) * mb) : Q) < (((degree148 ^ 3) * nb) : Q) ∧
    (((degree148 ^ 3) * nb) : Q) ≤ (((dTier148 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier148 / 2))) + 1) : Q) = (dTier148 : Q) := by decide +kernel

def sqTier148 : Q := 5383806251913142234825821196079294951463
theorem sqrtTier148 :
    ((sqTier148 ^ 2) : Q) ≤ (dTier148 : Q) ∧
    (dTier148 : Q) < (((sqTier148 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier148 :
    ((2 * (((((nb / dTier148) + ((4 * sqTier148) * eb)) + (dTier148 * (up (tierWidth148 * eb)))) + (32 * mb)) + dTier148)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling148 * eb)) + 2) : Q) < ((nb / dTier148) : Q) ∧
    (((4 * sqTier148) * eb) : Q) < ((nb / dTier148) : Q) ∧
    ((((degree148 * (((((nb / dTier148) + ((4 * sqTier148) * eb)) + (dTier148 * (up (tierWidth148 * eb)))) + (32 * mb)) + dTier148)) / ((3 * dTier148) * (up (1 * eb)))) + (((1 / ((3 * degree148) * b)) * (1 + (((up (tierWidth148 * eb)) + 1) / ((nb / dTier148) - 2)))) / ceiling147)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth148 * eb))) - (up (ceiling148 * eb))) - (up ((j + xi) * ((dTier148 * mb) / degree148)))) : Q) ≥ ((xi * ((dTier148 * mb) / degree148)) : Q) ∧
    ((15 * ((nb / dTier148) + (dTier148 * ((up (tierWidth148 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier148) + (3 * (up (tierWidth148 * eb)))) + (up (ceiling148 * eb)))) + (32 * dTier148)) : Q) ∧
    ((up (tierWidth148 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth148 * eb))) : Q) > ((up (ceiling148 * eb)) : Q) ∧
    ((up (ceiling147 * eb)) : Q) < ((up (ceiling148 * eb)) : Q) ∧
    (((4 * sqTier148) * eb) : Q) > (((2 * (up (tierWidth148 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling148 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier149 : Q := 28985095143931677182227062580225738641690282225109486472542489556407552739052245
theorem dTier149Bracket :
    ((((dTier149 - 2) ^ 3) * mb) : Q) < (((degree149 ^ 3) * nb) : Q) ∧
    (((degree149 ^ 3) * nb) : Q) ≤ (((dTier149 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier149 / 2))) + 1) : Q) = (dTier149 : Q) := by decide +kernel

def sqTier149 : Q := 5383780748129670741024226427055454696164
theorem sqrtTier149 :
    ((sqTier149 ^ 2) : Q) ≤ (dTier149 : Q) ∧
    (dTier149 : Q) < (((sqTier149 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier149 :
    ((2 * (((((nb / dTier149) + ((4 * sqTier149) * eb)) + (dTier149 * (up (tierWidth149 * eb)))) + (32 * mb)) + dTier149)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling149 * eb)) + 2) : Q) < ((nb / dTier149) : Q) ∧
    (((4 * sqTier149) * eb) : Q) < ((nb / dTier149) : Q) ∧
    ((((degree149 * (((((nb / dTier149) + ((4 * sqTier149) * eb)) + (dTier149 * (up (tierWidth149 * eb)))) + (32 * mb)) + dTier149)) / ((3 * dTier149) * (up (1 * eb)))) + (((1 / ((3 * degree149) * b)) * (1 + (((up (tierWidth149 * eb)) + 1) / ((nb / dTier149) - 2)))) / ceiling148)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth149 * eb))) - (up (ceiling149 * eb))) - (up ((j + xi) * ((dTier149 * mb) / degree149)))) : Q) ≥ ((xi * ((dTier149 * mb) / degree149)) : Q) ∧
    ((15 * ((nb / dTier149) + (dTier149 * ((up (tierWidth149 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier149) + (3 * (up (tierWidth149 * eb)))) + (up (ceiling149 * eb)))) + (32 * dTier149)) : Q) ∧
    ((up (tierWidth149 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth149 * eb))) : Q) > ((up (ceiling149 * eb)) : Q) ∧
    ((up (ceiling148 * eb)) : Q) < ((up (ceiling149 * eb)) : Q) ∧
    (((4 * sqTier149) * eb) : Q) > (((2 * (up (tierWidth149 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling149 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier150 : Q := 28984769315164072560873535544604558684639093232460726622007939589437074290122757
theorem dTier150Bracket :
    ((((dTier150 - 2) ^ 3) * mb) : Q) < (((degree150 ^ 3) * nb) : Q) ∧
    (((degree150 ^ 3) * nb) : Q) ≤ (((dTier150 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier150 / 2))) + 1) : Q) = (dTier150 : Q) := by decide +kernel

def sqTier150 : Q := 5383750487825756636814924287311298636693
theorem sqrtTier150 :
    ((sqTier150 ^ 2) : Q) ≤ (dTier150 : Q) ∧
    (dTier150 : Q) < (((sqTier150 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier150 :
    ((2 * (((((nb / dTier150) + ((4 * sqTier150) * eb)) + (dTier150 * (up (tierWidth150 * eb)))) + (32 * mb)) + dTier150)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling150 * eb)) + 2) : Q) < ((nb / dTier150) : Q) ∧
    (((4 * sqTier150) * eb) : Q) < ((nb / dTier150) : Q) ∧
    ((((degree150 * (((((nb / dTier150) + ((4 * sqTier150) * eb)) + (dTier150 * (up (tierWidth150 * eb)))) + (32 * mb)) + dTier150)) / ((3 * dTier150) * (up (1 * eb)))) + (((1 / ((3 * degree150) * b)) * (1 + (((up (tierWidth150 * eb)) + 1) / ((nb / dTier150) - 2)))) / ceiling149)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth150 * eb))) - (up (ceiling150 * eb))) - (up ((j + xi) * ((dTier150 * mb) / degree150)))) : Q) ≥ ((xi * ((dTier150 * mb) / degree150)) : Q) ∧
    ((15 * ((nb / dTier150) + (dTier150 * ((up (tierWidth150 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier150) + (3 * (up (tierWidth150 * eb)))) + (up (ceiling150 * eb)))) + (32 * dTier150)) : Q) ∧
    ((up (tierWidth150 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth150 * eb))) : Q) > ((up (ceiling150 * eb)) : Q) ∧
    ((up (ceiling149 * eb)) : Q) < ((up (ceiling150 * eb)) : Q) ∧
    (((4 * sqTier150) * eb) : Q) > (((2 * (up (tierWidth150 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling150 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier151 : Q := 28984382731502073234175843367906539047732661831994724141232447335942677936371535
theorem dTier151Bracket :
    ((((dTier151 - 2) ^ 3) * mb) : Q) < (((degree151 ^ 3) * nb) : Q) ∧
    (((degree151 ^ 3) * nb) : Q) ≤ (((dTier151 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier151 / 2))) + 1) : Q) = (dTier151 : Q) := by decide +kernel

def sqTier151 : Q := 5383714584884870476390845723176470009295
theorem sqrtTier151 :
    ((sqTier151 ^ 2) : Q) ≤ (dTier151 : Q) ∧
    (dTier151 : Q) < (((sqTier151 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier151 :
    ((2 * (((((nb / dTier151) + ((4 * sqTier151) * eb)) + (dTier151 * (up (tierWidth151 * eb)))) + (32 * mb)) + dTier151)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling151 * eb)) + 2) : Q) < ((nb / dTier151) : Q) ∧
    (((4 * sqTier151) * eb) : Q) < ((nb / dTier151) : Q) ∧
    ((((degree151 * (((((nb / dTier151) + ((4 * sqTier151) * eb)) + (dTier151 * (up (tierWidth151 * eb)))) + (32 * mb)) + dTier151)) / ((3 * dTier151) * (up (1 * eb)))) + (((1 / ((3 * degree151) * b)) * (1 + (((up (tierWidth151 * eb)) + 1) / ((nb / dTier151) - 2)))) / ceiling150)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth151 * eb))) - (up (ceiling151 * eb))) - (up ((j + xi) * ((dTier151 * mb) / degree151)))) : Q) ≥ ((xi * ((dTier151 * mb) / degree151)) : Q) ∧
    ((15 * ((nb / dTier151) + (dTier151 * ((up (tierWidth151 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier151) + (3 * (up (tierWidth151 * eb)))) + (up (ceiling151 * eb)))) + (32 * dTier151)) : Q) ∧
    ((up (tierWidth151 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth151 * eb))) : Q) > ((up (ceiling151 * eb)) : Q) ∧
    ((up (ceiling150 * eb)) : Q) < ((up (ceiling151 * eb)) : Q) ∧
    (((4 * sqTier151) * eb) : Q) > (((2 * (up (tierWidth151 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling151 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier152 : Q := 28983924079906886084072851927196341246536821437019308381927264036514893018301715
theorem dTier152Bracket :
    ((((dTier152 - 2) ^ 3) * mb) : Q) < (((degree152 ^ 3) * nb) : Q) ∧
    (((degree152 ^ 3) * nb) : Q) ≤ (((dTier152 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier152 / 2))) + 1) : Q) = (dTier152 : Q) := by decide +kernel

def sqTier152 : Q := 5383671988513684150161581177767429333827
theorem sqrtTier152 :
    ((sqTier152 ^ 2) : Q) ≤ (dTier152 : Q) ∧
    (dTier152 : Q) < (((sqTier152 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier152 :
    ((2 * (((((nb / dTier152) + ((4 * sqTier152) * eb)) + (dTier152 * (up (tierWidth152 * eb)))) + (32 * mb)) + dTier152)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling152 * eb)) + 2) : Q) < ((nb / dTier152) : Q) ∧
    (((4 * sqTier152) * eb) : Q) < ((nb / dTier152) : Q) ∧
    ((((degree152 * (((((nb / dTier152) + ((4 * sqTier152) * eb)) + (dTier152 * (up (tierWidth152 * eb)))) + (32 * mb)) + dTier152)) / ((3 * dTier152) * (up (1 * eb)))) + (((1 / ((3 * degree152) * b)) * (1 + (((up (tierWidth152 * eb)) + 1) / ((nb / dTier152) - 2)))) / ceiling151)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth152 * eb))) - (up (ceiling152 * eb))) - (up ((j + xi) * ((dTier152 * mb) / degree152)))) : Q) ≥ ((xi * ((dTier152 * mb) / degree152)) : Q) ∧
    ((15 * ((nb / dTier152) + (dTier152 * ((up (tierWidth152 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier152) + (3 * (up (tierWidth152 * eb)))) + (up (ceiling152 * eb)))) + (32 * dTier152)) : Q) ∧
    ((up (tierWidth152 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth152 * eb))) : Q) > ((up (ceiling152 * eb)) : Q) ∧
    ((up (ceiling151 * eb)) : Q) < ((up (ceiling152 * eb)) : Q) ∧
    (((4 * sqTier152) * eb) : Q) > (((2 * (up (tierWidth152 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling152 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier153 : Q := 28983379947074911105571685986638783540126880057407642717492201635964392592540545
theorem dTier153Bracket :
    ((((dTier153 - 2) ^ 3) * mb) : Q) < (((degree153 ^ 3) * nb) : Q) ∧
    (((degree153 ^ 3) * nb) : Q) ≤ (((dTier153 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier153 / 2))) + 1) : Q) = (dTier153 : Q) := by decide +kernel

def sqTier153 : Q := 5383621452802463813435274369172502204280
theorem sqrtTier153 :
    ((sqTier153 ^ 2) : Q) ≤ (dTier153 : Q) ∧
    (dTier153 : Q) < (((sqTier153 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier153 :
    ((2 * (((((nb / dTier153) + ((4 * sqTier153) * eb)) + (dTier153 * (up (tierWidth153 * eb)))) + (32 * mb)) + dTier153)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling153 * eb)) + 2) : Q) < ((nb / dTier153) : Q) ∧
    (((4 * sqTier153) * eb) : Q) < ((nb / dTier153) : Q) ∧
    ((((degree153 * (((((nb / dTier153) + ((4 * sqTier153) * eb)) + (dTier153 * (up (tierWidth153 * eb)))) + (32 * mb)) + dTier153)) / ((3 * dTier153) * (up (1 * eb)))) + (((1 / ((3 * degree153) * b)) * (1 + (((up (tierWidth153 * eb)) + 1) / ((nb / dTier153) - 2)))) / ceiling152)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth153 * eb))) - (up (ceiling153 * eb))) - (up ((j + xi) * ((dTier153 * mb) / degree153)))) : Q) ≥ ((xi * ((dTier153 * mb) / degree153)) : Q) ∧
    ((15 * ((nb / dTier153) + (dTier153 * ((up (tierWidth153 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier153) + (3 * (up (tierWidth153 * eb)))) + (up (ceiling153 * eb)))) + (32 * dTier153)) : Q) ∧
    ((up (tierWidth153 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth153 * eb))) : Q) > ((up (ceiling153 * eb)) : Q) ∧
    ((up (ceiling152 * eb)) : Q) < ((up (ceiling153 * eb)) : Q) ∧
    (((4 * sqTier153) * eb) : Q) > (((2 * (up (tierWidth153 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling153 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier154 : Q := 28982734432097269286710421966941994766829558192614505804550135929159075771866341
theorem dTier154Bracket :
    ((((dTier154 - 2) ^ 3) * mb) : Q) < (((degree154 ^ 3) * nb) : Q) ∧
    (((degree154 ^ 3) * nb) : Q) ≤ (((dTier154 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier154 / 2))) + 1) : Q) = (dTier154 : Q) := by decide +kernel

def sqTier154 : Q := 5383561500725822421289661479644581745085
theorem sqrtTier154 :
    ((sqTier154 ^ 2) : Q) ≤ (dTier154 : Q) ∧
    (dTier154 : Q) < (((sqTier154 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier154 :
    ((2 * (((((nb / dTier154) + ((4 * sqTier154) * eb)) + (dTier154 * (up (tierWidth154 * eb)))) + (32 * mb)) + dTier154)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling154 * eb)) + 2) : Q) < ((nb / dTier154) : Q) ∧
    (((4 * sqTier154) * eb) : Q) < ((nb / dTier154) : Q) ∧
    ((((degree154 * (((((nb / dTier154) + ((4 * sqTier154) * eb)) + (dTier154 * (up (tierWidth154 * eb)))) + (32 * mb)) + dTier154)) / ((3 * dTier154) * (up (1 * eb)))) + (((1 / ((3 * degree154) * b)) * (1 + (((up (tierWidth154 * eb)) + 1) / ((nb / dTier154) - 2)))) / ceiling153)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth154 * eb))) - (up (ceiling154 * eb))) - (up ((j + xi) * ((dTier154 * mb) / degree154)))) : Q) ≥ ((xi * ((dTier154 * mb) / degree154)) : Q) ∧
    ((15 * ((nb / dTier154) + (dTier154 * ((up (tierWidth154 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier154) + (3 * (up (tierWidth154 * eb)))) + (up (ceiling154 * eb)))) + (32 * dTier154)) : Q) ∧
    ((up (tierWidth154 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth154 * eb))) : Q) > ((up (ceiling154 * eb)) : Q) ∧
    ((up (ceiling153 * eb)) : Q) < ((up (ceiling154 * eb)) : Q) ∧
    (((4 * sqTier154) * eb) : Q) > (((2 * (up (tierWidth154 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling154 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier155 : Q := 28981968688734179765737055537501831396870349113423603402396042179716866540027731
theorem dTier155Bracket :
    ((((dTier155 - 2) ^ 3) * mb) : Q) < (((degree155 ^ 3) * nb) : Q) ∧
    (((degree155 ^ 3) * nb) : Q) ≤ (((dTier155 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier155 / 2))) + 1) : Q) = (dTier155 : Q) := by decide +kernel

def sqTier155 : Q := 5383490381595770972956635109596951256609
theorem sqrtTier155 :
    ((sqTier155 ^ 2) : Q) ≤ (dTier155 : Q) ∧
    (dTier155 : Q) < (((sqTier155 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier155 :
    ((2 * (((((nb / dTier155) + ((4 * sqTier155) * eb)) + (dTier155 * (up (tierWidth155 * eb)))) + (32 * mb)) + dTier155)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling155 * eb)) + 2) : Q) < ((nb / dTier155) : Q) ∧
    (((4 * sqTier155) * eb) : Q) < ((nb / dTier155) : Q) ∧
    ((((degree155 * (((((nb / dTier155) + ((4 * sqTier155) * eb)) + (dTier155 * (up (tierWidth155 * eb)))) + (32 * mb)) + dTier155)) / ((3 * dTier155) * (up (1 * eb)))) + (((1 / ((3 * degree155) * b)) * (1 + (((up (tierWidth155 * eb)) + 1) / ((nb / dTier155) - 2)))) / ceiling154)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth155 * eb))) - (up (ceiling155 * eb))) - (up ((j + xi) * ((dTier155 * mb) / degree155)))) : Q) ≥ ((xi * ((dTier155 * mb) / degree155)) : Q) ∧
    ((15 * ((nb / dTier155) + (dTier155 * ((up (tierWidth155 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier155) + (3 * (up (tierWidth155 * eb)))) + (up (ceiling155 * eb)))) + (32 * dTier155)) : Q) ∧
    ((up (tierWidth155 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth155 * eb))) : Q) > ((up (ceiling155 * eb)) : Q) ∧
    ((up (ceiling154 * eb)) : Q) < ((up (ceiling155 * eb)) : Q) ∧
    (((4 * sqTier155) * eb) : Q) > (((2 * (up (tierWidth155 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling155 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier156 : Q := 28981060384943766430454256979724749387433063919515569874790564208455437377992141
theorem dTier156Bracket :
    ((((dTier156 - 2) ^ 3) * mb) : Q) < (((degree156 ^ 3) * nb) : Q) ∧
    (((degree156 ^ 3) * nb) : Q) ≤ (((dTier156 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier156 / 2))) + 1) : Q) = (dTier156 : Q) := by decide +kernel

def sqTier156 : Q := 5383406020814681820134249367992821015988
theorem sqrtTier156 :
    ((sqTier156 ^ 2) : Q) ≤ (dTier156 : Q) ∧
    (dTier156 : Q) < (((sqTier156 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier156 :
    ((2 * (((((nb / dTier156) + ((4 * sqTier156) * eb)) + (dTier156 * (up (tierWidth156 * eb)))) + (32 * mb)) + dTier156)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling156 * eb)) + 2) : Q) < ((nb / dTier156) : Q) ∧
    (((4 * sqTier156) * eb) : Q) < ((nb / dTier156) : Q) ∧
    ((((degree156 * (((((nb / dTier156) + ((4 * sqTier156) * eb)) + (dTier156 * (up (tierWidth156 * eb)))) + (32 * mb)) + dTier156)) / ((3 * dTier156) * (up (1 * eb)))) + (((1 / ((3 * degree156) * b)) * (1 + (((up (tierWidth156 * eb)) + 1) / ((nb / dTier156) - 2)))) / ceiling155)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth156 * eb))) - (up (ceiling156 * eb))) - (up ((j + xi) * ((dTier156 * mb) / degree156)))) : Q) ≥ ((xi * ((dTier156 * mb) / degree156)) : Q) ∧
    ((15 * ((nb / dTier156) + (dTier156 * ((up (tierWidth156 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier156) + (3 * (up (tierWidth156 * eb)))) + (up (ceiling156 * eb)))) + (32 * dTier156)) : Q) ∧
    ((up (tierWidth156 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth156 * eb))) : Q) > ((up (ceiling156 * eb)) : Q) ∧
    ((up (ceiling155 * eb)) : Q) < ((up (ceiling156 * eb)) : Q) ∧
    (((4 * sqTier156) * eb) : Q) > (((2 * (up (tierWidth156 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling156 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier157 : Q := 28979983065311476762718260418918663215209704385916073689688848954303507998535677
theorem dTier157Bracket :
    ((((dTier157 - 2) ^ 3) * mb) : Q) < (((degree157 ^ 3) * nb) : Q) ∧
    (((degree157 ^ 3) * nb) : Q) ≤ (((dTier157 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier157 / 2))) + 1) : Q) = (dTier157 : Q) := by decide +kernel

def sqTier157 : Q := 5383305960588853318897326076162896304694
theorem sqrtTier157 :
    ((sqTier157 ^ 2) : Q) ≤ (dTier157 : Q) ∧
    (dTier157 : Q) < (((sqTier157 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier157 :
    ((2 * (((((nb / dTier157) + ((4 * sqTier157) * eb)) + (dTier157 * (up (tierWidth157 * eb)))) + (32 * mb)) + dTier157)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling157 * eb)) + 2) : Q) < ((nb / dTier157) : Q) ∧
    (((4 * sqTier157) * eb) : Q) < ((nb / dTier157) : Q) ∧
    ((((degree157 * (((((nb / dTier157) + ((4 * sqTier157) * eb)) + (dTier157 * (up (tierWidth157 * eb)))) + (32 * mb)) + dTier157)) / ((3 * dTier157) * (up (1 * eb)))) + (((1 / ((3 * degree157) * b)) * (1 + (((up (tierWidth157 * eb)) + 1) / ((nb / dTier157) - 2)))) / ceiling156)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth157 * eb))) - (up (ceiling157 * eb))) - (up ((j + xi) * ((dTier157 * mb) / degree157)))) : Q) ≥ ((xi * ((dTier157 * mb) / degree157)) : Q) ∧
    ((15 * ((nb / dTier157) + (dTier157 * ((up (tierWidth157 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier157) + (3 * (up (tierWidth157 * eb)))) + (up (ceiling157 * eb)))) + (32 * dTier157)) : Q) ∧
    ((up (tierWidth157 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth157 * eb))) : Q) > ((up (ceiling157 * eb)) : Q) ∧
    ((up (ceiling156 * eb)) : Q) < ((up (ceiling157 * eb)) : Q) ∧
    (((4 * sqTier157) * eb) : Q) > (((2 * (up (tierWidth157 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling157 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier158 : Q := 28978705399786337181915188127077364582302545439901490421599654506935362089416475
theorem dTier158Bracket :
    ((((dTier158 - 2) ^ 3) * mb) : Q) < (((degree158 ^ 3) * nb) : Q) ∧
    (((degree158 ^ 3) * nb) : Q) ≤ (((dTier158 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier158 / 2))) + 1) : Q) = (dTier158 : Q) := by decide +kernel

def sqTier158 : Q := 5383187290052830512043395490339199885645
theorem sqrtTier158 :
    ((sqTier158 ^ 2) : Q) ≤ (dTier158 : Q) ∧
    (dTier158 : Q) < (((sqTier158 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier158 :
    ((2 * (((((nb / dTier158) + ((4 * sqTier158) * eb)) + (dTier158 * (up (tierWidth158 * eb)))) + (32 * mb)) + dTier158)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling158 * eb)) + 2) : Q) < ((nb / dTier158) : Q) ∧
    (((4 * sqTier158) * eb) : Q) < ((nb / dTier158) : Q) ∧
    ((((degree158 * (((((nb / dTier158) + ((4 * sqTier158) * eb)) + (dTier158 * (up (tierWidth158 * eb)))) + (32 * mb)) + dTier158)) / ((3 * dTier158) * (up (1 * eb)))) + (((1 / ((3 * degree158) * b)) * (1 + (((up (tierWidth158 * eb)) + 1) / ((nb / dTier158) - 2)))) / ceiling157)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth158 * eb))) - (up (ceiling158 * eb))) - (up ((j + xi) * ((dTier158 * mb) / degree158)))) : Q) ≥ ((xi * ((dTier158 * mb) / degree158)) : Q) ∧
    ((15 * ((nb / dTier158) + (dTier158 * ((up (tierWidth158 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier158) + (3 * (up (tierWidth158 * eb)))) + (up (ceiling158 * eb)))) + (32 * dTier158)) : Q) ∧
    ((up (tierWidth158 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth158 * eb))) : Q) > ((up (ceiling158 * eb)) : Q) ∧
    ((up (ceiling157 * eb)) : Q) < ((up (ceiling158 * eb)) : Q) ∧
    (((4 * sqTier158) * eb) : Q) > (((2 * (up (tierWidth158 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling158 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier159 : Q := 28977190299647236997265896308314183963587908129727427325651340319285798580894655
theorem dTier159Bracket :
    ((((dTier159 - 2) ^ 3) * mb) : Q) < (((degree159 ^ 3) * nb) : Q) ∧
    (((degree159 ^ 3) * nb) : Q) ≤ (((dTier159 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier159 / 2))) + 1) : Q) = (dTier159 : Q) := by decide +kernel

def sqTier159 : Q := 5383046563020538929552026843640646476234
theorem sqrtTier159 :
    ((sqTier159 ^ 2) : Q) ≤ (dTier159 : Q) ∧
    (dTier159 : Q) < (((sqTier159 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier159 :
    ((2 * (((((nb / dTier159) + ((4 * sqTier159) * eb)) + (dTier159 * (up (tierWidth159 * eb)))) + (32 * mb)) + dTier159)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling159 * eb)) + 2) : Q) < ((nb / dTier159) : Q) ∧
    (((4 * sqTier159) * eb) : Q) < ((nb / dTier159) : Q) ∧
    ((((degree159 * (((((nb / dTier159) + ((4 * sqTier159) * eb)) + (dTier159 * (up (tierWidth159 * eb)))) + (32 * mb)) + dTier159)) / ((3 * dTier159) * (up (1 * eb)))) + (((1 / ((3 * degree159) * b)) * (1 + (((up (tierWidth159 * eb)) + 1) / ((nb / dTier159) - 2)))) / ceiling158)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth159 * eb))) - (up (ceiling159 * eb))) - (up ((j + xi) * ((dTier159 * mb) / degree159)))) : Q) ≥ ((xi * ((dTier159 * mb) / degree159)) : Q) ∧
    ((15 * ((nb / dTier159) + (dTier159 * ((up (tierWidth159 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier159) + (3 * (up (tierWidth159 * eb)))) + (up (ceiling159 * eb)))) + (32 * dTier159)) : Q) ∧
    ((up (tierWidth159 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth159 * eb))) : Q) > ((up (ceiling159 * eb)) : Q) ∧
    ((up (ceiling158 * eb)) : Q) < ((up (ceiling159 * eb)) : Q) ∧
    (((4 * sqTier159) * eb) : Q) > (((2 * (up (tierWidth159 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling159 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier160 : Q := 28975393878919529303915832661235314901168522410820348970457294652653558031503511
theorem dTier160Bracket :
    ((((dTier160 - 2) ^ 3) * mb) : Q) < (((degree160 ^ 3) * nb) : Q) ∧
    (((degree160 ^ 3) * nb) : Q) ≤ (((dTier160 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier160 / 2))) + 1) : Q) = (dTier160 : Q) := by decide +kernel

def sqTier160 : Q := 5382879701323403094273538837520606096517
theorem sqrtTier160 :
    ((sqTier160 ^ 2) : Q) ≤ (dTier160 : Q) ∧
    (dTier160 : Q) < (((sqTier160 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier160 :
    ((2 * (((((nb / dTier160) + ((4 * sqTier160) * eb)) + (dTier160 * (up (tierWidth160 * eb)))) + (32 * mb)) + dTier160)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling160 * eb)) + 2) : Q) < ((nb / dTier160) : Q) ∧
    (((4 * sqTier160) * eb) : Q) < ((nb / dTier160) : Q) ∧
    ((((degree160 * (((((nb / dTier160) + ((4 * sqTier160) * eb)) + (dTier160 * (up (tierWidth160 * eb)))) + (32 * mb)) + dTier160)) / ((3 * dTier160) * (up (1 * eb)))) + (((1 / ((3 * degree160) * b)) * (1 + (((up (tierWidth160 * eb)) + 1) / ((nb / dTier160) - 2)))) / ceiling159)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth160 * eb))) - (up (ceiling160 * eb))) - (up ((j + xi) * ((dTier160 * mb) / degree160)))) : Q) ≥ ((xi * ((dTier160 * mb) / degree160)) : Q) ∧
    ((15 * ((nb / dTier160) + (dTier160 * ((up (tierWidth160 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier160) + (3 * (up (tierWidth160 * eb)))) + (up (ceiling160 * eb)))) + (32 * dTier160)) : Q) ∧
    ((up (tierWidth160 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth160 * eb))) : Q) > ((up (ceiling160 * eb)) : Q) ∧
    ((up (ceiling159 * eb)) : Q) < ((up (ceiling160 * eb)) : Q) ∧
    (((4 * sqTier160) * eb) : Q) > (((2 * (up (tierWidth160 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling160 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier161 : Q := 28973264236593086936195460102077867733405414604282593475551935090113772115813037
theorem dTier161Bracket :
    ((((dTier161 - 2) ^ 3) * mb) : Q) < (((degree161 ^ 3) * nb) : Q) ∧
    (((degree161 ^ 3) * nb) : Q) ≤ (((dTier161 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier161 / 2))) + 1) : Q) = (dTier161 : Q) := by decide +kernel

def sqTier161 : Q := 5382681881422409207487124629083013704818
theorem sqrtTier161 :
    ((sqTier161 ^ 2) : Q) ≤ (dTier161 : Q) ∧
    (dTier161 : Q) < (((sqTier161 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier161 :
    ((2 * (((((nb / dTier161) + ((4 * sqTier161) * eb)) + (dTier161 * (up (tierWidth161 * eb)))) + (32 * mb)) + dTier161)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling161 * eb)) + 2) : Q) < ((nb / dTier161) : Q) ∧
    (((4 * sqTier161) * eb) : Q) < ((nb / dTier161) : Q) ∧
    ((((degree161 * (((((nb / dTier161) + ((4 * sqTier161) * eb)) + (dTier161 * (up (tierWidth161 * eb)))) + (32 * mb)) + dTier161)) / ((3 * dTier161) * (up (1 * eb)))) + (((1 / ((3 * degree161) * b)) * (1 + (((up (tierWidth161 * eb)) + 1) / ((nb / dTier161) - 2)))) / ceiling160)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth161 * eb))) - (up (ceiling161 * eb))) - (up ((j + xi) * ((dTier161 * mb) / degree161)))) : Q) ≥ ((xi * ((dTier161 * mb) / degree161)) : Q) ∧
    ((15 * ((nb / dTier161) + (dTier161 * ((up (tierWidth161 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier161) + (3 * (up (tierWidth161 * eb)))) + (up (ceiling161 * eb)))) + (32 * dTier161)) : Q) ∧
    ((up (tierWidth161 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth161 * eb))) : Q) > ((up (ceiling161 * eb)) : Q) ∧
    ((up (ceiling160 * eb)) : Q) < ((up (ceiling161 * eb)) : Q) ∧
    (((4 * sqTier161) * eb) : Q) > (((2 * (up (tierWidth161 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling161 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier162 : Q := 28970740032056692311723728200400560706040198144997087130237644771267341188258449
theorem dTier162Bracket :
    ((((dTier162 - 2) ^ 3) * mb) : Q) < (((degree162 ^ 3) * nb) : Q) ∧
    (((degree162 ^ 3) * nb) : Q) ≤ (((dTier162 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier162 / 2))) + 1) : Q) = (dTier162 : Q) := by decide +kernel

def sqTier162 : Q := 5382447401699034932402405688059015071859
theorem sqrtTier162 :
    ((sqTier162 ^ 2) : Q) ≤ (dTier162 : Q) ∧
    (dTier162 : Q) < (((sqTier162 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier162 :
    ((2 * (((((nb / dTier162) + ((4 * sqTier162) * eb)) + (dTier162 * (up (tierWidth162 * eb)))) + (32 * mb)) + dTier162)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling162 * eb)) + 2) : Q) < ((nb / dTier162) : Q) ∧
    (((4 * sqTier162) * eb) : Q) < ((nb / dTier162) : Q) ∧
    ((((degree162 * (((((nb / dTier162) + ((4 * sqTier162) * eb)) + (dTier162 * (up (tierWidth162 * eb)))) + (32 * mb)) + dTier162)) / ((3 * dTier162) * (up (1 * eb)))) + (((1 / ((3 * degree162) * b)) * (1 + (((up (tierWidth162 * eb)) + 1) / ((nb / dTier162) - 2)))) / ceiling161)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth162 * eb))) - (up (ceiling162 * eb))) - (up ((j + xi) * ((dTier162 * mb) / degree162)))) : Q) ≥ ((xi * ((dTier162 * mb) / degree162)) : Q) ∧
    ((15 * ((nb / dTier162) + (dTier162 * ((up (tierWidth162 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier162) + (3 * (up (tierWidth162 * eb)))) + (up (ceiling162 * eb)))) + (32 * dTier162)) : Q) ∧
    ((up (tierWidth162 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth162 * eb))) : Q) > ((up (ceiling162 * eb)) : Q) ∧
    ((up (ceiling161 * eb)) : Q) < ((up (ceiling162 * eb)) : Q) ∧
    (((4 * sqTier162) * eb) : Q) > (((2 * (up (tierWidth162 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling162 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier163 : Q := 28967748823325869106551247965269429114010264954969631054065690972382247122183653
theorem dTier163Bracket :
    ((((dTier163 - 2) ^ 3) * mb) : Q) < (((degree163 ^ 3) * nb) : Q) ∧
    (((degree163 ^ 3) * nb) : Q) ≤ (((dTier163 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier163 / 2))) + 1) : Q) = (dTier163 : Q) := by decide +kernel

def sqTier163 : Q := 5382169527553537504472296808462459557229
theorem sqrtTier163 :
    ((sqTier163 ^ 2) : Q) ≤ (dTier163 : Q) ∧
    (dTier163 : Q) < (((sqTier163 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier163 :
    ((2 * (((((nb / dTier163) + ((4 * sqTier163) * eb)) + (dTier163 * (up (tierWidth163 * eb)))) + (32 * mb)) + dTier163)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling163 * eb)) + 2) : Q) < ((nb / dTier163) : Q) ∧
    (((4 * sqTier163) * eb) : Q) < ((nb / dTier163) : Q) ∧
    ((((degree163 * (((((nb / dTier163) + ((4 * sqTier163) * eb)) + (dTier163 * (up (tierWidth163 * eb)))) + (32 * mb)) + dTier163)) / ((3 * dTier163) * (up (1 * eb)))) + (((1 / ((3 * degree163) * b)) * (1 + (((up (tierWidth163 * eb)) + 1) / ((nb / dTier163) - 2)))) / ceiling162)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth163 * eb))) - (up (ceiling163 * eb))) - (up ((j + xi) * ((dTier163 * mb) / degree163)))) : Q) ≥ ((xi * ((dTier163 * mb) / degree163)) : Q) ∧
    ((15 * ((nb / dTier163) + (dTier163 * ((up (tierWidth163 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier163) + (3 * (up (tierWidth163 * eb)))) + (up (ceiling163 * eb)))) + (32 * dTier163)) : Q) ∧
    ((up (tierWidth163 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth163 * eb))) : Q) > ((up (ceiling163 * eb)) : Q) ∧
    ((up (ceiling162 * eb)) : Q) < ((up (ceiling163 * eb)) : Q) ∧
    (((4 * sqTier163) * eb) : Q) > (((2 * (up (tierWidth163 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling163 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier164 : Q := 28964205135162677288362843837267847549165486288375059445361717887776650210354227
theorem dTier164Bracket :
    ((((dTier164 - 2) ^ 3) * mb) : Q) < (((degree164 ^ 3) * nb) : Q) ∧
    (((degree164 ^ 3) * nb) : Q) ≤ (((dTier164 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier164 / 2))) + 1) : Q) = (dTier164 : Q) := by decide +kernel

def sqTier164 : Q := 5381840311191207881356095794364341623763
theorem sqrtTier164 :
    ((sqTier164 ^ 2) : Q) ≤ (dTier164 : Q) ∧
    (dTier164 : Q) < (((sqTier164 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier164 :
    ((2 * (((((nb / dTier164) + ((4 * sqTier164) * eb)) + (dTier164 * (up (tierWidth164 * eb)))) + (32 * mb)) + dTier164)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling164 * eb)) + 2) : Q) < ((nb / dTier164) : Q) ∧
    (((4 * sqTier164) * eb) : Q) < ((nb / dTier164) : Q) ∧
    ((((degree164 * (((((nb / dTier164) + ((4 * sqTier164) * eb)) + (dTier164 * (up (tierWidth164 * eb)))) + (32 * mb)) + dTier164)) / ((3 * dTier164) * (up (1 * eb)))) + (((1 / ((3 * degree164) * b)) * (1 + (((up (tierWidth164 * eb)) + 1) / ((nb / dTier164) - 2)))) / ceiling163)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth164 * eb))) - (up (ceiling164 * eb))) - (up ((j + xi) * ((dTier164 * mb) / degree164)))) : Q) ≥ ((xi * ((dTier164 * mb) / degree164)) : Q) ∧
    ((15 * ((nb / dTier164) + (dTier164 * ((up (tierWidth164 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier164) + (3 * (up (tierWidth164 * eb)))) + (up (ceiling164 * eb)))) + (32 * dTier164)) : Q) ∧
    ((up (tierWidth164 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth164 * eb))) : Q) > ((up (ceiling164 * eb)) : Q) ∧
    ((up (ceiling163 * eb)) : Q) < ((up (ceiling164 * eb)) : Q) ∧
    (((4 * sqTier164) * eb) : Q) > (((2 * (up (tierWidth164 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling164 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier165 : Q := 28960008222460883205777315845691742851045285443703564336392210336673507883636687
theorem dTier165Bracket :
    ((((dTier165 - 2) ^ 3) * mb) : Q) < (((degree165 ^ 3) * nb) : Q) ∧
    (((degree165 ^ 3) * nb) : Q) ≤ (((dTier165 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier165 / 2))) + 1) : Q) = (dTier165 : Q) := by decide +kernel

def sqTier165 : Q := 5381450382792810178989100625120565599293
theorem sqrtTier165 :
    ((sqTier165 ^ 2) : Q) ≤ (dTier165 : Q) ∧
    (dTier165 : Q) < (((sqTier165 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier165 :
    ((2 * (((((nb / dTier165) + ((4 * sqTier165) * eb)) + (dTier165 * (up (tierWidth165 * eb)))) + (32 * mb)) + dTier165)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling165 * eb)) + 2) : Q) < ((nb / dTier165) : Q) ∧
    (((4 * sqTier165) * eb) : Q) < ((nb / dTier165) : Q) ∧
    ((((degree165 * (((((nb / dTier165) + ((4 * sqTier165) * eb)) + (dTier165 * (up (tierWidth165 * eb)))) + (32 * mb)) + dTier165)) / ((3 * dTier165) * (up (1 * eb)))) + (((1 / ((3 * degree165) * b)) * (1 + (((up (tierWidth165 * eb)) + 1) / ((nb / dTier165) - 2)))) / ceiling164)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth165 * eb))) - (up (ceiling165 * eb))) - (up ((j + xi) * ((dTier165 * mb) / degree165)))) : Q) ≥ ((xi * ((dTier165 * mb) / degree165)) : Q) ∧
    ((15 * ((nb / dTier165) + (dTier165 * ((up (tierWidth165 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier165) + (3 * (up (tierWidth165 * eb)))) + (up (ceiling165 * eb)))) + (32 * dTier165)) : Q) ∧
    ((up (tierWidth165 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth165 * eb))) : Q) > ((up (ceiling165 * eb)) : Q) ∧
    ((up (ceiling164 * eb)) : Q) < ((up (ceiling165 * eb)) : Q) ∧
    (((4 * sqTier165) * eb) : Q) > (((2 * (up (tierWidth165 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling165 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier166 : Q := 28955039493876914690006252459094178626537486655245509966397647381111136779310925
theorem dTier166Bracket :
    ((((dTier166 - 2) ^ 3) * mb) : Q) < (((degree166 ^ 3) * nb) : Q) ∧
    (((degree166 ^ 3) * nb) : Q) ≤ (((dTier166 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier166 / 2))) + 1) : Q) = (dTier166 : Q) := by decide +kernel

def sqTier166 : Q := 5380988709696101442843753720313281454519
theorem sqrtTier166 :
    ((sqTier166 ^ 2) : Q) ≤ (dTier166 : Q) ∧
    (dTier166 : Q) < (((sqTier166 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier166 :
    ((2 * (((((nb / dTier166) + ((4 * sqTier166) * eb)) + (dTier166 * (up (tierWidth166 * eb)))) + (32 * mb)) + dTier166)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling166 * eb)) + 2) : Q) < ((nb / dTier166) : Q) ∧
    (((4 * sqTier166) * eb) : Q) < ((nb / dTier166) : Q) ∧
    ((((degree166 * (((((nb / dTier166) + ((4 * sqTier166) * eb)) + (dTier166 * (up (tierWidth166 * eb)))) + (32 * mb)) + dTier166)) / ((3 * dTier166) * (up (1 * eb)))) + (((1 / ((3 * degree166) * b)) * (1 + (((up (tierWidth166 * eb)) + 1) / ((nb / dTier166) - 2)))) / ceiling165)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth166 * eb))) - (up (ceiling166 * eb))) - (up ((j + xi) * ((dTier166 * mb) / degree166)))) : Q) ≥ ((xi * ((dTier166 * mb) / degree166)) : Q) ∧
    ((15 * ((nb / dTier166) + (dTier166 * ((up (tierWidth166 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier166) + (3 * (up (tierWidth166 * eb)))) + (up (ceiling166 * eb)))) + (32 * dTier166)) : Q) ∧
    ((up (tierWidth166 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth166 * eb))) : Q) > ((up (ceiling166 * eb)) : Q) ∧
    ((up (ceiling165 * eb)) : Q) < ((up (ceiling166 * eb)) : Q) ∧
    (((4 * sqTier166) * eb) : Q) > (((2 * (up (tierWidth166 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling166 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier167 : Q := 28949159562454379639510251305276877302651728192319319785002202304145190594750841
theorem dTier167Bracket :
    ((((dTier167 - 2) ^ 3) * mb) : Q) < (((degree167 ^ 3) * nb) : Q) ∧
    (((degree167 ^ 3) * nb) : Q) ≤ (((dTier167 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier167 / 2))) + 1) : Q) = (dTier167 : Q) := by decide +kernel

def sqTier167 : Q := 5380442320335232405148975794597395688632
theorem sqrtTier167 :
    ((sqTier167 ^ 2) : Q) ≤ (dTier167 : Q) ∧
    (dTier167 : Q) < (((sqTier167 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier167 :
    ((2 * (((((nb / dTier167) + ((4 * sqTier167) * eb)) + (dTier167 * (up (tierWidth167 * eb)))) + (32 * mb)) + dTier167)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling167 * eb)) + 2) : Q) < ((nb / dTier167) : Q) ∧
    (((4 * sqTier167) * eb) : Q) < ((nb / dTier167) : Q) ∧
    ((((degree167 * (((((nb / dTier167) + ((4 * sqTier167) * eb)) + (dTier167 * (up (tierWidth167 * eb)))) + (32 * mb)) + dTier167)) / ((3 * dTier167) * (up (1 * eb)))) + (((1 / ((3 * degree167) * b)) * (1 + (((up (tierWidth167 * eb)) + 1) / ((nb / dTier167) - 2)))) / ceiling166)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth167 * eb))) - (up (ceiling167 * eb))) - (up ((j + xi) * ((dTier167 * mb) / degree167)))) : Q) ≥ ((xi * ((dTier167 * mb) / degree167)) : Q) ∧
    ((15 * ((nb / dTier167) + (dTier167 * ((up (tierWidth167 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier167) + (3 * (up (tierWidth167 * eb)))) + (up (ceiling167 * eb)))) + (32 * dTier167)) : Q) ∧
    ((up (tierWidth167 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth167 * eb))) : Q) > ((up (ceiling167 * eb)) : Q) ∧
    ((up (ceiling166 * eb)) : Q) < ((up (ceiling167 * eb)) : Q) ∧
    (((4 * sqTier167) * eb) : Q) > (((2 * (up (tierWidth167 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling167 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier168 : Q := 28942204895076979883781111298461208256642856786003269071532204172541942241203593
theorem dTier168Bracket :
    ((((dTier168 - 2) ^ 3) * mb) : Q) < (((degree168 ^ 3) * nb) : Q) ∧
    (((degree168 ^ 3) * nb) : Q) ≤ (((dTier168 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier168 / 2))) + 1) : Q) = (dTier168 : Q) := by decide +kernel

def sqTier168 : Q := 5379795990098228611803870878594811984249
theorem sqrtTier168 :
    ((sqTier168 ^ 2) : Q) ≤ (dTier168 : Q) ∧
    (dTier168 : Q) < (((sqTier168 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier168 :
    ((2 * (((((nb / dTier168) + ((4 * sqTier168) * eb)) + (dTier168 * (up (tierWidth168 * eb)))) + (32 * mb)) + dTier168)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling168 * eb)) + 2) : Q) < ((nb / dTier168) : Q) ∧
    (((4 * sqTier168) * eb) : Q) < ((nb / dTier168) : Q) ∧
    ((((degree168 * (((((nb / dTier168) + ((4 * sqTier168) * eb)) + (dTier168 * (up (tierWidth168 * eb)))) + (32 * mb)) + dTier168)) / ((3 * dTier168) * (up (1 * eb)))) + (((1 / ((3 * degree168) * b)) * (1 + (((up (tierWidth168 * eb)) + 1) / ((nb / dTier168) - 2)))) / ceiling167)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth168 * eb))) - (up (ceiling168 * eb))) - (up ((j + xi) * ((dTier168 * mb) / degree168)))) : Q) ≥ ((xi * ((dTier168 * mb) / degree168)) : Q) ∧
    ((15 * ((nb / dTier168) + (dTier168 * ((up (tierWidth168 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier168) + (3 * (up (tierWidth168 * eb)))) + (up (ceiling168 * eb)))) + (32 * dTier168)) : Q) ∧
    ((up (tierWidth168 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth168 * eb))) : Q) > ((up (ceiling168 * eb)) : Q) ∧
    ((up (ceiling167 * eb)) : Q) < ((up (ceiling168 * eb)) : Q) ∧
    (((4 * sqTier168) * eb) : Q) > (((2 * (up (tierWidth168 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling168 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier169 : Q := 28933984042578992213391321050840898731221767577850510400182484628451506275428117
theorem dTier169Bracket :
    ((((dTier169 - 2) ^ 3) * mb) : Q) < (((degree169 ^ 3) * nb) : Q) ∧
    (((degree169 ^ 3) * nb) : Q) ≤ (((dTier169 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier169 / 2))) + 1) : Q) = (dTier169 : Q) := by decide +kernel

def sqTier169 : Q := 5379031887113051146556490053495676715472
theorem sqrtTier169 :
    ((sqTier169 ^ 2) : Q) ≤ (dTier169 : Q) ∧
    (dTier169 : Q) < (((sqTier169 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier169 :
    ((2 * (((((nb / dTier169) + ((4 * sqTier169) * eb)) + (dTier169 * (up (tierWidth169 * eb)))) + (32 * mb)) + dTier169)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling169 * eb)) + 2) : Q) < ((nb / dTier169) : Q) ∧
    (((4 * sqTier169) * eb) : Q) < ((nb / dTier169) : Q) ∧
    ((((degree169 * (((((nb / dTier169) + ((4 * sqTier169) * eb)) + (dTier169 * (up (tierWidth169 * eb)))) + (32 * mb)) + dTier169)) / ((3 * dTier169) * (up (1 * eb)))) + (((1 / ((3 * degree169) * b)) * (1 + (((up (tierWidth169 * eb)) + 1) / ((nb / dTier169) - 2)))) / ceiling168)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth169 * eb))) - (up (ceiling169 * eb))) - (up ((j + xi) * ((dTier169 * mb) / degree169)))) : Q) ≥ ((xi * ((dTier169 * mb) / degree169)) : Q) ∧
    ((15 * ((nb / dTier169) + (dTier169 * ((up (tierWidth169 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier169) + (3 * (up (tierWidth169 * eb)))) + (up (ceiling169 * eb)))) + (32 * dTier169)) : Q) ∧
    ((up (tierWidth169 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth169 * eb))) : Q) > ((up (ceiling169 * eb)) : Q) ∧
    ((up (ceiling168 * eb)) : Q) < ((up (ceiling169 * eb)) : Q) ∧
    (((4 * sqTier169) * eb) : Q) > (((2 * (up (tierWidth169 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling169 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier170 : Q := 28924273449368792815205542550672169447273800055779209440363281904485365342170459
theorem dTier170Bracket :
    ((((dTier170 - 2) ^ 3) * mb) : Q) < (((degree170 ^ 3) * nb) : Q) ∧
    (((degree170 ^ 3) * nb) : Q) ≤ (((dTier170 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier170 / 2))) + 1) : Q) = (dTier170 : Q) := by decide +kernel

def sqTier170 : Q := 5378129177452768548850397312783258462581
theorem sqrtTier170 :
    ((sqTier170 ^ 2) : Q) ≤ (dTier170 : Q) ∧
    (dTier170 : Q) < (((sqTier170 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier170 :
    ((2 * (((((nb / dTier170) + ((4 * sqTier170) * eb)) + (dTier170 * (up (tierWidth170 * eb)))) + (32 * mb)) + dTier170)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling170 * eb)) + 2) : Q) < ((nb / dTier170) : Q) ∧
    (((4 * sqTier170) * eb) : Q) < ((nb / dTier170) : Q) ∧
    ((((degree170 * (((((nb / dTier170) + ((4 * sqTier170) * eb)) + (dTier170 * (up (tierWidth170 * eb)))) + (32 * mb)) + dTier170)) / ((3 * dTier170) * (up (1 * eb)))) + (((1 / ((3 * degree170) * b)) * (1 + (((up (tierWidth170 * eb)) + 1) / ((nb / dTier170) - 2)))) / ceiling169)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth170 * eb))) - (up (ceiling170 * eb))) - (up ((j + xi) * ((dTier170 * mb) / degree170)))) : Q) ≥ ((xi * ((dTier170 * mb) / degree170)) : Q) ∧
    ((15 * ((nb / dTier170) + (dTier170 * ((up (tierWidth170 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier170) + (3 * (up (tierWidth170 * eb)))) + (up (ceiling170 * eb)))) + (32 * dTier170)) : Q) ∧
    ((up (tierWidth170 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth170 * eb))) : Q) > ((up (ceiling170 * eb)) : Q) ∧
    ((up (ceiling169 * eb)) : Q) < ((up (ceiling170 * eb)) : Q) ∧
    (((4 * sqTier170) * eb) : Q) > (((2 * (up (tierWidth170 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling170 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier171 : Q := 28912812868249727735087910881263285835756660340443650421502056010473066514205465
theorem dTier171Bracket :
    ((((dTier171 - 2) ^ 3) * mb) : Q) < (((degree171 ^ 3) * nb) : Q) ∧
    (((degree171 ^ 3) * nb) : Q) ≤ (((dTier171 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier171 / 2))) + 1) : Q) = (dTier171 : Q) := by decide +kernel

def sqTier171 : Q := 5377063591612965826249997177791694086227
theorem sqrtTier171 :
    ((sqTier171 ^ 2) : Q) ≤ (dTier171 : Q) ∧
    (dTier171 : Q) < (((sqTier171 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier171 :
    ((2 * (((((nb / dTier171) + ((4 * sqTier171) * eb)) + (dTier171 * (up (tierWidth171 * eb)))) + (32 * mb)) + dTier171)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling171 * eb)) + 2) : Q) < ((nb / dTier171) : Q) ∧
    (((4 * sqTier171) * eb) : Q) < ((nb / dTier171) : Q) ∧
    ((((degree171 * (((((nb / dTier171) + ((4 * sqTier171) * eb)) + (dTier171 * (up (tierWidth171 * eb)))) + (32 * mb)) + dTier171)) / ((3 * dTier171) * (up (1 * eb)))) + (((1 / ((3 * degree171) * b)) * (1 + (((up (tierWidth171 * eb)) + 1) / ((nb / dTier171) - 2)))) / ceiling170)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth171 * eb))) - (up (ceiling171 * eb))) - (up ((j + xi) * ((dTier171 * mb) / degree171)))) : Q) ≥ ((xi * ((dTier171 * mb) / degree171)) : Q) ∧
    ((15 * ((nb / dTier171) + (dTier171 * ((up (tierWidth171 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier171) + (3 * (up (tierWidth171 * eb)))) + (up (ceiling171 * eb)))) + (32 * dTier171)) : Q) ∧
    ((up (tierWidth171 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth171 * eb))) : Q) > ((up (ceiling171 * eb)) : Q) ∧
    ((up (ceiling170 * eb)) : Q) < ((up (ceiling171 * eb)) : Q) ∧
    (((4 * sqTier171) * eb) : Q) > (((2 * (up (tierWidth171 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling171 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier172 : Q := 28899300446255288897785338342718352911262900531717827260418816044843618729234703
theorem dTier172Bracket :
    ((((dTier172 - 2) ^ 3) * mb) : Q) < (((degree172 ^ 3) * nb) : Q) ∧
    (((degree172 ^ 3) * nb) : Q) ≤ (((dTier172 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier172 / 2))) + 1) : Q) = (dTier172 : Q) := by decide +kernel

def sqTier172 : Q := 5375806957681357153160242354714051811983
theorem sqrtTier172 :
    ((sqTier172 ^ 2) : Q) ≤ (dTier172 : Q) ∧
    (dTier172 : Q) < (((sqTier172 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier172 :
    ((2 * (((((nb / dTier172) + ((4 * sqTier172) * eb)) + (dTier172 * (up (tierWidth172 * eb)))) + (32 * mb)) + dTier172)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling172 * eb)) + 2) : Q) < ((nb / dTier172) : Q) ∧
    (((4 * sqTier172) * eb) : Q) < ((nb / dTier172) : Q) ∧
    ((((degree172 * (((((nb / dTier172) + ((4 * sqTier172) * eb)) + (dTier172 * (up (tierWidth172 * eb)))) + (32 * mb)) + dTier172)) / ((3 * dTier172) * (up (1 * eb)))) + (((1 / ((3 * degree172) * b)) * (1 + (((up (tierWidth172 * eb)) + 1) / ((nb / dTier172) - 2)))) / ceiling171)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth172 * eb))) - (up (ceiling172 * eb))) - (up ((j + xi) * ((dTier172 * mb) / degree172)))) : Q) ≥ ((xi * ((dTier172 * mb) / degree172)) : Q) ∧
    ((15 * ((nb / dTier172) + (dTier172 * ((up (tierWidth172 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier172) + (3 * (up (tierWidth172 * eb)))) + (up (ceiling172 * eb)))) + (32 * dTier172)) : Q) ∧
    ((up (tierWidth172 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth172 * eb))) : Q) > ((up (ceiling172 * eb)) : Q) ∧
    ((up (ceiling171 * eb)) : Q) < ((up (ceiling172 * eb)) : Q) ∧
    (((4 * sqTier172) * eb) : Q) > (((2 * (up (tierWidth172 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling172 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier173 : Q := 28883387605001239555446367698869440441105763125542143484418019725768132527839999
theorem dTier173Bracket :
    ((((dTier173 - 2) ^ 3) * mb) : Q) < (((degree173 ^ 3) * nb) : Q) ∧
    (((degree173 ^ 3) * nb) : Q) ≤ (((dTier173 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier173 / 2))) + 1) : Q) = (dTier173 : Q) := by decide +kernel

def sqTier173 : Q := 5374326711784578467900925899495029436914
theorem sqrtTier173 :
    ((sqTier173 ^ 2) : Q) ≤ (dTier173 : Q) ∧
    (dTier173 : Q) < (((sqTier173 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier173 :
    ((2 * (((((nb / dTier173) + ((4 * sqTier173) * eb)) + (dTier173 * (up (tierWidth173 * eb)))) + (32 * mb)) + dTier173)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling173 * eb)) + 2) : Q) < ((nb / dTier173) : Q) ∧
    (((4 * sqTier173) * eb) : Q) < ((nb / dTier173) : Q) ∧
    ((((degree173 * (((((nb / dTier173) + ((4 * sqTier173) * eb)) + (dTier173 * (up (tierWidth173 * eb)))) + (32 * mb)) + dTier173)) / ((3 * dTier173) * (up (1 * eb)))) + (((1 / ((3 * degree173) * b)) * (1 + (((up (tierWidth173 * eb)) + 1) / ((nb / dTier173) - 2)))) / ceiling172)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth173 * eb))) - (up (ceiling173 * eb))) - (up ((j + xi) * ((dTier173 * mb) / degree173)))) : Q) ≥ ((xi * ((dTier173 * mb) / degree173)) : Q) ∧
    ((15 * ((nb / dTier173) + (dTier173 * ((up (tierWidth173 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier173) + (3 * (up (tierWidth173 * eb)))) + (up (ceiling173 * eb)))) + (32 * dTier173)) : Q) ∧
    ((up (tierWidth173 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth173 * eb))) : Q) > ((up (ceiling173 * eb)) : Q) ∧
    ((up (ceiling172 * eb)) : Q) < ((up (ceiling173 * eb)) : Q) ∧
    (((4 * sqTier173) * eb) : Q) > (((2 * (up (tierWidth173 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling173 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier174 : Q := 28864673919168984147158894467013024478981050829673641472103375112433336723387627
theorem dTier174Bracket :
    ((((dTier174 - 2) ^ 3) * mb) : Q) < (((degree174 ^ 3) * nb) : Q) ∧
    (((degree174 ^ 3) * nb) : Q) ≤ (((dTier174 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier174 / 2))) + 1) : Q) = (dTier174 : Q) := by decide +kernel

def sqTier174 : Q := 5372585403617981031448016417114130165375
theorem sqrtTier174 :
    ((sqTier174 ^ 2) : Q) ≤ (dTier174 : Q) ∧
    (dTier174 : Q) < (((sqTier174 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier174 :
    ((2 * (((((nb / dTier174) + ((4 * sqTier174) * eb)) + (dTier174 * (up (tierWidth174 * eb)))) + (32 * mb)) + dTier174)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling174 * eb)) + 2) : Q) < ((nb / dTier174) : Q) ∧
    (((4 * sqTier174) * eb) : Q) < ((nb / dTier174) : Q) ∧
    ((((degree174 * (((((nb / dTier174) + ((4 * sqTier174) * eb)) + (dTier174 * (up (tierWidth174 * eb)))) + (32 * mb)) + dTier174)) / ((3 * dTier174) * (up (1 * eb)))) + (((1 / ((3 * degree174) * b)) * (1 + (((up (tierWidth174 * eb)) + 1) / ((nb / dTier174) - 2)))) / ceiling173)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth174 * eb))) - (up (ceiling174 * eb))) - (up ((j + xi) * ((dTier174 * mb) / degree174)))) : Q) ≥ ((xi * ((dTier174 * mb) / degree174)) : Q) ∧
    ((15 * ((nb / dTier174) + (dTier174 * ((up (tierWidth174 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier174) + (3 * (up (tierWidth174 * eb)))) + (up (ceiling174 * eb)))) + (32 * dTier174)) : Q) ∧
    ((up (tierWidth174 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth174 * eb))) : Q) > ((up (ceiling174 * eb)) : Q) ∧
    ((up (ceiling173 * eb)) : Q) < ((up (ceiling174 * eb)) : Q) ∧
    (((4 * sqTier174) * eb) : Q) > (((2 * (up (tierWidth174 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling174 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier175 : Q := 28842702304388421835986473856324836268611144270018082579435791221953753796177295
theorem dTier175Bracket :
    ((((dTier175 - 2) ^ 3) * mb) : Q) < (((degree175 ^ 3) * nb) : Q) ∧
    (((degree175 ^ 3) * nb) : Q) ≤ (((dTier175 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier175 / 2))) + 1) : Q) = (dTier175 : Q) := by decide +kernel

def sqTier175 : Q := 5370540224631822067848948926418460286347
theorem sqrtTier175 :
    ((sqTier175 ^ 2) : Q) ≤ (dTier175 : Q) ∧
    (dTier175 : Q) < (((sqTier175 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier175 :
    ((2 * (((((nb / dTier175) + ((4 * sqTier175) * eb)) + (dTier175 * (up (tierWidth175 * eb)))) + (32 * mb)) + dTier175)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling175 * eb)) + 2) : Q) < ((nb / dTier175) : Q) ∧
    (((4 * sqTier175) * eb) : Q) < ((nb / dTier175) : Q) ∧
    ((((degree175 * (((((nb / dTier175) + ((4 * sqTier175) * eb)) + (dTier175 * (up (tierWidth175 * eb)))) + (32 * mb)) + dTier175)) / ((3 * dTier175) * (up (1 * eb)))) + (((1 / ((3 * degree175) * b)) * (1 + (((up (tierWidth175 * eb)) + 1) / ((nb / dTier175) - 2)))) / ceiling174)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth175 * eb))) - (up (ceiling175 * eb))) - (up ((j + xi) * ((dTier175 * mb) / degree175)))) : Q) ≥ ((xi * ((dTier175 * mb) / degree175)) : Q) ∧
    ((15 * ((nb / dTier175) + (dTier175 * ((up (tierWidth175 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier175) + (3 * (up (tierWidth175 * eb)))) + (up (ceiling175 * eb)))) + (32 * dTier175)) : Q) ∧
    ((up (tierWidth175 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth175 * eb))) : Q) > ((up (ceiling175 * eb)) : Q) ∧
    ((up (ceiling174 * eb)) : Q) < ((up (ceiling175 * eb)) : Q) ∧
    (((4 * sqTier175) * eb) : Q) > (((2 * (up (tierWidth175 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling175 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier176 : Q := 28816954965541097281712265484684137700553179888532803387140605302169774660557311
theorem dTier176Bracket :
    ((((dTier176 - 2) ^ 3) * mb) : Q) < (((degree176 ^ 3) * nb) : Q) ∧
    (((degree176 ^ 3) * nb) : Q) ≤ (((dTier176 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier176 / 2))) + 1) : Q) = (dTier176 : Q) := by decide +kernel

def sqTier176 : Q := 5368142599218196744727035488469394757532
theorem sqrtTier176 :
    ((sqTier176 ^ 2) : Q) ≤ (dTier176 : Q) ∧
    (dTier176 : Q) < (((sqTier176 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier176 :
    ((2 * (((((nb / dTier176) + ((4 * sqTier176) * eb)) + (dTier176 * (up (tierWidth176 * eb)))) + (32 * mb)) + dTier176)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling176 * eb)) + 2) : Q) < ((nb / dTier176) : Q) ∧
    (((4 * sqTier176) * eb) : Q) < ((nb / dTier176) : Q) ∧
    ((((degree176 * (((((nb / dTier176) + ((4 * sqTier176) * eb)) + (dTier176 * (up (tierWidth176 * eb)))) + (32 * mb)) + dTier176)) / ((3 * dTier176) * (up (1 * eb)))) + (((1 / ((3 * degree176) * b)) * (1 + (((up (tierWidth176 * eb)) + 1) / ((nb / dTier176) - 2)))) / ceiling175)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth176 * eb))) - (up (ceiling176 * eb))) - (up ((j + xi) * ((dTier176 * mb) / degree176)))) : Q) ≥ ((xi * ((dTier176 * mb) / degree176)) : Q) ∧
    ((15 * ((nb / dTier176) + (dTier176 * ((up (tierWidth176 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier176) + (3 * (up (tierWidth176 * eb)))) + (up (ceiling176 * eb)))) + (32 * dTier176)) : Q) ∧
    ((up (tierWidth176 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth176 * eb))) : Q) > ((up (ceiling176 * eb)) : Q) ∧
    ((up (ceiling175 * eb)) : Q) < ((up (ceiling176 * eb)) : Q) ∧
    (((4 * sqTier176) * eb) : Q) > (((2 * (up (tierWidth176 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling176 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier177 : Q := 28786850730904283259856153276279486886365472195149039999476117203439321059236237
theorem dTier177Bracket :
    ((((dTier177 - 2) ^ 3) * mb) : Q) < (((degree177 ^ 3) * nb) : Q) ∧
    (((degree177 ^ 3) * nb) : Q) ≤ (((dTier177 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier177 / 2))) + 1) : Q) = (dTier177 : Q) := by decide +kernel

def sqTier177 : Q := 5365337895315101518387861414401110251166
theorem sqrtTier177 :
    ((sqTier177 ^ 2) : Q) ≤ (dTier177 : Q) ∧
    (dTier177 : Q) < (((sqTier177 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier177 :
    ((2 * (((((nb / dTier177) + ((4 * sqTier177) * eb)) + (dTier177 * (up (tierWidth177 * eb)))) + (32 * mb)) + dTier177)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling177 * eb)) + 2) : Q) < ((nb / dTier177) : Q) ∧
    (((4 * sqTier177) * eb) : Q) < ((nb / dTier177) : Q) ∧
    ((((degree177 * (((((nb / dTier177) + ((4 * sqTier177) * eb)) + (dTier177 * (up (tierWidth177 * eb)))) + (32 * mb)) + dTier177)) / ((3 * dTier177) * (up (1 * eb)))) + (((1 / ((3 * degree177) * b)) * (1 + (((up (tierWidth177 * eb)) + 1) / ((nb / dTier177) - 2)))) / ceiling176)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth177 * eb))) - (up (ceiling177 * eb))) - (up ((j + xi) * ((dTier177 * mb) / degree177)))) : Q) ≥ ((xi * ((dTier177 * mb) / degree177)) : Q) ∧
    ((15 * ((nb / dTier177) + (dTier177 * ((up (tierWidth177 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier177) + (3 * (up (tierWidth177 * eb)))) + (up (ceiling177 * eb)))) + (32 * dTier177)) : Q) ∧
    ((up (tierWidth177 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth177 * eb))) : Q) > ((up (ceiling177 * eb)) : Q) ∧
    ((up (ceiling176 * eb)) : Q) < ((up (ceiling177 * eb)) : Q) ∧
    (((4 * sqTier177) * eb) : Q) > (((2 * (up (tierWidth177 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling177 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier178 : Q := 28751744604795189406510848311040964604883618497332432098297969467694069273860241
theorem dTier178Bracket :
    ((((dTier178 - 2) ^ 3) * mb) : Q) < (((degree178 ^ 3) * nb) : Q) ∧
    (((degree178 ^ 3) * nb) : Q) ≤ (((dTier178 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier178 / 2))) + 1) : Q) = (dTier178 : Q) := by decide +kernel

def sqTier178 : Q := 5362065330149865808002789528734876084671
theorem sqrtTier178 :
    ((sqTier178 ^ 2) : Q) ≤ (dTier178 : Q) ∧
    (dTier178 : Q) < (((sqTier178 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier178 :
    ((2 * (((((nb / dTier178) + ((4 * sqTier178) * eb)) + (dTier178 * (up (tierWidth178 * eb)))) + (32 * mb)) + dTier178)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling178 * eb)) + 2) : Q) < ((nb / dTier178) : Q) ∧
    (((4 * sqTier178) * eb) : Q) < ((nb / dTier178) : Q) ∧
    ((((degree178 * (((((nb / dTier178) + ((4 * sqTier178) * eb)) + (dTier178 * (up (tierWidth178 * eb)))) + (32 * mb)) + dTier178)) / ((3 * dTier178) * (up (1 * eb)))) + (((1 / ((3 * degree178) * b)) * (1 + (((up (tierWidth178 * eb)) + 1) / ((nb / dTier178) - 2)))) / ceiling177)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth178 * eb))) - (up (ceiling178 * eb))) - (up ((j + xi) * ((dTier178 * mb) / degree178)))) : Q) ≥ ((xi * ((dTier178 * mb) / degree178)) : Q) ∧
    ((15 * ((nb / dTier178) + (dTier178 * ((up (tierWidth178 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier178) + (3 * (up (tierWidth178 * eb)))) + (up (ceiling178 * eb)))) + (32 * dTier178)) : Q) ∧
    ((up (tierWidth178 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth178 * eb))) : Q) > ((up (ceiling178 * eb)) : Q) ∧
    ((up (ceiling177 * eb)) : Q) < ((up (ceiling178 * eb)) : Q) ∧
    (((4 * sqTier178) * eb) : Q) > (((2 * (up (tierWidth178 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling178 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier179 : Q := 28710930601803941015267732053215133863275304820753729323042743976045505957914119
theorem dTier179Bracket :
    ((((dTier179 - 2) ^ 3) * mb) : Q) < (((degree179 ^ 3) * nb) : Q) ∧
    (((degree179 ^ 3) * nb) : Q) ≤ (((dTier179 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier179 / 2))) + 1) : Q) = (dTier179 : Q) := by decide +kernel

def sqTier179 : Q := 5358258168640620942068177785288714952526
theorem sqrtTier179 :
    ((sqTier179 ^ 2) : Q) ≤ (dTier179 : Q) ∧
    (dTier179 : Q) < (((sqTier179 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier179 :
    ((2 * (((((nb / dTier179) + ((4 * sqTier179) * eb)) + (dTier179 * (up (tierWidth179 * eb)))) + (32 * mb)) + dTier179)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling179 * eb)) + 2) : Q) < ((nb / dTier179) : Q) ∧
    (((4 * sqTier179) * eb) : Q) < ((nb / dTier179) : Q) ∧
    ((((degree179 * (((((nb / dTier179) + ((4 * sqTier179) * eb)) + (dTier179 * (up (tierWidth179 * eb)))) + (32 * mb)) + dTier179)) / ((3 * dTier179) * (up (1 * eb)))) + (((1 / ((3 * degree179) * b)) * (1 + (((up (tierWidth179 * eb)) + 1) / ((nb / dTier179) - 2)))) / ceiling178)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth179 * eb))) - (up (ceiling179 * eb))) - (up ((j + xi) * ((dTier179 * mb) / degree179)))) : Q) ≥ ((xi * ((dTier179 * mb) / degree179)) : Q) ∧
    ((15 * ((nb / dTier179) + (dTier179 * ((up (tierWidth179 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier179) + (3 * (up (tierWidth179 * eb)))) + (up (ceiling179 * eb)))) + (32 * dTier179)) : Q) ∧
    ((up (tierWidth179 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth179 * eb))) : Q) > ((up (ceiling179 * eb)) : Q) ∧
    ((up (ceiling178 * eb)) : Q) < ((up (ceiling179 * eb)) : Q) ∧
    (((4 * sqTier179) * eb) : Q) > (((2 * (up (tierWidth179 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling179 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier180 : Q := 28663649157155196486325529954096650429890640521397369877867772748303330772144557
theorem dTier180Bracket :
    ((((dTier180 - 2) ^ 3) * mb) : Q) < (((degree180 ^ 3) * nb) : Q) ∧
    (((degree180 ^ 3) * nb) : Q) ≤ (((dTier180 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier180 / 2))) + 1) : Q) = (dTier180 : Q) := by decide +kernel

def sqTier180 : Q := 5353844334415709969552573395320467019251
theorem sqrtTier180 :
    ((sqTier180 ^ 2) : Q) ≤ (dTier180 : Q) ∧
    (dTier180 : Q) < (((sqTier180 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier180 :
    ((2 * (((((nb / dTier180) + ((4 * sqTier180) * eb)) + (dTier180 * (up (tierWidth180 * eb)))) + (32 * mb)) + dTier180)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling180 * eb)) + 2) : Q) < ((nb / dTier180) : Q) ∧
    (((4 * sqTier180) * eb) : Q) < ((nb / dTier180) : Q) ∧
    ((((degree180 * (((((nb / dTier180) + ((4 * sqTier180) * eb)) + (dTier180 * (up (tierWidth180 * eb)))) + (32 * mb)) + dTier180)) / ((3 * dTier180) * (up (1 * eb)))) + (((1 / ((3 * degree180) * b)) * (1 + (((up (tierWidth180 * eb)) + 1) / ((nb / dTier180) - 2)))) / ceiling179)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth180 * eb))) - (up (ceiling180 * eb))) - (up ((j + xi) * ((dTier180 * mb) / degree180)))) : Q) ≥ ((xi * ((dTier180 * mb) / degree180)) : Q) ∧
    ((15 * ((nb / dTier180) + (dTier180 * ((up (tierWidth180 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier180) + (3 * (up (tierWidth180 * eb)))) + (up (ceiling180 * eb)))) + (32 * dTier180)) : Q) ∧
    ((up (tierWidth180 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth180 * eb))) : Q) > ((up (ceiling180 * eb)) : Q) ∧
    ((up (ceiling179 * eb)) : Q) < ((up (ceiling180 * eb)) : Q) ∧
    (((4 * sqTier180) * eb) : Q) > (((2 * (up (tierWidth180 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling180 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier181 : Q := 28609100599986210816790101078645809595270390278152206706552738252785786848467851
theorem dTier181Bracket :
    ((((dTier181 - 2) ^ 3) * mb) : Q) < (((degree181 ^ 3) * nb) : Q) ∧
    (((degree181 ^ 3) * nb) : Q) ≤ (((dTier181 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier181 / 2))) + 1) : Q) = (dTier181 : Q) := by decide +kernel

def sqTier181 : Q := 5348747573029242405209804239193562257977
theorem sqrtTier181 :
    ((sqTier181 ^ 2) : Q) ≤ (dTier181 : Q) ∧
    (dTier181 : Q) < (((sqTier181 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier181 :
    ((2 * (((((nb / dTier181) + ((4 * sqTier181) * eb)) + (dTier181 * (up (tierWidth181 * eb)))) + (32 * mb)) + dTier181)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling181 * eb)) + 2) : Q) < ((nb / dTier181) : Q) ∧
    (((4 * sqTier181) * eb) : Q) < ((nb / dTier181) : Q) ∧
    ((((degree181 * (((((nb / dTier181) + ((4 * sqTier181) * eb)) + (dTier181 * (up (tierWidth181 * eb)))) + (32 * mb)) + dTier181)) / ((3 * dTier181) * (up (1 * eb)))) + (((1 / ((3 * degree181) * b)) * (1 + (((up (tierWidth181 * eb)) + 1) / ((nb / dTier181) - 2)))) / ceiling180)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth181 * eb))) - (up (ceiling181 * eb))) - (up ((j + xi) * ((dTier181 * mb) / degree181)))) : Q) ≥ ((xi * ((dTier181 * mb) / degree181)) : Q) ∧
    ((15 * ((nb / dTier181) + (dTier181 * ((up (tierWidth181 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier181) + (3 * (up (tierWidth181 * eb)))) + (up (ceiling181 * eb)))) + (32 * dTier181)) : Q) ∧
    ((up (tierWidth181 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth181 * eb))) : Q) > ((up (ceiling181 * eb)) : Q) ∧
    ((up (ceiling180 * eb)) : Q) < ((up (ceiling181 * eb)) : Q) ∧
    (((4 * sqTier181) * eb) : Q) > (((2 * (up (tierWidth181 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling181 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier182 : Q := 28546466265844742107397173376581605050759283155765941310095166722765886682681097
theorem dTier182Bracket :
    ((((dTier182 - 2) ^ 3) * mb) : Q) < (((degree182 ^ 3) * nb) : Q) ∧
    (((degree182 ^ 3) * nb) : Q) ≤ (((dTier182 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier182 / 2))) + 1) : Q) = (dTier182 : Q) := by decide +kernel

def sqTier182 : Q := 5342889318135342218161485772010216087505
theorem sqrtTier182 :
    ((sqTier182 ^ 2) : Q) ≤ (dTier182 : Q) ∧
    (dTier182 : Q) < (((sqTier182 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier182 :
    ((2 * (((((nb / dTier182) + ((4 * sqTier182) * eb)) + (dTier182 * (up (tierWidth182 * eb)))) + (32 * mb)) + dTier182)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling182 * eb)) + 2) : Q) < ((nb / dTier182) : Q) ∧
    (((4 * sqTier182) * eb) : Q) < ((nb / dTier182) : Q) ∧
    ((((degree182 * (((((nb / dTier182) + ((4 * sqTier182) * eb)) + (dTier182 * (up (tierWidth182 * eb)))) + (32 * mb)) + dTier182)) / ((3 * dTier182) * (up (1 * eb)))) + (((1 / ((3 * degree182) * b)) * (1 + (((up (tierWidth182 * eb)) + 1) / ((nb / dTier182) - 2)))) / ceiling181)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth182 * eb))) - (up (ceiling182 * eb))) - (up ((j + xi) * ((dTier182 * mb) / degree182)))) : Q) ≥ ((xi * ((dTier182 * mb) / degree182)) : Q) ∧
    ((15 * ((nb / dTier182) + (dTier182 * ((up (tierWidth182 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier182) + (3 * (up (tierWidth182 * eb)))) + (up (ceiling182 * eb)))) + (32 * dTier182)) : Q) ∧
    ((up (tierWidth182 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth182 * eb))) : Q) > ((up (ceiling182 * eb)) : Q) ∧
    ((up (ceiling181 * eb)) : Q) < ((up (ceiling182 * eb)) : Q) ∧
    (((4 * sqTier182) * eb) : Q) > (((2 * (up (tierWidth182 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling182 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier183 : Q := 28474938722089402506679237636423348881693435061733435235662237756697716324565203
theorem dTier183Bracket :
    ((((dTier183 - 2) ^ 3) * mb) : Q) < (((degree183 ^ 3) * nb) : Q) ∧
    (((degree183 ^ 3) * nb) : Q) ≤ (((dTier183 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier183 / 2))) + 1) : Q) = (dTier183 : Q) := by decide +kernel

def sqTier183 : Q := 5336191406058201217255572546335804968515
theorem sqrtTier183 :
    ((sqTier183 ^ 2) : Q) ≤ (dTier183 : Q) ∧
    (dTier183 : Q) < (((sqTier183 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier183 :
    ((2 * (((((nb / dTier183) + ((4 * sqTier183) * eb)) + (dTier183 * (up (tierWidth183 * eb)))) + (32 * mb)) + dTier183)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling183 * eb)) + 2) : Q) < ((nb / dTier183) : Q) ∧
    (((4 * sqTier183) * eb) : Q) < ((nb / dTier183) : Q) ∧
    ((((degree183 * (((((nb / dTier183) + ((4 * sqTier183) * eb)) + (dTier183 * (up (tierWidth183 * eb)))) + (32 * mb)) + dTier183)) / ((3 * dTier183) * (up (1 * eb)))) + (((1 / ((3 * degree183) * b)) * (1 + (((up (tierWidth183 * eb)) + 1) / ((nb / dTier183) - 2)))) / ceiling182)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth183 * eb))) - (up (ceiling183 * eb))) - (up ((j + xi) * ((dTier183 * mb) / degree183)))) : Q) ≥ ((xi * ((dTier183 * mb) / degree183)) : Q) ∧
    ((15 * ((nb / dTier183) + (dTier183 * ((up (tierWidth183 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier183) + (3 * (up (tierWidth183 * eb)))) + (up (ceiling183 * eb)))) + (32 * dTier183)) : Q) ∧
    ((up (tierWidth183 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth183 * eb))) : Q) > ((up (ceiling183 * eb)) : Q) ∧
    ((up (ceiling182 * eb)) : Q) < ((up (ceiling183 * eb)) : Q) ∧
    (((4 * sqTier183) * eb) : Q) > (((2 * (up (tierWidth183 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling183 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier184 : Q := 28393762173931177132939439968063189159906059478638805173873265676194175265506015
theorem dTier184Bracket :
    ((((dTier184 - 2) ^ 3) * mb) : Q) < (((degree184 ^ 3) * nb) : Q) ∧
    (((degree184 ^ 3) * nb) : Q) ≤ (((dTier184 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier184 / 2))) + 1) : Q) = (dTier184 : Q) := by decide +kernel

def sqTier184 : Q := 5328579752047554475350299546378765254214
theorem sqrtTier184 :
    ((sqTier184 ^ 2) : Q) ≤ (dTier184 : Q) ∧
    (dTier184 : Q) < (((sqTier184 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier184 :
    ((2 * (((((nb / dTier184) + ((4 * sqTier184) * eb)) + (dTier184 * (up (tierWidth184 * eb)))) + (32 * mb)) + dTier184)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling184 * eb)) + 2) : Q) < ((nb / dTier184) : Q) ∧
    (((4 * sqTier184) * eb) : Q) < ((nb / dTier184) : Q) ∧
    ((((degree184 * (((((nb / dTier184) + ((4 * sqTier184) * eb)) + (dTier184 * (up (tierWidth184 * eb)))) + (32 * mb)) + dTier184)) / ((3 * dTier184) * (up (1 * eb)))) + (((1 / ((3 * degree184) * b)) * (1 + (((up (tierWidth184 * eb)) + 1) / ((nb / dTier184) - 2)))) / ceiling183)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth184 * eb))) - (up (ceiling184 * eb))) - (up ((j + xi) * ((dTier184 * mb) / degree184)))) : Q) ≥ ((xi * ((dTier184 * mb) / degree184)) : Q) ∧
    ((15 * ((nb / dTier184) + (dTier184 * ((up (tierWidth184 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier184) + (3 * (up (tierWidth184 * eb)))) + (up (ceiling184 * eb)))) + (32 * dTier184)) : Q) ∧
    ((up (tierWidth184 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth184 * eb))) : Q) > ((up (ceiling184 * eb)) : Q) ∧
    ((up (ceiling183 * eb)) : Q) < ((up (ceiling184 * eb)) : Q) ∧
    (((4 * sqTier184) * eb) : Q) > (((2 * (up (tierWidth184 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling184 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier185 : Q := 28302283292758476120477116735303229588982954817556105320157158273215777454685131
theorem dTier185Bracket :
    ((((dTier185 - 2) ^ 3) * mb) : Q) < (((degree185 ^ 3) * nb) : Q) ∧
    (((degree185 ^ 3) * nb) : Q) ≤ (((dTier185 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier185 / 2))) + 1) : Q) = (dTier185 : Q) := by decide +kernel

def sqTier185 : Q := 5319989031262985237667114609138411288611
theorem sqrtTier185 :
    ((sqTier185 ^ 2) : Q) ≤ (dTier185 : Q) ∧
    (dTier185 : Q) < (((sqTier185 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier185 :
    ((2 * (((((nb / dTier185) + ((4 * sqTier185) * eb)) + (dTier185 * (up (tierWidth185 * eb)))) + (32 * mb)) + dTier185)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling185 * eb)) + 2) : Q) < ((nb / dTier185) : Q) ∧
    (((4 * sqTier185) * eb) : Q) < ((nb / dTier185) : Q) ∧
    ((((degree185 * (((((nb / dTier185) + ((4 * sqTier185) * eb)) + (dTier185 * (up (tierWidth185 * eb)))) + (32 * mb)) + dTier185)) / ((3 * dTier185) * (up (1 * eb)))) + (((1 / ((3 * degree185) * b)) * (1 + (((up (tierWidth185 * eb)) + 1) / ((nb / dTier185) - 2)))) / ceiling184)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth185 * eb))) - (up (ceiling185 * eb))) - (up ((j + xi) * ((dTier185 * mb) / degree185)))) : Q) ≥ ((xi * ((dTier185 * mb) / degree185)) : Q) ∧
    ((15 * ((nb / dTier185) + (dTier185 * ((up (tierWidth185 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier185) + (3 * (up (tierWidth185 * eb)))) + (up (ceiling185 * eb)))) + (32 * dTier185)) : Q) ∧
    ((up (tierWidth185 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth185 * eb))) : Q) > ((up (ceiling185 * eb)) : Q) ∧
    ((up (ceiling184 * eb)) : Q) < ((up (ceiling185 * eb)) : Q) ∧
    (((4 * sqTier185) * eb) : Q) > (((2 * (up (tierWidth185 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling185 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier186 : Q := 28200011373218252831388011342926631271943257509895034593673328135958252067273721
theorem dTier186Bracket :
    ((((dTier186 - 2) ^ 3) * mb) : Q) < (((degree186 ^ 3) * nb) : Q) ∧
    (((degree186 ^ 3) * nb) : Q) ≤ (((dTier186 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier186 / 2))) + 1) : Q) = (dTier186 : Q) := by decide +kernel

def sqTier186 : Q := 5310368289791043563510013026853174934173
theorem sqrtTier186 :
    ((sqTier186 ^ 2) : Q) ≤ (dTier186 : Q) ∧
    (dTier186 : Q) < (((sqTier186 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier186 :
    ((2 * (((((nb / dTier186) + ((4 * sqTier186) * eb)) + (dTier186 * (up (tierWidth186 * eb)))) + (32 * mb)) + dTier186)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling186 * eb)) + 2) : Q) < ((nb / dTier186) : Q) ∧
    (((4 * sqTier186) * eb) : Q) < ((nb / dTier186) : Q) ∧
    ((((degree186 * (((((nb / dTier186) + ((4 * sqTier186) * eb)) + (dTier186 * (up (tierWidth186 * eb)))) + (32 * mb)) + dTier186)) / ((3 * dTier186) * (up (1 * eb)))) + (((1 / ((3 * degree186) * b)) * (1 + (((up (tierWidth186 * eb)) + 1) / ((nb / dTier186) - 2)))) / ceiling185)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth186 * eb))) - (up (ceiling186 * eb))) - (up ((j + xi) * ((dTier186 * mb) / degree186)))) : Q) ≥ ((xi * ((dTier186 * mb) / degree186)) : Q) ∧
    ((15 * ((nb / dTier186) + (dTier186 * ((up (tierWidth186 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier186) + (3 * (up (tierWidth186 * eb)))) + (up (ceiling186 * eb)))) + (32 * dTier186)) : Q) ∧
    ((up (tierWidth186 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth186 * eb))) : Q) > ((up (ceiling186 * eb)) : Q) ∧
    ((up (ceiling185 * eb)) : Q) < ((up (ceiling186 * eb)) : Q) ∧
    (((4 * sqTier186) * eb) : Q) > (((2 * (up (tierWidth186 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling186 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier187 : Q := 28086684873226480209627648043638177673287642063735600410771973455715247514372791
theorem dTier187Bracket :
    ((((dTier187 - 2) ^ 3) * mb) : Q) < (((degree187 ^ 3) * nb) : Q) ∧
    (((degree187 ^ 3) * nb) : Q) ≤ (((dTier187 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier187 / 2))) + 1) : Q) = (dTier187 : Q) := by decide +kernel

def sqTier187 : Q := 5299687242963161897912990768337761394892
theorem sqrtTier187 :
    ((sqTier187 ^ 2) : Q) ≤ (dTier187 : Q) ∧
    (dTier187 : Q) < (((sqTier187 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier187 :
    ((2 * (((((nb / dTier187) + ((4 * sqTier187) * eb)) + (dTier187 * (up (tierWidth187 * eb)))) + (32 * mb)) + dTier187)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling187 * eb)) + 2) : Q) < ((nb / dTier187) : Q) ∧
    (((4 * sqTier187) * eb) : Q) < ((nb / dTier187) : Q) ∧
    ((((degree187 * (((((nb / dTier187) + ((4 * sqTier187) * eb)) + (dTier187 * (up (tierWidth187 * eb)))) + (32 * mb)) + dTier187)) / ((3 * dTier187) * (up (1 * eb)))) + (((1 / ((3 * degree187) * b)) * (1 + (((up (tierWidth187 * eb)) + 1) / ((nb / dTier187) - 2)))) / ceiling186)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth187 * eb))) - (up (ceiling187 * eb))) - (up ((j + xi) * ((dTier187 * mb) / degree187)))) : Q) ≥ ((xi * ((dTier187 * mb) / degree187)) : Q) ∧
    ((15 * ((nb / dTier187) + (dTier187 * ((up (tierWidth187 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier187) + (3 * (up (tierWidth187 * eb)))) + (up (ceiling187 * eb)))) + (32 * dTier187)) : Q) ∧
    ((up (tierWidth187 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth187 * eb))) : Q) > ((up (ceiling187 * eb)) : Q) ∧
    ((up (ceiling186 * eb)) : Q) < ((up (ceiling187 * eb)) : Q) ∧
    (((4 * sqTier187) * eb) : Q) > (((2 * (up (tierWidth187 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling187 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier188 : Q := 27962339160105355591202104889673713097322286105077113832497719710395891819517393
theorem dTier188Bracket :
    ((((dTier188 - 2) ^ 3) * mb) : Q) < (((degree188 ^ 3) * nb) : Q) ∧
    (((degree188 ^ 3) * nb) : Q) ≤ (((dTier188 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier188 / 2))) + 1) : Q) = (dTier188 : Q) := by decide +kernel

def sqTier188 : Q := 5287942809836860895548858112770757491853
theorem sqrtTier188 :
    ((sqTier188 ^ 2) : Q) ≤ (dTier188 : Q) ∧
    (dTier188 : Q) < (((sqTier188 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier188 :
    ((2 * (((((nb / dTier188) + ((4 * sqTier188) * eb)) + (dTier188 * (up (tierWidth188 * eb)))) + (32 * mb)) + dTier188)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling188 * eb)) + 2) : Q) < ((nb / dTier188) : Q) ∧
    (((4 * sqTier188) * eb) : Q) < ((nb / dTier188) : Q) ∧
    ((((degree188 * (((((nb / dTier188) + ((4 * sqTier188) * eb)) + (dTier188 * (up (tierWidth188 * eb)))) + (32 * mb)) + dTier188)) / ((3 * dTier188) * (up (1 * eb)))) + (((1 / ((3 * degree188) * b)) * (1 + (((up (tierWidth188 * eb)) + 1) / ((nb / dTier188) - 2)))) / ceiling187)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth188 * eb))) - (up (ceiling188 * eb))) - (up ((j + xi) * ((dTier188 * mb) / degree188)))) : Q) ≥ ((xi * ((dTier188 * mb) / degree188)) : Q) ∧
    ((15 * ((nb / dTier188) + (dTier188 * ((up (tierWidth188 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier188) + (3 * (up (tierWidth188 * eb)))) + (up (ceiling188 * eb)))) + (32 * dTier188)) : Q) ∧
    ((up (tierWidth188 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth188 * eb))) : Q) > ((up (ceiling188 * eb)) : Q) ∧
    ((up (ceiling187 * eb)) : Q) < ((up (ceiling188 * eb)) : Q) ∧
    (((4 * sqTier188) * eb) : Q) > (((2 * (up (tierWidth188 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling188 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier189 : Q := 27827368018624698827816298045810480340865569425633711921691052343508528770882305
theorem dTier189Bracket :
    ((((dTier189 - 2) ^ 3) * mb) : Q) < (((degree189 ^ 3) * nb) : Q) ∧
    (((degree189 ^ 3) * nb) : Q) ≤ (((dTier189 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier189 / 2))) + 1) : Q) = (dTier189 : Q) := by decide +kernel

def sqTier189 : Q := 5275165212448298175842547127351158024363
theorem sqrtTier189 :
    ((sqTier189 ^ 2) : Q) ≤ (dTier189 : Q) ∧
    (dTier189 : Q) < (((sqTier189 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier189 :
    ((2 * (((((nb / dTier189) + ((4 * sqTier189) * eb)) + (dTier189 * (up (tierWidth189 * eb)))) + (32 * mb)) + dTier189)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling189 * eb)) + 2) : Q) < ((nb / dTier189) : Q) ∧
    (((4 * sqTier189) * eb) : Q) < ((nb / dTier189) : Q) ∧
    ((((degree189 * (((((nb / dTier189) + ((4 * sqTier189) * eb)) + (dTier189 * (up (tierWidth189 * eb)))) + (32 * mb)) + dTier189)) / ((3 * dTier189) * (up (1 * eb)))) + (((1 / ((3 * degree189) * b)) * (1 + (((up (tierWidth189 * eb)) + 1) / ((nb / dTier189) - 2)))) / ceiling188)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth189 * eb))) - (up (ceiling189 * eb))) - (up ((j + xi) * ((dTier189 * mb) / degree189)))) : Q) ≥ ((xi * ((dTier189 * mb) / degree189)) : Q) ∧
    ((15 * ((nb / dTier189) + (dTier189 * ((up (tierWidth189 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier189) + (3 * (up (tierWidth189 * eb)))) + (up (ceiling189 * eb)))) + (32 * dTier189)) : Q) ∧
    ((up (tierWidth189 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth189 * eb))) : Q) > ((up (ceiling189 * eb)) : Q) ∧
    ((up (ceiling188 * eb)) : Q) < ((up (ceiling189 * eb)) : Q) ∧
    (((4 * sqTier189) * eb) : Q) > (((2 * (up (tierWidth189 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling189 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier190 : Q := 27682569730950191159521731493616800271778131896653691682469333662342086058751835
theorem dTier190Bracket :
    ((((dTier190 - 2) ^ 3) * mb) : Q) < (((degree190 ^ 3) * nb) : Q) ∧
    (((degree190 ^ 3) * nb) : Q) ≤ (((dTier190 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier190 / 2))) + 1) : Q) = (dTier190 : Q) := by decide +kernel

def sqTier190 : Q := 5261422785801402517767775765061642933619
theorem sqrtTier190 :
    ((sqTier190 ^ 2) : Q) ≤ (dTier190 : Q) ∧
    (dTier190 : Q) < (((sqTier190 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier190 :
    ((2 * (((((nb / dTier190) + ((4 * sqTier190) * eb)) + (dTier190 * (up (tierWidth190 * eb)))) + (32 * mb)) + dTier190)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling190 * eb)) + 2) : Q) < ((nb / dTier190) : Q) ∧
    (((4 * sqTier190) * eb) : Q) < ((nb / dTier190) : Q) ∧
    ((((degree190 * (((((nb / dTier190) + ((4 * sqTier190) * eb)) + (dTier190 * (up (tierWidth190 * eb)))) + (32 * mb)) + dTier190)) / ((3 * dTier190) * (up (1 * eb)))) + (((1 / ((3 * degree190) * b)) * (1 + (((up (tierWidth190 * eb)) + 1) / ((nb / dTier190) - 2)))) / ceiling189)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth190 * eb))) - (up (ceiling190 * eb))) - (up ((j + xi) * ((dTier190 * mb) / degree190)))) : Q) ≥ ((xi * ((dTier190 * mb) / degree190)) : Q) ∧
    ((15 * ((nb / dTier190) + (dTier190 * ((up (tierWidth190 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier190) + (3 * (up (tierWidth190 * eb)))) + (up (ceiling190 * eb)))) + (32 * dTier190)) : Q) ∧
    ((up (tierWidth190 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth190 * eb))) : Q) > ((up (ceiling190 * eb)) : Q) ∧
    ((up (ceiling189 * eb)) : Q) < ((up (ceiling190 * eb)) : Q) ∧
    (((4 * sqTier190) * eb) : Q) > (((2 * (up (tierWidth190 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling190 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier191 : Q := 27529168011940417872418157331622706441182118581787326721859708746252024759761719
theorem dTier191Bracket :
    ((((dTier191 - 2) ^ 3) * mb) : Q) < (((degree191 ^ 3) * nb) : Q) ∧
    (((degree191 ^ 3) * nb) : Q) ≤ (((dTier191 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier191 / 2))) + 1) : Q) = (dTier191 : Q) := by decide +kernel

def sqTier191 : Q := 5246824564623865701642406669758906585870
theorem sqrtTier191 :
    ((sqTier191 ^ 2) : Q) ≤ (dTier191 : Q) ∧
    (dTier191 : Q) < (((sqTier191 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier191 :
    ((2 * (((((nb / dTier191) + ((4 * sqTier191) * eb)) + (dTier191 * (up (tierWidth191 * eb)))) + (32 * mb)) + dTier191)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling191 * eb)) + 2) : Q) < ((nb / dTier191) : Q) ∧
    (((4 * sqTier191) * eb) : Q) < ((nb / dTier191) : Q) ∧
    ((((degree191 * (((((nb / dTier191) + ((4 * sqTier191) * eb)) + (dTier191 * (up (tierWidth191 * eb)))) + (32 * mb)) + dTier191)) / ((3 * dTier191) * (up (1 * eb)))) + (((1 / ((3 * degree191) * b)) * (1 + (((up (tierWidth191 * eb)) + 1) / ((nb / dTier191) - 2)))) / ceiling190)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth191 * eb))) - (up (ceiling191 * eb))) - (up ((j + xi) * ((dTier191 * mb) / degree191)))) : Q) ≥ ((xi * ((dTier191 * mb) / degree191)) : Q) ∧
    ((15 * ((nb / dTier191) + (dTier191 * ((up (tierWidth191 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier191) + (3 * (up (tierWidth191 * eb)))) + (up (ceiling191 * eb)))) + (32 * dTier191)) : Q) ∧
    ((up (tierWidth191 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth191 * eb))) : Q) > ((up (ceiling191 * eb)) : Q) ∧
    ((up (ceiling190 * eb)) : Q) < ((up (ceiling191 * eb)) : Q) ∧
    (((4 * sqTier191) * eb) : Q) > (((2 * (up (tierWidth191 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling191 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier192 : Q := 27368799422728609414040427199224115714918591089588919659538050067350361299630699
theorem dTier192Bracket :
    ((((dTier192 - 2) ^ 3) * mb) : Q) < (((degree192 ^ 3) * nb) : Q) ∧
    (((degree192 ^ 3) * nb) : Q) ≤ (((dTier192 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier192 / 2))) + 1) : Q) = (dTier192 : Q) := by decide +kernel

def sqTier192 : Q := 5231519800471810258064761819271808793459
theorem sqrtTier192 :
    ((sqTier192 ^ 2) : Q) ≤ (dTier192 : Q) ∧
    (dTier192 : Q) < (((sqTier192 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier192 :
    ((2 * (((((nb / dTier192) + ((4 * sqTier192) * eb)) + (dTier192 * (up (tierWidth192 * eb)))) + (32 * mb)) + dTier192)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling192 * eb)) + 2) : Q) < ((nb / dTier192) : Q) ∧
    (((4 * sqTier192) * eb) : Q) < ((nb / dTier192) : Q) ∧
    ((((degree192 * (((((nb / dTier192) + ((4 * sqTier192) * eb)) + (dTier192 * (up (tierWidth192 * eb)))) + (32 * mb)) + dTier192)) / ((3 * dTier192) * (up (1 * eb)))) + (((1 / ((3 * degree192) * b)) * (1 + (((up (tierWidth192 * eb)) + 1) / ((nb / dTier192) - 2)))) / ceiling191)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth192 * eb))) - (up (ceiling192 * eb))) - (up ((j + xi) * ((dTier192 * mb) / degree192)))) : Q) ≥ ((xi * ((dTier192 * mb) / degree192)) : Q) ∧
    ((15 * ((nb / dTier192) + (dTier192 * ((up (tierWidth192 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier192) + (3 * (up (tierWidth192 * eb)))) + (up (ceiling192 * eb)))) + (32 * dTier192)) : Q) ∧
    ((up (tierWidth192 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth192 * eb))) : Q) > ((up (ceiling192 * eb)) : Q) ∧
    ((up (ceiling191 * eb)) : Q) < ((up (ceiling192 * eb)) : Q) ∧
    (((4 * sqTier192) * eb) : Q) > (((2 * (up (tierWidth192 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling192 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier193 : Q := 27203462409072072468065916103090782599575427087754891467085105110480809577954985
theorem dTier193Bracket :
    ((((dTier193 - 2) ^ 3) * mb) : Q) < (((degree193 ^ 3) * nb) : Q) ∧
    (((degree193 ^ 3) * nb) : Q) ≤ (((dTier193 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier193 / 2))) + 1) : Q) = (dTier193 : Q) := by decide +kernel

def sqTier193 : Q := 5215693856916074063687023697593604068509
theorem sqrtTier193 :
    ((sqTier193 ^ 2) : Q) ≤ (dTier193 : Q) ∧
    (dTier193 : Q) < (((sqTier193 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier193 :
    ((2 * (((((nb / dTier193) + ((4 * sqTier193) * eb)) + (dTier193 * (up (tierWidth193 * eb)))) + (32 * mb)) + dTier193)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling193 * eb)) + 2) : Q) < ((nb / dTier193) : Q) ∧
    (((4 * sqTier193) * eb) : Q) < ((nb / dTier193) : Q) ∧
    ((((degree193 * (((((nb / dTier193) + ((4 * sqTier193) * eb)) + (dTier193 * (up (tierWidth193 * eb)))) + (32 * mb)) + dTier193)) / ((3 * dTier193) * (up (1 * eb)))) + (((1 / ((3 * degree193) * b)) * (1 + (((up (tierWidth193 * eb)) + 1) / ((nb / dTier193) - 2)))) / ceiling192)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth193 * eb))) - (up (ceiling193 * eb))) - (up ((j + xi) * ((dTier193 * mb) / degree193)))) : Q) ≥ ((xi * ((dTier193 * mb) / degree193)) : Q) ∧
    ((15 * ((nb / dTier193) + (dTier193 * ((up (tierWidth193 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier193) + (3 * (up (tierWidth193 * eb)))) + (up (ceiling193 * eb)))) + (32 * dTier193)) : Q) ∧
    ((up (tierWidth193 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth193 * eb))) : Q) > ((up (ceiling193 * eb)) : Q) ∧
    ((up (ceiling192 * eb)) : Q) < ((up (ceiling193 * eb)) : Q) ∧
    (((4 * sqTier193) * eb) : Q) > (((2 * (up (tierWidth193 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling193 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier194 : Q := 27035428539979072105339254924833300217569714216566584415205630365197249917981479
theorem dTier194Bracket :
    ((((dTier194 - 2) ^ 3) * mb) : Q) < (((degree194 ^ 3) * nb) : Q) ∧
    (((degree194 ^ 3) * nb) : Q) ≤ (((dTier194 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier194 / 2))) + 1) : Q) = (dTier194 : Q) := by decide +kernel

def sqTier194 : Q := 5199560417956413371302165637286768935044
theorem sqrtTier194 :
    ((sqTier194 ^ 2) : Q) ≤ (dTier194 : Q) ∧
    (dTier194 : Q) < (((sqTier194 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier194 :
    ((2 * (((((nb / dTier194) + ((4 * sqTier194) * eb)) + (dTier194 * (up (tierWidth194 * eb)))) + (32 * mb)) + dTier194)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling194 * eb)) + 2) : Q) < ((nb / dTier194) : Q) ∧
    (((4 * sqTier194) * eb) : Q) < ((nb / dTier194) : Q) ∧
    ((((degree194 * (((((nb / dTier194) + ((4 * sqTier194) * eb)) + (dTier194 * (up (tierWidth194 * eb)))) + (32 * mb)) + dTier194)) / ((3 * dTier194) * (up (1 * eb)))) + (((1 / ((3 * degree194) * b)) * (1 + (((up (tierWidth194 * eb)) + 1) / ((nb / dTier194) - 2)))) / ceiling193)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth194 * eb))) - (up (ceiling194 * eb))) - (up ((j + xi) * ((dTier194 * mb) / degree194)))) : Q) ≥ ((xi * ((dTier194 * mb) / degree194)) : Q) ∧
    ((15 * ((nb / dTier194) + (dTier194 * ((up (tierWidth194 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier194) + (3 * (up (tierWidth194 * eb)))) + (up (ceiling194 * eb)))) + (32 * dTier194)) : Q) ∧
    ((up (tierWidth194 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth194 * eb))) : Q) > ((up (ceiling194 * eb)) : Q) ∧
    ((up (ceiling193 * eb)) : Q) < ((up (ceiling194 * eb)) : Q) ∧
    (((4 * sqTier194) * eb) : Q) > (((2 * (up (tierWidth194 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling194 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier195 : Q := 26867122873689502807609038265835609023671654252674708791603116712624021768264161
theorem dTier195Bracket :
    ((((dTier195 - 2) ^ 3) * mb) : Q) < (((degree195 ^ 3) * nb) : Q) ∧
    (((degree195 ^ 3) * nb) : Q) ≤ (((dTier195 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier195 / 2))) + 1) : Q) = (dTier195 : Q) := by decide +kernel

def sqTier195 : Q := 5183350545129038714532125790846691189001
theorem sqrtTier195 :
    ((sqTier195 ^ 2) : Q) ≤ (dTier195 : Q) ∧
    (dTier195 : Q) < (((sqTier195 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier195 :
    ((2 * (((((nb / dTier195) + ((4 * sqTier195) * eb)) + (dTier195 * (up (tierWidth195 * eb)))) + (32 * mb)) + dTier195)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling195 * eb)) + 2) : Q) < ((nb / dTier195) : Q) ∧
    (((4 * sqTier195) * eb) : Q) < ((nb / dTier195) : Q) ∧
    ((((degree195 * (((((nb / dTier195) + ((4 * sqTier195) * eb)) + (dTier195 * (up (tierWidth195 * eb)))) + (32 * mb)) + dTier195)) / ((3 * dTier195) * (up (1 * eb)))) + (((1 / ((3 * degree195) * b)) * (1 + (((up (tierWidth195 * eb)) + 1) / ((nb / dTier195) - 2)))) / ceiling194)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth195 * eb))) - (up (ceiling195 * eb))) - (up ((j + xi) * ((dTier195 * mb) / degree195)))) : Q) ≥ ((xi * ((dTier195 * mb) / degree195)) : Q) ∧
    ((15 * ((nb / dTier195) + (dTier195 * ((up (tierWidth195 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier195) + (3 * (up (tierWidth195 * eb)))) + (up (ceiling195 * eb)))) + (32 * dTier195)) : Q) ∧
    ((up (tierWidth195 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth195 * eb))) : Q) > ((up (ceiling195 * eb)) : Q) ∧
    ((up (ceiling194 * eb)) : Q) < ((up (ceiling195 * eb)) : Q) ∧
    (((4 * sqTier195) * eb) : Q) > (((2 * (up (tierWidth195 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling195 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier196 : Q := 26700986141867128838577591904357543098585119808653966064513036651582748193619971
theorem dTier196Bracket :
    ((((dTier196 - 2) ^ 3) * mb) : Q) < (((degree196 ^ 3) * nb) : Q) ∧
    (((degree196 ^ 3) * nb) : Q) ≤ (((dTier196 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier196 / 2))) + 1) : Q) = (dTier196 : Q) := by decide +kernel

def sqTier196 : Q := 5167299695379311830628561446299347324121
theorem sqrtTier196 :
    ((sqTier196 ^ 2) : Q) ≤ (dTier196 : Q) ∧
    (dTier196 : Q) < (((sqTier196 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier196 :
    ((2 * (((((nb / dTier196) + ((4 * sqTier196) * eb)) + (dTier196 * (up (tierWidth196 * eb)))) + (32 * mb)) + dTier196)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling196 * eb)) + 2) : Q) < ((nb / dTier196) : Q) ∧
    (((4 * sqTier196) * eb) : Q) < ((nb / dTier196) : Q) ∧
    ((((degree196 * (((((nb / dTier196) + ((4 * sqTier196) * eb)) + (dTier196 * (up (tierWidth196 * eb)))) + (32 * mb)) + dTier196)) / ((3 * dTier196) * (up (1 * eb)))) + (((1 / ((3 * degree196) * b)) * (1 + (((up (tierWidth196 * eb)) + 1) / ((nb / dTier196) - 2)))) / ceiling195)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth196 * eb))) - (up (ceiling196 * eb))) - (up ((j + xi) * ((dTier196 * mb) / degree196)))) : Q) ≥ ((xi * ((dTier196 * mb) / degree196)) : Q) ∧
    ((15 * ((nb / dTier196) + (dTier196 * ((up (tierWidth196 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier196) + (3 * (up (tierWidth196 * eb)))) + (up (ceiling196 * eb)))) + (32 * dTier196)) : Q) ∧
    ((up (tierWidth196 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth196 * eb))) : Q) > ((up (ceiling196 * eb)) : Q) ∧
    ((up (ceiling195 * eb)) : Q) < ((up (ceiling196 * eb)) : Q) ∧
    (((4 * sqTier196) * eb) : Q) > (((2 * (up (tierWidth196 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling196 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier197 : Q := 26539335044544756979213571898660000008398110928287295685068080540749604756591209
theorem dTier197Bracket :
    ((((dTier197 - 2) ^ 3) * mb) : Q) < (((degree197 ^ 3) * nb) : Q) ∧
    (((degree197 ^ 3) * nb) : Q) ≤ (((dTier197 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier197 / 2))) + 1) : Q) = (dTier197 : Q) := by decide +kernel

def sqTier197 : Q := 5151634211058152853412110216330344735103
theorem sqrtTier197 :
    ((sqTier197 ^ 2) : Q) ≤ (dTier197 : Q) ∧
    (dTier197 : Q) < (((sqTier197 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier197 :
    ((2 * (((((nb / dTier197) + ((4 * sqTier197) * eb)) + (dTier197 * (up (tierWidth197 * eb)))) + (32 * mb)) + dTier197)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling197 * eb)) + 2) : Q) < ((nb / dTier197) : Q) ∧
    (((4 * sqTier197) * eb) : Q) < ((nb / dTier197) : Q) ∧
    ((((degree197 * (((((nb / dTier197) + ((4 * sqTier197) * eb)) + (dTier197 * (up (tierWidth197 * eb)))) + (32 * mb)) + dTier197)) / ((3 * dTier197) * (up (1 * eb)))) + (((1 / ((3 * degree197) * b)) * (1 + (((up (tierWidth197 * eb)) + 1) / ((nb / dTier197) - 2)))) / ceiling196)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth197 * eb))) - (up (ceiling197 * eb))) - (up ((j + xi) * ((dTier197 * mb) / degree197)))) : Q) ≥ ((xi * ((dTier197 * mb) / degree197)) : Q) ∧
    ((15 * ((nb / dTier197) + (dTier197 * ((up (tierWidth197 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier197) + (3 * (up (tierWidth197 * eb)))) + (up (ceiling197 * eb)))) + (32 * dTier197)) : Q) ∧
    ((up (tierWidth197 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth197 * eb))) : Q) > ((up (ceiling197 * eb)) : Q) ∧
    ((up (ceiling196 * eb)) : Q) < ((up (ceiling197 * eb)) : Q) ∧
    (((4 * sqTier197) * eb) : Q) > (((2 * (up (tierWidth197 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling197 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier198 : Q := 26384237330750465653965316088841455441871950532009672095925918583712474552643741
theorem dTier198Bracket :
    ((((dTier198 - 2) ^ 3) * mb) : Q) < (((degree198 ^ 3) * nb) : Q) ∧
    (((degree198 ^ 3) * nb) : Q) ≤ (((dTier198 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier198 / 2))) + 1) : Q) = (dTier198 : Q) := by decide +kernel

def sqTier198 : Q := 5136558899764555961181510270759894619662
theorem sqrtTier198 :
    ((sqTier198 ^ 2) : Q) ≤ (dTier198 : Q) ∧
    (dTier198 : Q) < (((sqTier198 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier198 :
    ((2 * (((((nb / dTier198) + ((4 * sqTier198) * eb)) + (dTier198 * (up (tierWidth198 * eb)))) + (32 * mb)) + dTier198)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling198 * eb)) + 2) : Q) < ((nb / dTier198) : Q) ∧
    (((4 * sqTier198) * eb) : Q) < ((nb / dTier198) : Q) ∧
    ((((degree198 * (((((nb / dTier198) + ((4 * sqTier198) * eb)) + (dTier198 * (up (tierWidth198 * eb)))) + (32 * mb)) + dTier198)) / ((3 * dTier198) * (up (1 * eb)))) + (((1 / ((3 * degree198) * b)) * (1 + (((up (tierWidth198 * eb)) + 1) / ((nb / dTier198) - 2)))) / ceiling197)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth198 * eb))) - (up (ceiling198 * eb))) - (up ((j + xi) * ((dTier198 * mb) / degree198)))) : Q) ≥ ((xi * ((dTier198 * mb) / degree198)) : Q) ∧
    ((15 * ((nb / dTier198) + (dTier198 * ((up (tierWidth198 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier198) + (3 * (up (tierWidth198 * eb)))) + (up (ceiling198 * eb)))) + (32 * dTier198)) : Q) ∧
    ((up (tierWidth198 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth198 * eb))) : Q) > ((up (ceiling198 * eb)) : Q) ∧
    ((up (ceiling197 * eb)) : Q) < ((up (ceiling198 * eb)) : Q) ∧
    (((4 * sqTier198) * eb) : Q) > (((2 * (up (tierWidth198 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling198 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier199 : Q := 26237415387714819736608626348392079604559427657924315102793962766755084717673513
theorem dTier199Bracket :
    ((((dTier199 - 2) ^ 3) * mb) : Q) < (((degree199 ^ 3) * nb) : Q) ∧
    (((degree199 ^ 3) * nb) : Q) ≤ (((dTier199 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier199 / 2))) + 1) : Q) = (dTier199 : Q) := by decide +kernel

def sqTier199 : Q := 5122247103343884925565877127732218149490
theorem sqrtTier199 :
    ((sqTier199 ^ 2) : Q) ≤ (dTier199 : Q) ∧
    (dTier199 : Q) < (((sqTier199 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier199 :
    ((2 * (((((nb / dTier199) + ((4 * sqTier199) * eb)) + (dTier199 * (up (tierWidth199 * eb)))) + (32 * mb)) + dTier199)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling199 * eb)) + 2) : Q) < ((nb / dTier199) : Q) ∧
    (((4 * sqTier199) * eb) : Q) < ((nb / dTier199) : Q) ∧
    ((((degree199 * (((((nb / dTier199) + ((4 * sqTier199) * eb)) + (dTier199 * (up (tierWidth199 * eb)))) + (32 * mb)) + dTier199)) / ((3 * dTier199) * (up (1 * eb)))) + (((1 / ((3 * degree199) * b)) * (1 + (((up (tierWidth199 * eb)) + 1) / ((nb / dTier199) - 2)))) / ceiling198)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth199 * eb))) - (up (ceiling199 * eb))) - (up ((j + xi) * ((dTier199 * mb) / degree199)))) : Q) ≥ ((xi * ((dTier199 * mb) / degree199)) : Q) ∧
    ((15 * ((nb / dTier199) + (dTier199 * ((up (tierWidth199 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier199) + (3 * (up (tierWidth199 * eb)))) + (up (ceiling199 * eb)))) + (32 * dTier199)) : Q) ∧
    ((up (tierWidth199 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth199 * eb))) : Q) > ((up (ceiling199 * eb)) : Q) ∧
    ((up (ceiling198 * eb)) : Q) < ((up (ceiling199 * eb)) : Q) ∧
    (((4 * sqTier199) * eb) : Q) > (((2 * (up (tierWidth199 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling199 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier200 : Q := 26100186649702161204044821618136455878472244700481885219471119518204854408454475
theorem dTier200Bracket :
    ((((dTier200 - 2) ^ 3) * mb) : Q) < (((degree200 ^ 3) * nb) : Q) ∧
    (((degree200 ^ 3) * nb) : Q) ≤ (((dTier200 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier200 / 2))) + 1) : Q) = (dTier200 : Q) := by decide +kernel

def sqTier200 : Q := 5108834177158440636252003191893824144609
theorem sqrtTier200 :
    ((sqTier200 ^ 2) : Q) ≤ (dTier200 : Q) ∧
    (dTier200 : Q) < (((sqTier200 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier200 :
    ((2 * (((((nb / dTier200) + ((4 * sqTier200) * eb)) + (dTier200 * (up (tierWidth200 * eb)))) + (32 * mb)) + dTier200)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling200 * eb)) + 2) : Q) < ((nb / dTier200) : Q) ∧
    (((4 * sqTier200) * eb) : Q) < ((nb / dTier200) : Q) ∧
    ((((degree200 * (((((nb / dTier200) + ((4 * sqTier200) * eb)) + (dTier200 * (up (tierWidth200 * eb)))) + (32 * mb)) + dTier200)) / ((3 * dTier200) * (up (1 * eb)))) + (((1 / ((3 * degree200) * b)) * (1 + (((up (tierWidth200 * eb)) + 1) / ((nb / dTier200) - 2)))) / ceiling199)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth200 * eb))) - (up (ceiling200 * eb))) - (up ((j + xi) * ((dTier200 * mb) / degree200)))) : Q) ≥ ((xi * ((dTier200 * mb) / degree200)) : Q) ∧
    ((15 * ((nb / dTier200) + (dTier200 * ((up (tierWidth200 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier200) + (3 * (up (tierWidth200 * eb)))) + (up (ceiling200 * eb)))) + (32 * dTier200)) : Q) ∧
    ((up (tierWidth200 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth200 * eb))) : Q) > ((up (ceiling200 * eb)) : Q) ∧
    ((up (ceiling199 * eb)) : Q) < ((up (ceiling200 * eb)) : Q) ∧
    (((4 * sqTier200) * eb) : Q) > (((2 * (up (tierWidth200 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling200 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier201 : Q := 25973442774804083323187729154351746033541796742964559150799658471072485848277347
theorem dTier201Bracket :
    ((((dTier201 - 2) ^ 3) * mb) : Q) < (((degree201 ^ 3) * nb) : Q) ∧
    (((degree201 ^ 3) * nb) : Q) ≤ (((dTier201 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier201 / 2))) + 1) : Q) = (dTier201 : Q) := by decide +kernel

def sqTier201 : Q := 5096414698079825933268407367615041538696
theorem sqrtTier201 :
    ((sqTier201 ^ 2) : Q) ≤ (dTier201 : Q) ∧
    (dTier201 : Q) < (((sqTier201 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier201 :
    ((2 * (((((nb / dTier201) + ((4 * sqTier201) * eb)) + (dTier201 * (up (tierWidth201 * eb)))) + (32 * mb)) + dTier201)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling201 * eb)) + 2) : Q) < ((nb / dTier201) : Q) ∧
    (((4 * sqTier201) * eb) : Q) < ((nb / dTier201) : Q) ∧
    ((((degree201 * (((((nb / dTier201) + ((4 * sqTier201) * eb)) + (dTier201 * (up (tierWidth201 * eb)))) + (32 * mb)) + dTier201)) / ((3 * dTier201) * (up (1 * eb)))) + (((1 / ((3 * degree201) * b)) * (1 + (((up (tierWidth201 * eb)) + 1) / ((nb / dTier201) - 2)))) / ceiling200)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth201 * eb))) - (up (ceiling201 * eb))) - (up ((j + xi) * ((dTier201 * mb) / degree201)))) : Q) ≥ ((xi * ((dTier201 * mb) / degree201)) : Q) ∧
    ((15 * ((nb / dTier201) + (dTier201 * ((up (tierWidth201 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier201) + (3 * (up (tierWidth201 * eb)))) + (up (ceiling201 * eb)))) + (32 * dTier201)) : Q) ∧
    ((up (tierWidth201 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth201 * eb))) : Q) > ((up (ceiling201 * eb)) : Q) ∧
    ((up (ceiling200 * eb)) : Q) < ((up (ceiling201 * eb)) : Q) ∧
    (((4 * sqTier201) * eb) : Q) > (((2 * (up (tierWidth201 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling201 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier202 : Q := 25857663796760460853508672665825090108434963908830779154450526647787838854549219
theorem dTier202Bracket :
    ((((dTier202 - 2) ^ 3) * mb) : Q) < (((degree202 ^ 3) * nb) : Q) ∧
    (((degree202 ^ 3) * nb) : Q) ≤ (((dTier202 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier202 / 2))) + 1) : Q) = (dTier202 : Q) := by decide +kernel

def sqTier202 : Q := 5085043146007756427550734149036927396867
theorem sqrtTier202 :
    ((sqTier202 ^ 2) : Q) ≤ (dTier202 : Q) ∧
    (dTier202 : Q) < (((sqTier202 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier202 :
    ((2 * (((((nb / dTier202) + ((4 * sqTier202) * eb)) + (dTier202 * (up (tierWidth202 * eb)))) + (32 * mb)) + dTier202)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling202 * eb)) + 2) : Q) < ((nb / dTier202) : Q) ∧
    (((4 * sqTier202) * eb) : Q) < ((nb / dTier202) : Q) ∧
    ((((degree202 * (((((nb / dTier202) + ((4 * sqTier202) * eb)) + (dTier202 * (up (tierWidth202 * eb)))) + (32 * mb)) + dTier202)) / ((3 * dTier202) * (up (1 * eb)))) + (((1 / ((3 * degree202) * b)) * (1 + (((up (tierWidth202 * eb)) + 1) / ((nb / dTier202) - 2)))) / ceiling201)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth202 * eb))) - (up (ceiling202 * eb))) - (up ((j + xi) * ((dTier202 * mb) / degree202)))) : Q) ≥ ((xi * ((dTier202 * mb) / degree202)) : Q) ∧
    ((15 * ((nb / dTier202) + (dTier202 * ((up (tierWidth202 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier202) + (3 * (up (tierWidth202 * eb)))) + (up (ceiling202 * eb)))) + (32 * dTier202)) : Q) ∧
    ((up (tierWidth202 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth202 * eb))) : Q) > ((up (ceiling202 * eb)) : Q) ∧
    ((up (ceiling201 * eb)) : Q) < ((up (ceiling202 * eb)) : Q) ∧
    (((4 * sqTier202) * eb) : Q) > (((2 * (up (tierWidth202 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling202 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier203 : Q := 25752959465078086804027273696579062404384304154305768206909264309318612910423527
theorem dTier203Bracket :
    ((((dTier203 - 2) ^ 3) * mb) : Q) < (((degree203 ^ 3) * nb) : Q) ∧
    (((degree203 ^ 3) * nb) : Q) ≤ (((dTier203 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier203 / 2))) + 1) : Q) = (dTier203 : Q) := by decide +kernel

def sqTier203 : Q := 5074737378926922047232696148294455624450
theorem sqrtTier203 :
    ((sqTier203 ^ 2) : Q) ≤ (dTier203 : Q) ∧
    (dTier203 : Q) < (((sqTier203 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier203 :
    ((2 * (((((nb / dTier203) + ((4 * sqTier203) * eb)) + (dTier203 * (up (tierWidth203 * eb)))) + (32 * mb)) + dTier203)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling203 * eb)) + 2) : Q) < ((nb / dTier203) : Q) ∧
    (((4 * sqTier203) * eb) : Q) < ((nb / dTier203) : Q) ∧
    ((((degree203 * (((((nb / dTier203) + ((4 * sqTier203) * eb)) + (dTier203 * (up (tierWidth203 * eb)))) + (32 * mb)) + dTier203)) / ((3 * dTier203) * (up (1 * eb)))) + (((1 / ((3 * degree203) * b)) * (1 + (((up (tierWidth203 * eb)) + 1) / ((nb / dTier203) - 2)))) / ceiling202)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth203 * eb))) - (up (ceiling203 * eb))) - (up ((j + xi) * ((dTier203 * mb) / degree203)))) : Q) ≥ ((xi * ((dTier203 * mb) / degree203)) : Q) ∧
    ((15 * ((nb / dTier203) + (dTier203 * ((up (tierWidth203 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier203) + (3 * (up (tierWidth203 * eb)))) + (up (ceiling203 * eb)))) + (32 * dTier203)) : Q) ∧
    ((up (tierWidth203 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth203 * eb))) : Q) > ((up (ceiling203 * eb)) : Q) ∧
    ((up (ceiling202 * eb)) : Q) < ((up (ceiling203 * eb)) : Q) ∧
    (((4 * sqTier203) * eb) : Q) > (((2 * (up (tierWidth203 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling203 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier204 : Q := 25659128174105013319890528699882504001083623883831523744117354955467956874848355
theorem dTier204Bracket :
    ((((dTier204 - 2) ^ 3) * mb) : Q) < (((degree204 ^ 3) * nb) : Q) ∧
    (((degree204 ^ 3) * nb) : Q) ≤ (((dTier204 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier204 / 2))) + 1) : Q) = (dTier204 : Q) := by decide +kernel

def sqTier204 : Q := 5065484001959241537042847366550608485930
theorem sqrtTier204 :
    ((sqTier204 ^ 2) : Q) ≤ (dTier204 : Q) ∧
    (dTier204 : Q) < (((sqTier204 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier204 :
    ((2 * (((((nb / dTier204) + ((4 * sqTier204) * eb)) + (dTier204 * (up (tierWidth204 * eb)))) + (32 * mb)) + dTier204)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling204 * eb)) + 2) : Q) < ((nb / dTier204) : Q) ∧
    (((4 * sqTier204) * eb) : Q) < ((nb / dTier204) : Q) ∧
    ((((degree204 * (((((nb / dTier204) + ((4 * sqTier204) * eb)) + (dTier204 * (up (tierWidth204 * eb)))) + (32 * mb)) + dTier204)) / ((3 * dTier204) * (up (1 * eb)))) + (((1 / ((3 * degree204) * b)) * (1 + (((up (tierWidth204 * eb)) + 1) / ((nb / dTier204) - 2)))) / ceiling203)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth204 * eb))) - (up (ceiling204 * eb))) - (up ((j + xi) * ((dTier204 * mb) / degree204)))) : Q) ≥ ((xi * ((dTier204 * mb) / degree204)) : Q) ∧
    ((15 * ((nb / dTier204) + (dTier204 * ((up (tierWidth204 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier204) + (3 * (up (tierWidth204 * eb)))) + (up (ceiling204 * eb)))) + (32 * dTier204)) : Q) ∧
    ((up (tierWidth204 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth204 * eb))) : Q) > ((up (ceiling204 * eb)) : Q) ∧
    ((up (ceiling203 * eb)) : Q) < ((up (ceiling204 * eb)) : Q) ∧
    (((4 * sqTier204) * eb) : Q) > (((2 * (up (tierWidth204 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling204 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier205 : Q := 25575724044336335882219579065545361921584737743868714915978797970553808028979811
theorem dTier205Bracket :
    ((((dTier205 - 2) ^ 3) * mb) : Q) < (((degree205 ^ 3) * nb) : Q) ∧
    (((degree205 ^ 3) * nb) : Q) ≤ (((dTier205 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier205 / 2))) + 1) : Q) = (dTier205 : Q) := by decide +kernel

def sqTier205 : Q := 5057244708765469249034570930468786399115
theorem sqrtTier205 :
    ((sqTier205 ^ 2) : Q) ≤ (dTier205 : Q) ∧
    (dTier205 : Q) < (((sqTier205 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier205 :
    ((2 * (((((nb / dTier205) + ((4 * sqTier205) * eb)) + (dTier205 * (up (tierWidth205 * eb)))) + (32 * mb)) + dTier205)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling205 * eb)) + 2) : Q) < ((nb / dTier205) : Q) ∧
    (((4 * sqTier205) * eb) : Q) < ((nb / dTier205) : Q) ∧
    ((((degree205 * (((((nb / dTier205) + ((4 * sqTier205) * eb)) + (dTier205 * (up (tierWidth205 * eb)))) + (32 * mb)) + dTier205)) / ((3 * dTier205) * (up (1 * eb)))) + (((1 / ((3 * degree205) * b)) * (1 + (((up (tierWidth205 * eb)) + 1) / ((nb / dTier205) - 2)))) / ceiling204)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth205 * eb))) - (up (ceiling205 * eb))) - (up ((j + xi) * ((dTier205 * mb) / degree205)))) : Q) ≥ ((xi * ((dTier205 * mb) / degree205)) : Q) ∧
    ((15 * ((nb / dTier205) + (dTier205 * ((up (tierWidth205 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier205) + (3 * (up (tierWidth205 * eb)))) + (up (ceiling205 * eb)))) + (32 * dTier205)) : Q) ∧
    ((up (tierWidth205 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth205 * eb))) : Q) > ((up (ceiling205 * eb)) : Q) ∧
    ((up (ceiling204 * eb)) : Q) < ((up (ceiling205 * eb)) : Q) ∧
    (((4 * sqTier205) * eb) : Q) > (((2 * (up (tierWidth205 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling205 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier206 : Q := 25502124257350252964001814546256637877775217079999770595624274157480210149377107
theorem dTier206Bracket :
    ((((dTier206 - 2) ^ 3) * mb) : Q) < (((degree206 ^ 3) * nb) : Q) ∧
    (((degree206 ^ 3) * nb) : Q) ≤ (((dTier206 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier206 / 2))) + 1) : Q) = (dTier206 : Q) := by decide +kernel

def sqTier206 : Q := 5049962797620419397776495571787010180555
theorem sqrtTier206 :
    ((sqTier206 ^ 2) : Q) ≤ (dTier206 : Q) ∧
    (dTier206 : Q) < (((sqTier206 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier206 :
    ((2 * (((((nb / dTier206) + ((4 * sqTier206) * eb)) + (dTier206 * (up (tierWidth206 * eb)))) + (32 * mb)) + dTier206)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling206 * eb)) + 2) : Q) < ((nb / dTier206) : Q) ∧
    (((4 * sqTier206) * eb) : Q) < ((nb / dTier206) : Q) ∧
    ((((degree206 * (((((nb / dTier206) + ((4 * sqTier206) * eb)) + (dTier206 * (up (tierWidth206 * eb)))) + (32 * mb)) + dTier206)) / ((3 * dTier206) * (up (1 * eb)))) + (((1 / ((3 * degree206) * b)) * (1 + (((up (tierWidth206 * eb)) + 1) / ((nb / dTier206) - 2)))) / ceiling205)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth206 * eb))) - (up (ceiling206 * eb))) - (up ((j + xi) * ((dTier206 * mb) / degree206)))) : Q) ≥ ((xi * ((dTier206 * mb) / degree206)) : Q) ∧
    ((15 * ((nb / dTier206) + (dTier206 * ((up (tierWidth206 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier206) + (3 * (up (tierWidth206 * eb)))) + (up (ceiling206 * eb)))) + (32 * dTier206)) : Q) ∧
    ((up (tierWidth206 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth206 * eb))) : Q) > ((up (ceiling206 * eb)) : Q) ∧
    ((up (ceiling205 * eb)) : Q) < ((up (ceiling206 * eb)) : Q) ∧
    (((4 * sqTier206) * eb) : Q) > (((2 * (up (tierWidth206 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling206 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier207 : Q := 25437590952707726451120817039223790218722131492016604559297652489563099004970403
theorem dTier207Bracket :
    ((((dTier207 - 2) ^ 3) * mb) : Q) < (((degree207 ^ 3) * nb) : Q) ∧
    (((degree207 ^ 3) * nb) : Q) ≤ (((dTier207 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier207 / 2))) + 1) : Q) = (dTier207 : Q) := by decide +kernel

def sqTier207 : Q := 5043569267166628936088036067898614964146
theorem sqrtTier207 :
    ((sqTier207 ^ 2) : Q) ≤ (dTier207 : Q) ∧
    (dTier207 : Q) < (((sqTier207 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier207 :
    ((2 * (((((nb / dTier207) + ((4 * sqTier207) * eb)) + (dTier207 * (up (tierWidth207 * eb)))) + (32 * mb)) + dTier207)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling207 * eb)) + 2) : Q) < ((nb / dTier207) : Q) ∧
    (((4 * sqTier207) * eb) : Q) < ((nb / dTier207) : Q) ∧
    ((((degree207 * (((((nb / dTier207) + ((4 * sqTier207) * eb)) + (dTier207 * (up (tierWidth207 * eb)))) + (32 * mb)) + dTier207)) / ((3 * dTier207) * (up (1 * eb)))) + (((1 / ((3 * degree207) * b)) * (1 + (((up (tierWidth207 * eb)) + 1) / ((nb / dTier207) - 2)))) / ceiling206)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth207 * eb))) - (up (ceiling207 * eb))) - (up ((j + xi) * ((dTier207 * mb) / degree207)))) : Q) ≥ ((xi * ((dTier207 * mb) / degree207)) : Q) ∧
    ((15 * ((nb / dTier207) + (dTier207 * ((up (tierWidth207 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier207) + (3 * (up (tierWidth207 * eb)))) + (up (ceiling207 * eb)))) + (32 * dTier207)) : Q) ∧
    ((up (tierWidth207 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth207 * eb))) : Q) > ((up (ceiling207 * eb)) : Q) ∧
    ((up (ceiling206 * eb)) : Q) < ((up (ceiling207 * eb)) : Q) ∧
    (((4 * sqTier207) * eb) : Q) > (((2 * (up (tierWidth207 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling207 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier208 : Q := 25381324271527723049308926011282161971542107802452087002070911706270428880625015
theorem dTier208Bracket :
    ((((dTier208 - 2) ^ 3) * mb) : Q) < (((degree208 ^ 3) * nb) : Q) ∧
    (((degree208 ^ 3) * nb) : Q) ≤ (((dTier208 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier208 / 2))) + 1) : Q) = (dTier208 : Q) := by decide +kernel

def sqTier208 : Q := 5037988117446062719455790457315390562379
theorem sqrtTier208 :
    ((sqTier208 ^ 2) : Q) ≤ (dTier208 : Q) ∧
    (dTier208 : Q) < (((sqTier208 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier208 :
    ((2 * (((((nb / dTier208) + ((4 * sqTier208) * eb)) + (dTier208 * (up (tierWidth208 * eb)))) + (32 * mb)) + dTier208)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling208 * eb)) + 2) : Q) < ((nb / dTier208) : Q) ∧
    (((4 * sqTier208) * eb) : Q) < ((nb / dTier208) : Q) ∧
    ((((degree208 * (((((nb / dTier208) + ((4 * sqTier208) * eb)) + (dTier208 * (up (tierWidth208 * eb)))) + (32 * mb)) + dTier208)) / ((3 * dTier208) * (up (1 * eb)))) + (((1 / ((3 * degree208) * b)) * (1 + (((up (tierWidth208 * eb)) + 1) / ((nb / dTier208) - 2)))) / ceiling207)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth208 * eb))) - (up (ceiling208 * eb))) - (up ((j + xi) * ((dTier208 * mb) / degree208)))) : Q) ≥ ((xi * ((dTier208 * mb) / degree208)) : Q) ∧
    ((15 * ((nb / dTier208) + (dTier208 * ((up (tierWidth208 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier208) + (3 * (up (tierWidth208 * eb)))) + (up (ceiling208 * eb)))) + (32 * dTier208)) : Q) ∧
    ((up (tierWidth208 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth208 * eb))) : Q) > ((up (ceiling208 * eb)) : Q) ∧
    ((up (ceiling207 * eb)) : Q) < ((up (ceiling208 * eb)) : Q) ∧
    (((4 * sqTier208) * eb) : Q) > (((2 * (up (tierWidth208 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling208 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier209 : Q := 25332505085876497704266345796483283183173703279725241694263211136690066397332955
theorem dTier209Bracket :
    ((((dTier209 - 2) ^ 3) * mb) : Q) < (((degree209 ^ 3) * nb) : Q) ∧
    (((degree209 ^ 3) * nb) : Q) ≤ (((dTier209 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier209 / 2))) + 1) : Q) = (dTier209 : Q) := by decide +kernel

def sqTier209 : Q := 5033140678132938666516711368128785072966
theorem sqrtTier209 :
    ((sqTier209 ^ 2) : Q) ≤ (dTier209 : Q) ∧
    (dTier209 : Q) < (((sqTier209 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier209 :
    ((2 * (((((nb / dTier209) + ((4 * sqTier209) * eb)) + (dTier209 * (up (tierWidth209 * eb)))) + (32 * mb)) + dTier209)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling209 * eb)) + 2) : Q) < ((nb / dTier209) : Q) ∧
    (((4 * sqTier209) * eb) : Q) < ((nb / dTier209) : Q) ∧
    ((((degree209 * (((((nb / dTier209) + ((4 * sqTier209) * eb)) + (dTier209 * (up (tierWidth209 * eb)))) + (32 * mb)) + dTier209)) / ((3 * dTier209) * (up (1 * eb)))) + (((1 / ((3 * degree209) * b)) * (1 + (((up (tierWidth209 * eb)) + 1) / ((nb / dTier209) - 2)))) / ceiling208)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth209 * eb))) - (up (ceiling209 * eb))) - (up ((j + xi) * ((dTier209 * mb) / degree209)))) : Q) ≥ ((xi * ((dTier209 * mb) / degree209)) : Q) ∧
    ((15 * ((nb / dTier209) + (dTier209 * ((up (tierWidth209 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier209) + (3 * (up (tierWidth209 * eb)))) + (up (ceiling209 * eb)))) + (32 * dTier209)) : Q) ∧
    ((up (tierWidth209 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth209 * eb))) : Q) > ((up (ceiling209 * eb)) : Q) ∧
    ((up (ceiling208 * eb)) : Q) < ((up (ceiling209 * eb)) : Q) ∧
    (((4 * sqTier209) * eb) : Q) > (((2 * (up (tierWidth209 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling209 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier210 : Q := 25290327406067842736639834840609750813740279113655427776593077997965261051918899
theorem dTier210Bracket :
    ((((dTier210 - 2) ^ 3) * mb) : Q) < (((degree210 ^ 3) * nb) : Q) ∧
    (((degree210 ^ 3) * nb) : Q) ≤ (((dTier210 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier210 / 2))) + 1) : Q) = (dTier210 : Q) := by decide +kernel

def sqTier210 : Q := 5028948936514253644866933883433532666483
theorem sqrtTier210 :
    ((sqTier210 ^ 2) : Q) ≤ (dTier210 : Q) ∧
    (dTier210 : Q) < (((sqTier210 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier210 :
    ((2 * (((((nb / dTier210) + ((4 * sqTier210) * eb)) + (dTier210 * (up (tierWidth210 * eb)))) + (32 * mb)) + dTier210)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling210 * eb)) + 2) : Q) < ((nb / dTier210) : Q) ∧
    (((4 * sqTier210) * eb) : Q) < ((nb / dTier210) : Q) ∧
    ((((degree210 * (((((nb / dTier210) + ((4 * sqTier210) * eb)) + (dTier210 * (up (tierWidth210 * eb)))) + (32 * mb)) + dTier210)) / ((3 * dTier210) * (up (1 * eb)))) + (((1 / ((3 * degree210) * b)) * (1 + (((up (tierWidth210 * eb)) + 1) / ((nb / dTier210) - 2)))) / ceiling209)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth210 * eb))) - (up (ceiling210 * eb))) - (up ((j + xi) * ((dTier210 * mb) / degree210)))) : Q) ≥ ((xi * ((dTier210 * mb) / degree210)) : Q) ∧
    ((15 * ((nb / dTier210) + (dTier210 * ((up (tierWidth210 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier210) + (3 * (up (tierWidth210 * eb)))) + (up (ceiling210 * eb)))) + (32 * dTier210)) : Q) ∧
    ((up (tierWidth210 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth210 * eb))) : Q) > ((up (ceiling210 * eb)) : Q) ∧
    ((up (ceiling209 * eb)) : Q) < ((up (ceiling210 * eb)) : Q) ∧
    (((4 * sqTier210) * eb) : Q) > (((2 * (up (tierWidth210 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling210 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier211 : Q := 25254021390911162489753660456747908764441648567994816254313272782487848144133381
theorem dTier211Bracket :
    ((((dTier211 - 2) ^ 3) * mb) : Q) < (((degree211 ^ 3) * nb) : Q) ∧
    (((degree211 ^ 3) * nb) : Q) ≤ (((dTier211 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier211 / 2))) + 1) : Q) = (dTier211 : Q) := by decide +kernel

def sqTier211 : Q := 5025337937981003331855261549909651811743
theorem sqrtTier211 :
    ((sqTier211 ^ 2) : Q) ≤ (dTier211 : Q) ∧
    (dTier211 : Q) < (((sqTier211 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier211 :
    ((2 * (((((nb / dTier211) + ((4 * sqTier211) * eb)) + (dTier211 * (up (tierWidth211 * eb)))) + (32 * mb)) + dTier211)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling211 * eb)) + 2) : Q) < ((nb / dTier211) : Q) ∧
    (((4 * sqTier211) * eb) : Q) < ((nb / dTier211) : Q) ∧
    ((((degree211 * (((((nb / dTier211) + ((4 * sqTier211) * eb)) + (dTier211 * (up (tierWidth211 * eb)))) + (32 * mb)) + dTier211)) / ((3 * dTier211) * (up (1 * eb)))) + (((1 / ((3 * degree211) * b)) * (1 + (((up (tierWidth211 * eb)) + 1) / ((nb / dTier211) - 2)))) / ceiling210)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth211 * eb))) - (up (ceiling211 * eb))) - (up ((j + xi) * ((dTier211 * mb) / degree211)))) : Q) ≥ ((xi * ((dTier211 * mb) / degree211)) : Q) ∧
    ((15 * ((nb / dTier211) + (dTier211 * ((up (tierWidth211 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier211) + (3 * (up (tierWidth211 * eb)))) + (up (ceiling211 * eb)))) + (32 * dTier211)) : Q) ∧
    ((up (tierWidth211 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth211 * eb))) : Q) > ((up (ceiling211 * eb)) : Q) ∧
    ((up (ceiling210 * eb)) : Q) < ((up (ceiling211 * eb)) : Q) ∧
    (((4 * sqTier211) * eb) : Q) > (((2 * (up (tierWidth211 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling211 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier212 : Q := 25222868375091972857374869951874410372731318251754232723652643991825285341426539
theorem dTier212Bracket :
    ((((dTier212 - 2) ^ 3) * mb) : Q) < (((degree212 ^ 3) * nb) : Q) ∧
    (((degree212 ^ 3) * nb) : Q) ≤ (((dTier212 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier212 / 2))) + 1) : Q) = (dTier212 : Q) := by decide +kernel

def sqTier212 : Q := 5022237387369495187328780806833581834451
theorem sqrtTier212 :
    ((sqTier212 ^ 2) : Q) ≤ (dTier212 : Q) ∧
    (dTier212 : Q) < (((sqTier212 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier212 :
    ((2 * (((((nb / dTier212) + ((4 * sqTier212) * eb)) + (dTier212 * (up (tierWidth212 * eb)))) + (32 * mb)) + dTier212)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling212 * eb)) + 2) : Q) < ((nb / dTier212) : Q) ∧
    (((4 * sqTier212) * eb) : Q) < ((nb / dTier212) : Q) ∧
    ((((degree212 * (((((nb / dTier212) + ((4 * sqTier212) * eb)) + (dTier212 * (up (tierWidth212 * eb)))) + (32 * mb)) + dTier212)) / ((3 * dTier212) * (up (1 * eb)))) + (((1 / ((3 * degree212) * b)) * (1 + (((up (tierWidth212 * eb)) + 1) / ((nb / dTier212) - 2)))) / ceiling211)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth212 * eb))) - (up (ceiling212 * eb))) - (up ((j + xi) * ((dTier212 * mb) / degree212)))) : Q) ≥ ((xi * ((dTier212 * mb) / degree212)) : Q) ∧
    ((15 * ((nb / dTier212) + (dTier212 * ((up (tierWidth212 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier212) + (3 * (up (tierWidth212 * eb)))) + (up (ceiling212 * eb)))) + (32 * dTier212)) : Q) ∧
    ((up (tierWidth212 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth212 * eb))) : Q) > ((up (ceiling212 * eb)) : Q) ∧
    ((up (ceiling211 * eb)) : Q) < ((up (ceiling212 * eb)) : Q) ∧
    (((4 * sqTier212) * eb) : Q) > (((2 * (up (tierWidth212 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling212 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier213 : Q := 25196209487460644025385133847676996886893864092294156592329619893255083828217651
theorem dTier213Bracket :
    ((((dTier213 - 2) ^ 3) * mb) : Q) < (((degree213 ^ 3) * nb) : Q) ∧
    (((degree213 ^ 3) * nb) : Q) ≤ (((dTier213 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier213 / 2))) + 1) : Q) = (dTier213 : Q) := by decide +kernel

def sqTier213 : Q := 5019582600920184481528244436861303254544
theorem sqrtTier213 :
    ((sqTier213 ^ 2) : Q) ≤ (dTier213 : Q) ∧
    (dTier213 : Q) < (((sqTier213 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier213 :
    ((2 * (((((nb / dTier213) + ((4 * sqTier213) * eb)) + (dTier213 * (up (tierWidth213 * eb)))) + (32 * mb)) + dTier213)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling213 * eb)) + 2) : Q) < ((nb / dTier213) : Q) ∧
    (((4 * sqTier213) * eb) : Q) < ((nb / dTier213) : Q) ∧
    ((((degree213 * (((((nb / dTier213) + ((4 * sqTier213) * eb)) + (dTier213 * (up (tierWidth213 * eb)))) + (32 * mb)) + dTier213)) / ((3 * dTier213) * (up (1 * eb)))) + (((1 / ((3 * degree213) * b)) * (1 + (((up (tierWidth213 * eb)) + 1) / ((nb / dTier213) - 2)))) / ceiling212)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth213 * eb))) - (up (ceiling213 * eb))) - (up ((j + xi) * ((dTier213 * mb) / degree213)))) : Q) ≥ ((xi * ((dTier213 * mb) / degree213)) : Q) ∧
    ((15 * ((nb / dTier213) + (dTier213 * ((up (tierWidth213 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier213) + (3 * (up (tierWidth213 * eb)))) + (up (ceiling213 * eb)))) + (32 * dTier213)) : Q) ∧
    ((up (tierWidth213 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth213 * eb))) : Q) > ((up (ceiling213 * eb)) : Q) ∧
    ((up (ceiling212 * eb)) : Q) < ((up (ceiling213 * eb)) : Q) ∧
    (((4 * sqTier213) * eb) : Q) > (((2 * (up (tierWidth213 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling213 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier214 : Q := 25173449378401491168344122615757601221585067740566958624291787185329340137579293
theorem dTier214Bracket :
    ((((dTier214 - 2) ^ 3) * mb) : Q) < (((degree214 ^ 3) * nb) : Q) ∧
    (((degree214 ^ 3) * nb) : Q) ≤ (((dTier214 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier214 / 2))) + 1) : Q) = (dTier214 : Q) := by decide +kernel

def sqTier214 : Q := 5017314957066328237816835462082165887406
theorem sqrtTier214 :
    ((sqTier214 ^ 2) : Q) ≤ (dTier214 : Q) ∧
    (dTier214 : Q) < (((sqTier214 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier214 :
    ((2 * (((((nb / dTier214) + ((4 * sqTier214) * eb)) + (dTier214 * (up (tierWidth214 * eb)))) + (32 * mb)) + dTier214)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling214 * eb)) + 2) : Q) < ((nb / dTier214) : Q) ∧
    (((4 * sqTier214) * eb) : Q) < ((nb / dTier214) : Q) ∧
    ((((degree214 * (((((nb / dTier214) + ((4 * sqTier214) * eb)) + (dTier214 * (up (tierWidth214 * eb)))) + (32 * mb)) + dTier214)) / ((3 * dTier214) * (up (1 * eb)))) + (((1 / ((3 * degree214) * b)) * (1 + (((up (tierWidth214 * eb)) + 1) / ((nb / dTier214) - 2)))) / ceiling213)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth214 * eb))) - (up (ceiling214 * eb))) - (up ((j + xi) * ((dTier214 * mb) / degree214)))) : Q) ≥ ((xi * ((dTier214 * mb) / degree214)) : Q) ∧
    ((15 * ((nb / dTier214) + (dTier214 * ((up (tierWidth214 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier214) + (3 * (up (tierWidth214 * eb)))) + (up (ceiling214 * eb)))) + (32 * dTier214)) : Q) ∧
    ((up (tierWidth214 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth214 * eb))) : Q) > ((up (ceiling214 * eb)) : Q) ∧
    ((up (ceiling213 * eb)) : Q) < ((up (ceiling214 * eb)) : Q) ∧
    (((4 * sqTier214) * eb) : Q) > (((2 * (up (tierWidth214 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling214 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dTier215 : Q := 25154056398562821248082139580213857442908245936846495669290493446779528473063279
theorem dTier215Bracket :
    ((((dTier215 - 2) ^ 3) * mb) : Q) < (((degree215 ^ 3) * nb) : Q) ∧
    (((degree215 ^ 3) * nb) : Q) ≤ (((dTier215 ^ 3) * mb) : Q) ∧
    (((2 * (down (dTier215 / 2))) + 1) : Q) = (dTier215 : Q) := by decide +kernel

def sqTier215 : Q := 5015381979327479025598550234373572278931
theorem sqrtTier215 :
    ((sqTier215 ^ 2) : Q) ≤ (dTier215 : Q) ∧
    (dTier215 : Q) < (((sqTier215 + 1) ^ 2) : Q) := by decide +kernel

theorem roundedTier215 :
    ((2 * (((((nb / dTier215) + ((4 * sqTier215) * eb)) + (dTier215 * (up (tierWidth215 * eb)))) + (32 * mb)) + dTier215)) : Q) < ((nb - 1) : Q) ∧
    (((up (ceiling215 * eb)) + 2) : Q) < ((nb / dTier215) : Q) ∧
    (((4 * sqTier215) * eb) : Q) < ((nb / dTier215) : Q) ∧
    ((((degree215 * (((((nb / dTier215) + ((4 * sqTier215) * eb)) + (dTier215 * (up (tierWidth215 * eb)))) + (32 * mb)) + dTier215)) / ((3 * dTier215) * (up (1 * eb)))) + (((1 / ((3 * degree215) * b)) * (1 + (((up (tierWidth215 * eb)) + 1) / ((nb / dTier215) - 2)))) / ceiling214)) : Q) < ((j + (xi / 4)) : Q) ∧
    ((((2 * (up (tierWidth215 * eb))) - (up (ceiling215 * eb))) - (up ((j + xi) * ((dTier215 * mb) / degree215)))) : Q) ≥ ((xi * ((dTier215 * mb) / degree215)) : Q) ∧
    ((15 * ((nb / dTier215) + (dTier215 * ((up (tierWidth215 * eb)) - 1)))) : Q) > (((33 * (((nb / dTier215) + (3 * (up (tierWidth215 * eb)))) + (up (ceiling215 * eb)))) + (32 * dTier215)) : Q) ∧
    ((up (tierWidth215 * eb)) : Q) > ((eb + 6) : Q) ∧
    ((2 * (up (tierWidth215 * eb))) : Q) > ((up (ceiling215 * eb)) : Q) ∧
    ((up (ceiling214 * eb)) : Q) < ((up (ceiling215 * eb)) : Q) ∧
    (((4 * sqTier215) * eb) : Q) > (((2 * (up (tierWidth215 * eb))) + (20 * mb)) : Q) ∧
    ((2 * (up (ceiling215 * eb))) : Q) < ((nb - 1) : Q) := by decide +kernel

def dBank1 : Q := 24198716512053538569221256507402712433896752233438746264646865127544241357473651
theorem dBank1Bracket :
    ((((dBank1 - 2) ^ 3) * mb) : Q) < (((bridgeDegree1 ^ 3) * nb) : Q) ∧
    (((bridgeDegree1 ^ 3) * nb) : Q) ≤ (((dBank1 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank1 / 2))) + 1) : Q) = (dBank1 : Q) := by decide +kernel

def sqBank1 : Q := 4919219095756311052623409335977378640020
theorem sqrtBank1 :
    ((sqBank1 ^ 2) : Q) ≤ (dBank1 : Q) ∧
    (dBank1 : Q) < (((sqBank1 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank1Capacity :
    (((4 * sqBank1) * eb) : Q) > ((((3 * (up (bridgeHeight1 * eb))) + (2 * (up (entryWidth1 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight1 * eb)) : Q) < ((up (ceiling215 * eb)) : Q) ∧
    ((up (ceiling215 * eb)) : Q) < ((up (bridgeParent1 * eb)) : Q) ∧
    (((up (bridgeParent1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1entry :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (entryWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (bridgeHeight1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (entryWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling215)) : Q) < ((entry1Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth1 * eb))) - ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb)))) - (up ((entry1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (entryWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (entryWidth1 * eb)))) + ((up (bridgeParent1 * eb)) + (up (bridgeHeight1 * eb))))) + (32 * dBank1)) : Q) ∧
    ((up (entryWidth1 * eb)) : Q) > (((max (up (bridgeParent1 * eb)) (up (bridgeHeight1 * eb))) + 6) : Q) ∧
    (((up (entryWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

theorem roundedBank1cleanup :
    ((2 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight1 * eb)) + 2) : Q) < ((nb / dBank1) : Q) ∧
    (((4 * sqBank1) * eb) : Q) < ((nb / dBank1) : Q) ∧
    ((((bridgeDegree1 * (((((nb / dBank1) + ((4 * sqBank1) * eb)) + (dBank1 * (up (cleanWidth1 * eb)))) + (32 * mb)) + dBank1)) / ((3 * dBank1) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree1) * b)) * (1 + (((up (cleanWidth1 * eb)) + 1) / ((nb / dBank1) - 2)))) / ceiling215)) : Q) < ((cleanup1Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth1 * eb))) - (up (bridgeHeight1 * eb))) - (up ((cleanup1Joint + xi) * ((dBank1 * mb) / bridgeDegree1)))) : Q) ≥ ((xi * ((dBank1 * mb) / bridgeDegree1)) : Q) ∧
    ((15 * ((nb / dBank1) + (dBank1 * ((up (cleanWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank1) + (3 * (up (cleanWidth1 * eb)))) + (up (bridgeHeight1 * eb)))) + (32 * dBank1)) : Q) ∧
    ((up (cleanWidth1 * eb)) : Q) > (((max (up (bridgeHeight1 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth1 * eb)) + 3) : Q) < ((nb / dBank1) : Q) := by decide +kernel

def dBank2 : Q := 22354425722608922145603891061696140548231254366401119874292707065059713749826999
theorem dBank2Bracket :
    ((((dBank2 - 2) ^ 3) * mb) : Q) < (((bridgeDegree2 ^ 3) * nb) : Q) ∧
    (((bridgeDegree2 ^ 3) * nb) : Q) ≤ (((dBank2 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank2 / 2))) + 1) : Q) = (dBank2 : Q) := by decide +kernel

def sqBank2 : Q := 4728046713243104384969809764198134634699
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

def dBank3 : Q := 20084529366369394239613287436211128996642949299277887393856820218924910540415737
theorem dBank3Bracket :
    ((((dBank3 - 2) ^ 3) * mb) : Q) < (((bridgeDegree3 ^ 3) * nb) : Q) ∧
    (((bridgeDegree3 ^ 3) * nb) : Q) ≤ (((dBank3 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank3 / 2))) + 1) : Q) = (dBank3 : Q) := by decide +kernel

def sqBank3 : Q := 4481576660771228427343078646463346524326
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

def dBank4 : Q := 18584776416711134730298067183658532078629247737071465933568823552728701277054723
theorem dBank4Bracket :
    ((((dBank4 - 2) ^ 3) * mb) : Q) < (((bridgeDegree4 ^ 3) * nb) : Q) ∧
    (((bridgeDegree4 ^ 3) * nb) : Q) ≤ (((dBank4 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank4 / 2))) + 1) : Q) = (dBank4 : Q) := by decide +kernel

def sqBank4 : Q := 4311006427356741337928281729452368498894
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

def dBank5 : Q := 17956501532394836827747096537318930667028913298849856943448176300673532531592677
theorem dBank5Bracket :
    ((((dBank5 - 2) ^ 3) * mb) : Q) < (((bridgeDegree5 ^ 3) * nb) : Q) ∧
    (((bridgeDegree5 ^ 3) * nb) : Q) ≤ (((dBank5 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank5 / 2))) + 1) : Q) = (dBank5 : Q) := by decide +kernel

def sqBank5 : Q := 4237511242745538348142424716754060635825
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

def dBank6 : Q := 17611963692608479913444951344164955699377116994018652013382014904385214187307039
theorem dBank6Bracket :
    ((((dBank6 - 2) ^ 3) * mb) : Q) < (((bridgeDegree6 ^ 3) * nb) : Q) ∧
    (((bridgeDegree6 ^ 3) * nb) : Q) ≤ (((dBank6 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank6 / 2))) + 1) : Q) = (dBank6 : Q) := by decide +kernel

def sqBank6 : Q := 4196661017119262149167613825877525900753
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

def dBank7 : Q := 17392104884480043104072379651914829282043840918019113136361331583797099717332419
theorem dBank7Bracket :
    ((((dBank7 - 2) ^ 3) * mb) : Q) < (((bridgeDegree7 ^ 3) * nb) : Q) ∧
    (((bridgeDegree7 ^ 3) * nb) : Q) ≤ (((dBank7 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank7 / 2))) + 1) : Q) = (dBank7 : Q) := by decide +kernel

def sqBank7 : Q := 4170384261010014302980830207680787789312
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

def dBank8 : Q := 17254802223707293878938059738778465681189765690451571605908022230874590634095363
theorem dBank8Bracket :
    ((((dBank8 - 2) ^ 3) * mb) : Q) < (((bridgeDegree8 ^ 3) * nb) : Q) ∧
    (((bridgeDegree8 ^ 3) * nb) : Q) ≤ (((dBank8 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank8 / 2))) + 1) : Q) = (dBank8 : Q) := by decide +kernel

def sqBank8 : Q := 4153890011026687485387218106206877693521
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

def dBank9 : Q := 17207921169867229421804036486295613127065522509631922404116351320276132232981291
theorem dBank9Bracket :
    ((((dBank9 - 2) ^ 3) * mb) : Q) < (((bridgeDegree9 ^ 3) * nb) : Q) ∧
    (((bridgeDegree9 ^ 3) * nb) : Q) ≤ (((dBank9 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank9 / 2))) + 1) : Q) = (dBank9 : Q) := by decide +kernel

def sqBank9 : Q := 4148243142568577720254657611668707417169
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

def dBank10 : Q := 17192245243975846643813619393387843158124249527837726468927698536879215412555099
theorem dBank10Bracket :
    ((((dBank10 - 2) ^ 3) * mb) : Q) < (((bridgeDegree10 ^ 3) * nb) : Q) ∧
    (((bridgeDegree10 ^ 3) * nb) : Q) ≤ (((dBank10 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank10 / 2))) + 1) : Q) = (dBank10 : Q) := by decide +kernel

def sqBank10 : Q := 4146353246405309187162456232291496393917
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

def dBank11 : Q := 17187040694132210624120724459884512362926791141824598489615959189533153155802021
theorem dBank11Bracket :
    ((((dBank11 - 2) ^ 3) * mb) : Q) < (((bridgeDegree11 ^ 3) * nb) : Q) ∧
    (((bridgeDegree11 ^ 3) * nb) : Q) ≤ (((dBank11 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank11 / 2))) + 1) : Q) = (dBank11 : Q) := by decide +kernel

def sqBank11 : Q := 4145725593202257594896225482668035658687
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

def dBank12 : Q := 17185316830041734994910980778126038082655242633608224566451546207343985897414403
theorem dBank12Bracket :
    ((((dBank12 - 2) ^ 3) * mb) : Q) < (((bridgeDegree12 ^ 3) * nb) : Q) ∧
    (((bridgeDegree12 ^ 3) * nb) : Q) ≤ (((dBank12 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank12 / 2))) + 1) : Q) = (dBank12 : Q) := by decide +kernel

def sqBank12 : Q := 4145517679378744971909638914891623709313
theorem sqrtBank12 :
    ((sqBank12 ^ 2) : Q) ≤ (dBank12 : Q) ∧
    (dBank12 : Q) < (((sqBank12 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank12Capacity :
    (((4 * sqBank12) * eb) : Q) > ((((3 * (up (bridgeHeight12 * eb))) + (2 * (up (entryWidth12 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight12 * eb)) : Q) < ((up (bridgeParent11 * eb)) : Q) ∧
    ((up (bridgeParent11 * eb)) : Q) < ((up (bridgeParent12 * eb)) : Q) ∧
    (((up (bridgeParent12 * eb)) + 3) : Q) < ((nb / dBank12) : Q) := by decide +kernel

theorem roundedBank12entry :
    ((2 * (((((nb / dBank12) + ((4 * sqBank12) * eb)) + (dBank12 * (up (entryWidth12 * eb)))) + (32 * mb)) + dBank12)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent12 * eb)) + 2) : Q) < ((nb / dBank12) : Q) ∧
    (((4 * sqBank12) * eb) : Q) < ((nb / dBank12) : Q) ∧
    ((((bridgeDegree12 * (((((nb / dBank12) + ((4 * sqBank12) * eb)) + (dBank12 * (up (entryWidth12 * eb)))) + (32 * mb)) + dBank12)) / ((3 * dBank12) * (up (bridgeHeight12 * eb)))) + (((1 / ((3 * bridgeDegree12) * b)) * (1 + (((up (entryWidth12 * eb)) + 1) / ((nb / dBank12) - 2)))) / bridgeParent11)) : Q) < ((entry12Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth12 * eb))) - ((up (bridgeParent12 * eb)) + (up (bridgeHeight12 * eb)))) - (up ((entry12Joint + xi) * ((dBank12 * mb) / bridgeDegree12)))) : Q) ≥ ((xi * ((dBank12 * mb) / bridgeDegree12)) : Q) ∧
    ((15 * ((nb / dBank12) + (dBank12 * ((up (entryWidth12 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank12) + (3 * (up (entryWidth12 * eb)))) + ((up (bridgeParent12 * eb)) + (up (bridgeHeight12 * eb))))) + (32 * dBank12)) : Q) ∧
    ((up (entryWidth12 * eb)) : Q) > (((max (up (bridgeParent12 * eb)) (up (bridgeHeight12 * eb))) + 6) : Q) ∧
    (((up (entryWidth12 * eb)) + 3) : Q) < ((nb / dBank12) : Q) := by decide +kernel

theorem roundedBank12cleanup :
    ((2 * (((((nb / dBank12) + ((4 * sqBank12) * eb)) + (dBank12 * (up (cleanWidth12 * eb)))) + (32 * mb)) + dBank12)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight12 * eb)) + 2) : Q) < ((nb / dBank12) : Q) ∧
    (((4 * sqBank12) * eb) : Q) < ((nb / dBank12) : Q) ∧
    ((((bridgeDegree12 * (((((nb / dBank12) + ((4 * sqBank12) * eb)) + (dBank12 * (up (cleanWidth12 * eb)))) + (32 * mb)) + dBank12)) / ((3 * dBank12) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree12) * b)) * (1 + (((up (cleanWidth12 * eb)) + 1) / ((nb / dBank12) - 2)))) / bridgeParent11)) : Q) < ((cleanup12Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth12 * eb))) - (up (bridgeHeight12 * eb))) - (up ((cleanup12Joint + xi) * ((dBank12 * mb) / bridgeDegree12)))) : Q) ≥ ((xi * ((dBank12 * mb) / bridgeDegree12)) : Q) ∧
    ((15 * ((nb / dBank12) + (dBank12 * ((up (cleanWidth12 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank12) + (3 * (up (cleanWidth12 * eb)))) + (up (bridgeHeight12 * eb)))) + (32 * dBank12)) : Q) ∧
    ((up (cleanWidth12 * eb)) : Q) > (((max (up (bridgeHeight12 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth12 * eb)) + 3) : Q) < ((nb / dBank12) : Q) := by decide +kernel

def dBank13 : Q := 17184746296666388691901922859050702985711950847120519631014962714975737448483505
theorem dBank13Bracket :
    ((((dBank13 - 2) ^ 3) * mb) : Q) < (((bridgeDegree13 ^ 3) * nb) : Q) ∧
    (((bridgeDegree13 ^ 3) * nb) : Q) ≤ (((dBank13 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank13 / 2))) + 1) : Q) = (dBank13 : Q) := by decide +kernel

def sqBank13 : Q := 4145448865523055597578615374006353900183
theorem sqrtBank13 :
    ((sqBank13 ^ 2) : Q) ≤ (dBank13 : Q) ∧
    (dBank13 : Q) < (((sqBank13 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank13Capacity :
    (((4 * sqBank13) * eb) : Q) > ((((3 * (up (bridgeHeight13 * eb))) + (2 * (up (entryWidth13 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight13 * eb)) : Q) < ((up (bridgeParent12 * eb)) : Q) ∧
    ((up (bridgeParent12 * eb)) : Q) < ((up (bridgeParent13 * eb)) : Q) ∧
    (((up (bridgeParent13 * eb)) + 3) : Q) < ((nb / dBank13) : Q) := by decide +kernel

theorem roundedBank13entry :
    ((2 * (((((nb / dBank13) + ((4 * sqBank13) * eb)) + (dBank13 * (up (entryWidth13 * eb)))) + (32 * mb)) + dBank13)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent13 * eb)) + 2) : Q) < ((nb / dBank13) : Q) ∧
    (((4 * sqBank13) * eb) : Q) < ((nb / dBank13) : Q) ∧
    ((((bridgeDegree13 * (((((nb / dBank13) + ((4 * sqBank13) * eb)) + (dBank13 * (up (entryWidth13 * eb)))) + (32 * mb)) + dBank13)) / ((3 * dBank13) * (up (bridgeHeight13 * eb)))) + (((1 / ((3 * bridgeDegree13) * b)) * (1 + (((up (entryWidth13 * eb)) + 1) / ((nb / dBank13) - 2)))) / bridgeParent12)) : Q) < ((entry13Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth13 * eb))) - ((up (bridgeParent13 * eb)) + (up (bridgeHeight13 * eb)))) - (up ((entry13Joint + xi) * ((dBank13 * mb) / bridgeDegree13)))) : Q) ≥ ((xi * ((dBank13 * mb) / bridgeDegree13)) : Q) ∧
    ((15 * ((nb / dBank13) + (dBank13 * ((up (entryWidth13 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank13) + (3 * (up (entryWidth13 * eb)))) + ((up (bridgeParent13 * eb)) + (up (bridgeHeight13 * eb))))) + (32 * dBank13)) : Q) ∧
    ((up (entryWidth13 * eb)) : Q) > (((max (up (bridgeParent13 * eb)) (up (bridgeHeight13 * eb))) + 6) : Q) ∧
    (((up (entryWidth13 * eb)) + 3) : Q) < ((nb / dBank13) : Q) := by decide +kernel

theorem roundedBank13cleanup :
    ((2 * (((((nb / dBank13) + ((4 * sqBank13) * eb)) + (dBank13 * (up (cleanWidth13 * eb)))) + (32 * mb)) + dBank13)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight13 * eb)) + 2) : Q) < ((nb / dBank13) : Q) ∧
    (((4 * sqBank13) * eb) : Q) < ((nb / dBank13) : Q) ∧
    ((((bridgeDegree13 * (((((nb / dBank13) + ((4 * sqBank13) * eb)) + (dBank13 * (up (cleanWidth13 * eb)))) + (32 * mb)) + dBank13)) / ((3 * dBank13) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree13) * b)) * (1 + (((up (cleanWidth13 * eb)) + 1) / ((nb / dBank13) - 2)))) / bridgeParent12)) : Q) < ((cleanup13Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth13 * eb))) - (up (bridgeHeight13 * eb))) - (up ((cleanup13Joint + xi) * ((dBank13 * mb) / bridgeDegree13)))) : Q) ≥ ((xi * ((dBank13 * mb) / bridgeDegree13)) : Q) ∧
    ((15 * ((nb / dBank13) + (dBank13 * ((up (cleanWidth13 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank13) + (3 * (up (cleanWidth13 * eb)))) + (up (bridgeHeight13 * eb)))) + (32 * dBank13)) : Q) ∧
    ((up (cleanWidth13 * eb)) : Q) > (((max (up (bridgeHeight13 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth13 * eb)) + 3) : Q) < ((nb / dBank13) : Q) := by decide +kernel

def dBank14 : Q := 17184557521053103608761977456921457507860421234074271347262022834243719613529205
theorem dBank14Bracket :
    ((((dBank14 - 2) ^ 3) * mb) : Q) < (((bridgeDegree14 ^ 3) * nb) : Q) ∧
    (((bridgeDegree14 ^ 3) * nb) : Q) ≤ (((dBank14 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank14 / 2))) + 1) : Q) = (dBank14 : Q) := by decide +kernel

def sqBank14 : Q := 4145426096440883796733786824540106148114
theorem sqrtBank14 :
    ((sqBank14 ^ 2) : Q) ≤ (dBank14 : Q) ∧
    (dBank14 : Q) < (((sqBank14 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank14Capacity :
    (((4 * sqBank14) * eb) : Q) > ((((3 * (up (bridgeHeight14 * eb))) + (2 * (up (entryWidth14 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight14 * eb)) : Q) < ((up (bridgeParent13 * eb)) : Q) ∧
    ((up (bridgeParent13 * eb)) : Q) < ((up (bridgeParent14 * eb)) : Q) ∧
    (((up (bridgeParent14 * eb)) + 3) : Q) < ((nb / dBank14) : Q) := by decide +kernel

theorem roundedBank14entry :
    ((2 * (((((nb / dBank14) + ((4 * sqBank14) * eb)) + (dBank14 * (up (entryWidth14 * eb)))) + (32 * mb)) + dBank14)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent14 * eb)) + 2) : Q) < ((nb / dBank14) : Q) ∧
    (((4 * sqBank14) * eb) : Q) < ((nb / dBank14) : Q) ∧
    ((((bridgeDegree14 * (((((nb / dBank14) + ((4 * sqBank14) * eb)) + (dBank14 * (up (entryWidth14 * eb)))) + (32 * mb)) + dBank14)) / ((3 * dBank14) * (up (bridgeHeight14 * eb)))) + (((1 / ((3 * bridgeDegree14) * b)) * (1 + (((up (entryWidth14 * eb)) + 1) / ((nb / dBank14) - 2)))) / bridgeParent13)) : Q) < ((entry14Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth14 * eb))) - ((up (bridgeParent14 * eb)) + (up (bridgeHeight14 * eb)))) - (up ((entry14Joint + xi) * ((dBank14 * mb) / bridgeDegree14)))) : Q) ≥ ((xi * ((dBank14 * mb) / bridgeDegree14)) : Q) ∧
    ((15 * ((nb / dBank14) + (dBank14 * ((up (entryWidth14 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank14) + (3 * (up (entryWidth14 * eb)))) + ((up (bridgeParent14 * eb)) + (up (bridgeHeight14 * eb))))) + (32 * dBank14)) : Q) ∧
    ((up (entryWidth14 * eb)) : Q) > (((max (up (bridgeParent14 * eb)) (up (bridgeHeight14 * eb))) + 6) : Q) ∧
    (((up (entryWidth14 * eb)) + 3) : Q) < ((nb / dBank14) : Q) := by decide +kernel

theorem roundedBank14cleanup :
    ((2 * (((((nb / dBank14) + ((4 * sqBank14) * eb)) + (dBank14 * (up (cleanWidth14 * eb)))) + (32 * mb)) + dBank14)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight14 * eb)) + 2) : Q) < ((nb / dBank14) : Q) ∧
    (((4 * sqBank14) * eb) : Q) < ((nb / dBank14) : Q) ∧
    ((((bridgeDegree14 * (((((nb / dBank14) + ((4 * sqBank14) * eb)) + (dBank14 * (up (cleanWidth14 * eb)))) + (32 * mb)) + dBank14)) / ((3 * dBank14) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree14) * b)) * (1 + (((up (cleanWidth14 * eb)) + 1) / ((nb / dBank14) - 2)))) / bridgeParent13)) : Q) < ((cleanup14Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth14 * eb))) - (up (bridgeHeight14 * eb))) - (up ((cleanup14Joint + xi) * ((dBank14 * mb) / bridgeDegree14)))) : Q) ≥ ((xi * ((dBank14 * mb) / bridgeDegree14)) : Q) ∧
    ((15 * ((nb / dBank14) + (dBank14 * ((up (cleanWidth14 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank14) + (3 * (up (cleanWidth14 * eb)))) + (up (bridgeHeight14 * eb)))) + (32 * dBank14)) : Q) ∧
    ((up (cleanWidth14 * eb)) : Q) > (((max (up (bridgeHeight14 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth14 * eb)) + 3) : Q) < ((nb / dBank14) : Q) := by decide +kernel

def dBank15 : Q := 17184495065183022652923403156149119072249716437281151151883056104099360697894197
theorem dBank15Bracket :
    ((((dBank15 - 2) ^ 3) * mb) : Q) < (((bridgeDegree15 ^ 3) * nb) : Q) ∧
    (((bridgeDegree15 ^ 3) * nb) : Q) ≤ (((dBank15 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank15 / 2))) + 1) : Q) = (dBank15 : Q) := by decide +kernel

def sqBank15 : Q := 4145418563327836338177743439066966820050
theorem sqrtBank15 :
    ((sqBank15 ^ 2) : Q) ≤ (dBank15 : Q) ∧
    (dBank15 : Q) < (((sqBank15 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank15Capacity :
    (((4 * sqBank15) * eb) : Q) > ((((3 * (up (bridgeHeight15 * eb))) + (2 * (up (entryWidth15 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight15 * eb)) : Q) < ((up (bridgeParent14 * eb)) : Q) ∧
    ((up (bridgeParent14 * eb)) : Q) < ((up (bridgeParent15 * eb)) : Q) ∧
    (((up (bridgeParent15 * eb)) + 3) : Q) < ((nb / dBank15) : Q) := by decide +kernel

theorem roundedBank15entry :
    ((2 * (((((nb / dBank15) + ((4 * sqBank15) * eb)) + (dBank15 * (up (entryWidth15 * eb)))) + (32 * mb)) + dBank15)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent15 * eb)) + 2) : Q) < ((nb / dBank15) : Q) ∧
    (((4 * sqBank15) * eb) : Q) < ((nb / dBank15) : Q) ∧
    ((((bridgeDegree15 * (((((nb / dBank15) + ((4 * sqBank15) * eb)) + (dBank15 * (up (entryWidth15 * eb)))) + (32 * mb)) + dBank15)) / ((3 * dBank15) * (up (bridgeHeight15 * eb)))) + (((1 / ((3 * bridgeDegree15) * b)) * (1 + (((up (entryWidth15 * eb)) + 1) / ((nb / dBank15) - 2)))) / bridgeParent14)) : Q) < ((entry15Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth15 * eb))) - ((up (bridgeParent15 * eb)) + (up (bridgeHeight15 * eb)))) - (up ((entry15Joint + xi) * ((dBank15 * mb) / bridgeDegree15)))) : Q) ≥ ((xi * ((dBank15 * mb) / bridgeDegree15)) : Q) ∧
    ((15 * ((nb / dBank15) + (dBank15 * ((up (entryWidth15 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank15) + (3 * (up (entryWidth15 * eb)))) + ((up (bridgeParent15 * eb)) + (up (bridgeHeight15 * eb))))) + (32 * dBank15)) : Q) ∧
    ((up (entryWidth15 * eb)) : Q) > (((max (up (bridgeParent15 * eb)) (up (bridgeHeight15 * eb))) + 6) : Q) ∧
    (((up (entryWidth15 * eb)) + 3) : Q) < ((nb / dBank15) : Q) := by decide +kernel

theorem roundedBank15cleanup :
    ((2 * (((((nb / dBank15) + ((4 * sqBank15) * eb)) + (dBank15 * (up (cleanWidth15 * eb)))) + (32 * mb)) + dBank15)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight15 * eb)) + 2) : Q) < ((nb / dBank15) : Q) ∧
    (((4 * sqBank15) * eb) : Q) < ((nb / dBank15) : Q) ∧
    ((((bridgeDegree15 * (((((nb / dBank15) + ((4 * sqBank15) * eb)) + (dBank15 * (up (cleanWidth15 * eb)))) + (32 * mb)) + dBank15)) / ((3 * dBank15) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree15) * b)) * (1 + (((up (cleanWidth15 * eb)) + 1) / ((nb / dBank15) - 2)))) / bridgeParent14)) : Q) < ((cleanup15Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth15 * eb))) - (up (bridgeHeight15 * eb))) - (up ((cleanup15Joint + xi) * ((dBank15 * mb) / bridgeDegree15)))) : Q) ≥ ((xi * ((dBank15 * mb) / bridgeDegree15)) : Q) ∧
    ((15 * ((nb / dBank15) + (dBank15 * ((up (cleanWidth15 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank15) + (3 * (up (cleanWidth15 * eb)))) + (up (bridgeHeight15 * eb)))) + (32 * dBank15)) : Q) ∧
    ((up (cleanWidth15 * eb)) : Q) > (((max (up (bridgeHeight15 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth15 * eb)) + 3) : Q) < ((nb / dBank15) : Q) := by decide +kernel

def dBank16 : Q := 17184474402427315195505334789452972119332336833227380942678797071521302423352247
theorem dBank16Bracket :
    ((((dBank16 - 2) ^ 3) * mb) : Q) < (((bridgeDegree16 ^ 3) * nb) : Q) ∧
    (((bridgeDegree16 ^ 3) * nb) : Q) ≤ (((dBank16 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank16 / 2))) + 1) : Q) = (dBank16 : Q) := by decide +kernel

def sqBank16 : Q := 4145416071087112866613111817832219996198
theorem sqrtBank16 :
    ((sqBank16 ^ 2) : Q) ≤ (dBank16 : Q) ∧
    (dBank16 : Q) < (((sqBank16 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank16Capacity :
    (((4 * sqBank16) * eb) : Q) > ((((3 * (up (bridgeHeight16 * eb))) + (2 * (up (entryWidth16 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight16 * eb)) : Q) < ((up (bridgeParent15 * eb)) : Q) ∧
    ((up (bridgeParent15 * eb)) : Q) < ((up (bridgeParent16 * eb)) : Q) ∧
    (((up (bridgeParent16 * eb)) + 3) : Q) < ((nb / dBank16) : Q) := by decide +kernel

theorem roundedBank16entry :
    ((2 * (((((nb / dBank16) + ((4 * sqBank16) * eb)) + (dBank16 * (up (entryWidth16 * eb)))) + (32 * mb)) + dBank16)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent16 * eb)) + 2) : Q) < ((nb / dBank16) : Q) ∧
    (((4 * sqBank16) * eb) : Q) < ((nb / dBank16) : Q) ∧
    ((((bridgeDegree16 * (((((nb / dBank16) + ((4 * sqBank16) * eb)) + (dBank16 * (up (entryWidth16 * eb)))) + (32 * mb)) + dBank16)) / ((3 * dBank16) * (up (bridgeHeight16 * eb)))) + (((1 / ((3 * bridgeDegree16) * b)) * (1 + (((up (entryWidth16 * eb)) + 1) / ((nb / dBank16) - 2)))) / bridgeParent15)) : Q) < ((entry16Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth16 * eb))) - ((up (bridgeParent16 * eb)) + (up (bridgeHeight16 * eb)))) - (up ((entry16Joint + xi) * ((dBank16 * mb) / bridgeDegree16)))) : Q) ≥ ((xi * ((dBank16 * mb) / bridgeDegree16)) : Q) ∧
    ((15 * ((nb / dBank16) + (dBank16 * ((up (entryWidth16 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank16) + (3 * (up (entryWidth16 * eb)))) + ((up (bridgeParent16 * eb)) + (up (bridgeHeight16 * eb))))) + (32 * dBank16)) : Q) ∧
    ((up (entryWidth16 * eb)) : Q) > (((max (up (bridgeParent16 * eb)) (up (bridgeHeight16 * eb))) + 6) : Q) ∧
    (((up (entryWidth16 * eb)) + 3) : Q) < ((nb / dBank16) : Q) := by decide +kernel

theorem roundedBank16cleanup :
    ((2 * (((((nb / dBank16) + ((4 * sqBank16) * eb)) + (dBank16 * (up (cleanWidth16 * eb)))) + (32 * mb)) + dBank16)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight16 * eb)) + 2) : Q) < ((nb / dBank16) : Q) ∧
    (((4 * sqBank16) * eb) : Q) < ((nb / dBank16) : Q) ∧
    ((((bridgeDegree16 * (((((nb / dBank16) + ((4 * sqBank16) * eb)) + (dBank16 * (up (cleanWidth16 * eb)))) + (32 * mb)) + dBank16)) / ((3 * dBank16) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree16) * b)) * (1 + (((up (cleanWidth16 * eb)) + 1) / ((nb / dBank16) - 2)))) / bridgeParent15)) : Q) < ((cleanup16Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth16 * eb))) - (up (bridgeHeight16 * eb))) - (up ((cleanup16Joint + xi) * ((dBank16 * mb) / bridgeDegree16)))) : Q) ≥ ((xi * ((dBank16 * mb) / bridgeDegree16)) : Q) ∧
    ((15 * ((nb / dBank16) + (dBank16 * ((up (cleanWidth16 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank16) + (3 * (up (cleanWidth16 * eb)))) + (up (bridgeHeight16 * eb)))) + (32 * dBank16)) : Q) ∧
    ((up (cleanWidth16 * eb)) : Q) > (((max (up (bridgeHeight16 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth16 * eb)) + 3) : Q) < ((nb / dBank16) : Q) := by decide +kernel

def dBank17 : Q := 17184467566473521698082601677413763597058309745535559747298859191446258636966029
theorem dBank17Bracket :
    ((((dBank17 - 2) ^ 3) * mb) : Q) < (((bridgeDegree17 ^ 3) * nb) : Q) ∧
    (((bridgeDegree17 ^ 3) * nb) : Q) ≤ (((dBank17 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank17 / 2))) + 1) : Q) = (dBank17 : Q) := by decide +kernel

def sqBank17 : Q := 4145415246567407714619170163924805272221
theorem sqrtBank17 :
    ((sqBank17 ^ 2) : Q) ≤ (dBank17 : Q) ∧
    (dBank17 : Q) < (((sqBank17 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank17Capacity :
    (((4 * sqBank17) * eb) : Q) > ((((3 * (up (bridgeHeight17 * eb))) + (2 * (up (entryWidth17 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight17 * eb)) : Q) < ((up (bridgeParent16 * eb)) : Q) ∧
    ((up (bridgeParent16 * eb)) : Q) < ((up (bridgeParent17 * eb)) : Q) ∧
    (((up (bridgeParent17 * eb)) + 3) : Q) < ((nb / dBank17) : Q) := by decide +kernel

theorem roundedBank17entry :
    ((2 * (((((nb / dBank17) + ((4 * sqBank17) * eb)) + (dBank17 * (up (entryWidth17 * eb)))) + (32 * mb)) + dBank17)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent17 * eb)) + 2) : Q) < ((nb / dBank17) : Q) ∧
    (((4 * sqBank17) * eb) : Q) < ((nb / dBank17) : Q) ∧
    ((((bridgeDegree17 * (((((nb / dBank17) + ((4 * sqBank17) * eb)) + (dBank17 * (up (entryWidth17 * eb)))) + (32 * mb)) + dBank17)) / ((3 * dBank17) * (up (bridgeHeight17 * eb)))) + (((1 / ((3 * bridgeDegree17) * b)) * (1 + (((up (entryWidth17 * eb)) + 1) / ((nb / dBank17) - 2)))) / bridgeParent16)) : Q) < ((entry17Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth17 * eb))) - ((up (bridgeParent17 * eb)) + (up (bridgeHeight17 * eb)))) - (up ((entry17Joint + xi) * ((dBank17 * mb) / bridgeDegree17)))) : Q) ≥ ((xi * ((dBank17 * mb) / bridgeDegree17)) : Q) ∧
    ((15 * ((nb / dBank17) + (dBank17 * ((up (entryWidth17 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank17) + (3 * (up (entryWidth17 * eb)))) + ((up (bridgeParent17 * eb)) + (up (bridgeHeight17 * eb))))) + (32 * dBank17)) : Q) ∧
    ((up (entryWidth17 * eb)) : Q) > (((max (up (bridgeParent17 * eb)) (up (bridgeHeight17 * eb))) + 6) : Q) ∧
    (((up (entryWidth17 * eb)) + 3) : Q) < ((nb / dBank17) : Q) := by decide +kernel

theorem roundedBank17cleanup :
    ((2 * (((((nb / dBank17) + ((4 * sqBank17) * eb)) + (dBank17 * (up (cleanWidth17 * eb)))) + (32 * mb)) + dBank17)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight17 * eb)) + 2) : Q) < ((nb / dBank17) : Q) ∧
    (((4 * sqBank17) * eb) : Q) < ((nb / dBank17) : Q) ∧
    ((((bridgeDegree17 * (((((nb / dBank17) + ((4 * sqBank17) * eb)) + (dBank17 * (up (cleanWidth17 * eb)))) + (32 * mb)) + dBank17)) / ((3 * dBank17) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree17) * b)) * (1 + (((up (cleanWidth17 * eb)) + 1) / ((nb / dBank17) - 2)))) / bridgeParent16)) : Q) < ((cleanup17Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth17 * eb))) - (up (bridgeHeight17 * eb))) - (up ((cleanup17Joint + xi) * ((dBank17 * mb) / bridgeDegree17)))) : Q) ≥ ((xi * ((dBank17 * mb) / bridgeDegree17)) : Q) ∧
    ((15 * ((nb / dBank17) + (dBank17 * ((up (cleanWidth17 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank17) + (3 * (up (cleanWidth17 * eb)))) + (up (bridgeHeight17 * eb)))) + (32 * dBank17)) : Q) ∧
    ((up (cleanWidth17 * eb)) : Q) > (((max (up (bridgeHeight17 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth17 * eb)) + 3) : Q) < ((nb / dBank17) : Q) := by decide +kernel

def dBank18 : Q := 17184465304910787868162241223765299496726332436811450046729347726612907224618065
theorem dBank18Bracket :
    ((((dBank18 - 2) ^ 3) * mb) : Q) < (((bridgeDegree18 ^ 3) * nb) : Q) ∧
    (((bridgeDegree18 ^ 3) * nb) : Q) ≤ (((dBank18 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank18 / 2))) + 1) : Q) = (dBank18 : Q) := by decide +kernel

def sqBank18 : Q := 4145414973788605867099561664334907102974
theorem sqrtBank18 :
    ((sqBank18 ^ 2) : Q) ≤ (dBank18 : Q) ∧
    (dBank18 : Q) < (((sqBank18 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank18Capacity :
    (((4 * sqBank18) * eb) : Q) > ((((3 * (up (bridgeHeight18 * eb))) + (2 * (up (entryWidth18 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight18 * eb)) : Q) < ((up (bridgeParent17 * eb)) : Q) ∧
    ((up (bridgeParent17 * eb)) : Q) < ((up (bridgeParent18 * eb)) : Q) ∧
    (((up (bridgeParent18 * eb)) + 3) : Q) < ((nb / dBank18) : Q) := by decide +kernel

theorem roundedBank18entry :
    ((2 * (((((nb / dBank18) + ((4 * sqBank18) * eb)) + (dBank18 * (up (entryWidth18 * eb)))) + (32 * mb)) + dBank18)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent18 * eb)) + 2) : Q) < ((nb / dBank18) : Q) ∧
    (((4 * sqBank18) * eb) : Q) < ((nb / dBank18) : Q) ∧
    ((((bridgeDegree18 * (((((nb / dBank18) + ((4 * sqBank18) * eb)) + (dBank18 * (up (entryWidth18 * eb)))) + (32 * mb)) + dBank18)) / ((3 * dBank18) * (up (bridgeHeight18 * eb)))) + (((1 / ((3 * bridgeDegree18) * b)) * (1 + (((up (entryWidth18 * eb)) + 1) / ((nb / dBank18) - 2)))) / bridgeParent17)) : Q) < ((entry18Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth18 * eb))) - ((up (bridgeParent18 * eb)) + (up (bridgeHeight18 * eb)))) - (up ((entry18Joint + xi) * ((dBank18 * mb) / bridgeDegree18)))) : Q) ≥ ((xi * ((dBank18 * mb) / bridgeDegree18)) : Q) ∧
    ((15 * ((nb / dBank18) + (dBank18 * ((up (entryWidth18 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank18) + (3 * (up (entryWidth18 * eb)))) + ((up (bridgeParent18 * eb)) + (up (bridgeHeight18 * eb))))) + (32 * dBank18)) : Q) ∧
    ((up (entryWidth18 * eb)) : Q) > (((max (up (bridgeParent18 * eb)) (up (bridgeHeight18 * eb))) + 6) : Q) ∧
    (((up (entryWidth18 * eb)) + 3) : Q) < ((nb / dBank18) : Q) := by decide +kernel

theorem roundedBank18cleanup :
    ((2 * (((((nb / dBank18) + ((4 * sqBank18) * eb)) + (dBank18 * (up (cleanWidth18 * eb)))) + (32 * mb)) + dBank18)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight18 * eb)) + 2) : Q) < ((nb / dBank18) : Q) ∧
    (((4 * sqBank18) * eb) : Q) < ((nb / dBank18) : Q) ∧
    ((((bridgeDegree18 * (((((nb / dBank18) + ((4 * sqBank18) * eb)) + (dBank18 * (up (cleanWidth18 * eb)))) + (32 * mb)) + dBank18)) / ((3 * dBank18) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree18) * b)) * (1 + (((up (cleanWidth18 * eb)) + 1) / ((nb / dBank18) - 2)))) / bridgeParent17)) : Q) < ((cleanup18Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth18 * eb))) - (up (bridgeHeight18 * eb))) - (up ((cleanup18Joint + xi) * ((dBank18 * mb) / bridgeDegree18)))) : Q) ≥ ((xi * ((dBank18 * mb) / bridgeDegree18)) : Q) ∧
    ((15 * ((nb / dBank18) + (dBank18 * ((up (cleanWidth18 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank18) + (3 * (up (cleanWidth18 * eb)))) + (up (bridgeHeight18 * eb)))) + (32 * dBank18)) : Q) ∧
    ((up (cleanWidth18 * eb)) : Q) > (((max (up (bridgeHeight18 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth18 * eb)) + 3) : Q) < ((nb / dBank18) : Q) := by decide +kernel

def dBank19 : Q := 17184464556710775466555388338145212702019265453451416903972002854892290267062529
theorem dBank19Bracket :
    ((((dBank19 - 2) ^ 3) * mb) : Q) < (((bridgeDegree19 ^ 3) * nb) : Q) ∧
    (((bridgeDegree19 ^ 3) * nb) : Q) ≤ (((dBank19 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank19 / 2))) + 1) : Q) = (dBank19 : Q) := by decide +kernel

def sqBank19 : Q := 4145414883544320882786185422530128993627
theorem sqrtBank19 :
    ((sqBank19 ^ 2) : Q) ≤ (dBank19 : Q) ∧
    (dBank19 : Q) < (((sqBank19 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank19Capacity :
    (((4 * sqBank19) * eb) : Q) > ((((3 * (up (bridgeHeight19 * eb))) + (2 * (up (entryWidth19 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight19 * eb)) : Q) < ((up (bridgeParent18 * eb)) : Q) ∧
    ((up (bridgeParent18 * eb)) : Q) < ((up (bridgeParent19 * eb)) : Q) ∧
    (((up (bridgeParent19 * eb)) + 3) : Q) < ((nb / dBank19) : Q) := by decide +kernel

theorem roundedBank19entry :
    ((2 * (((((nb / dBank19) + ((4 * sqBank19) * eb)) + (dBank19 * (up (entryWidth19 * eb)))) + (32 * mb)) + dBank19)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent19 * eb)) + 2) : Q) < ((nb / dBank19) : Q) ∧
    (((4 * sqBank19) * eb) : Q) < ((nb / dBank19) : Q) ∧
    ((((bridgeDegree19 * (((((nb / dBank19) + ((4 * sqBank19) * eb)) + (dBank19 * (up (entryWidth19 * eb)))) + (32 * mb)) + dBank19)) / ((3 * dBank19) * (up (bridgeHeight19 * eb)))) + (((1 / ((3 * bridgeDegree19) * b)) * (1 + (((up (entryWidth19 * eb)) + 1) / ((nb / dBank19) - 2)))) / bridgeParent18)) : Q) < ((entry19Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth19 * eb))) - ((up (bridgeParent19 * eb)) + (up (bridgeHeight19 * eb)))) - (up ((entry19Joint + xi) * ((dBank19 * mb) / bridgeDegree19)))) : Q) ≥ ((xi * ((dBank19 * mb) / bridgeDegree19)) : Q) ∧
    ((15 * ((nb / dBank19) + (dBank19 * ((up (entryWidth19 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank19) + (3 * (up (entryWidth19 * eb)))) + ((up (bridgeParent19 * eb)) + (up (bridgeHeight19 * eb))))) + (32 * dBank19)) : Q) ∧
    ((up (entryWidth19 * eb)) : Q) > (((max (up (bridgeParent19 * eb)) (up (bridgeHeight19 * eb))) + 6) : Q) ∧
    (((up (entryWidth19 * eb)) + 3) : Q) < ((nb / dBank19) : Q) := by decide +kernel

theorem roundedBank19cleanup :
    ((2 * (((((nb / dBank19) + ((4 * sqBank19) * eb)) + (dBank19 * (up (cleanWidth19 * eb)))) + (32 * mb)) + dBank19)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight19 * eb)) + 2) : Q) < ((nb / dBank19) : Q) ∧
    (((4 * sqBank19) * eb) : Q) < ((nb / dBank19) : Q) ∧
    ((((bridgeDegree19 * (((((nb / dBank19) + ((4 * sqBank19) * eb)) + (dBank19 * (up (cleanWidth19 * eb)))) + (32 * mb)) + dBank19)) / ((3 * dBank19) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree19) * b)) * (1 + (((up (cleanWidth19 * eb)) + 1) / ((nb / dBank19) - 2)))) / bridgeParent18)) : Q) < ((cleanup19Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth19 * eb))) - (up (bridgeHeight19 * eb))) - (up ((cleanup19Joint + xi) * ((dBank19 * mb) / bridgeDegree19)))) : Q) ≥ ((xi * ((dBank19 * mb) / bridgeDegree19)) : Q) ∧
    ((15 * ((nb / dBank19) + (dBank19 * ((up (cleanWidth19 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank19) + (3 * (up (cleanWidth19 * eb)))) + (up (bridgeHeight19 * eb)))) + (32 * dBank19)) : Q) ∧
    ((up (cleanWidth19 * eb)) : Q) > (((max (up (bridgeHeight19 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth19 * eb)) + 3) : Q) < ((nb / dBank19) : Q) := by decide +kernel

def dBank20 : Q := 17184464309181463642031797567891314994693218365219446914098244674262237588695497
theorem dBank20Bracket :
    ((((dBank20 - 2) ^ 3) * mb) : Q) < (((bridgeDegree20 ^ 3) * nb) : Q) ∧
    (((bridgeDegree20 ^ 3) * nb) : Q) ≤ (((dBank20 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank20 / 2))) + 1) : Q) = (dBank20 : Q) := by decide +kernel

def sqBank20 : Q := 4145414853688526026342884997490960626562
theorem sqrtBank20 :
    ((sqBank20 ^ 2) : Q) ≤ (dBank20 : Q) ∧
    (dBank20 : Q) < (((sqBank20 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank20Capacity :
    (((4 * sqBank20) * eb) : Q) > ((((3 * (up (bridgeHeight20 * eb))) + (2 * (up (entryWidth20 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight20 * eb)) : Q) < ((up (bridgeParent19 * eb)) : Q) ∧
    ((up (bridgeParent19 * eb)) : Q) < ((up (bridgeParent20 * eb)) : Q) ∧
    (((up (bridgeParent20 * eb)) + 3) : Q) < ((nb / dBank20) : Q) := by decide +kernel

theorem roundedBank20entry :
    ((2 * (((((nb / dBank20) + ((4 * sqBank20) * eb)) + (dBank20 * (up (entryWidth20 * eb)))) + (32 * mb)) + dBank20)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent20 * eb)) + 2) : Q) < ((nb / dBank20) : Q) ∧
    (((4 * sqBank20) * eb) : Q) < ((nb / dBank20) : Q) ∧
    ((((bridgeDegree20 * (((((nb / dBank20) + ((4 * sqBank20) * eb)) + (dBank20 * (up (entryWidth20 * eb)))) + (32 * mb)) + dBank20)) / ((3 * dBank20) * (up (bridgeHeight20 * eb)))) + (((1 / ((3 * bridgeDegree20) * b)) * (1 + (((up (entryWidth20 * eb)) + 1) / ((nb / dBank20) - 2)))) / bridgeParent19)) : Q) < ((entry20Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth20 * eb))) - ((up (bridgeParent20 * eb)) + (up (bridgeHeight20 * eb)))) - (up ((entry20Joint + xi) * ((dBank20 * mb) / bridgeDegree20)))) : Q) ≥ ((xi * ((dBank20 * mb) / bridgeDegree20)) : Q) ∧
    ((15 * ((nb / dBank20) + (dBank20 * ((up (entryWidth20 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank20) + (3 * (up (entryWidth20 * eb)))) + ((up (bridgeParent20 * eb)) + (up (bridgeHeight20 * eb))))) + (32 * dBank20)) : Q) ∧
    ((up (entryWidth20 * eb)) : Q) > (((max (up (bridgeParent20 * eb)) (up (bridgeHeight20 * eb))) + 6) : Q) ∧
    (((up (entryWidth20 * eb)) + 3) : Q) < ((nb / dBank20) : Q) := by decide +kernel

theorem roundedBank20cleanup :
    ((2 * (((((nb / dBank20) + ((4 * sqBank20) * eb)) + (dBank20 * (up (cleanWidth20 * eb)))) + (32 * mb)) + dBank20)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight20 * eb)) + 2) : Q) < ((nb / dBank20) : Q) ∧
    (((4 * sqBank20) * eb) : Q) < ((nb / dBank20) : Q) ∧
    ((((bridgeDegree20 * (((((nb / dBank20) + ((4 * sqBank20) * eb)) + (dBank20 * (up (cleanWidth20 * eb)))) + (32 * mb)) + dBank20)) / ((3 * dBank20) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree20) * b)) * (1 + (((up (cleanWidth20 * eb)) + 1) / ((nb / dBank20) - 2)))) / bridgeParent19)) : Q) < ((cleanup20Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth20 * eb))) - (up (bridgeHeight20 * eb))) - (up ((cleanup20Joint + xi) * ((dBank20 * mb) / bridgeDegree20)))) : Q) ≥ ((xi * ((dBank20 * mb) / bridgeDegree20)) : Q) ∧
    ((15 * ((nb / dBank20) + (dBank20 * ((up (cleanWidth20 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank20) + (3 * (up (cleanWidth20 * eb)))) + (up (bridgeHeight20 * eb)))) + (32 * dBank20)) : Q) ∧
    ((up (cleanWidth20 * eb)) : Q) > (((max (up (bridgeHeight20 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth20 * eb)) + 3) : Q) < ((nb / dBank20) : Q) := by decide +kernel

def dBank21 : Q := 17184464227290589188677941074686008684017662448143631571281420617388228086315673
theorem dBank21Bracket :
    ((((dBank21 - 2) ^ 3) * mb) : Q) < (((bridgeDegree21 ^ 3) * nb) : Q) ∧
    (((bridgeDegree21 ^ 3) * nb) : Q) ≤ (((dBank21 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank21 / 2))) + 1) : Q) = (dBank21 : Q) := by decide +kernel

def sqBank21 : Q := 4145414843811242637196760099780447299201
theorem sqrtBank21 :
    ((sqBank21 ^ 2) : Q) ≤ (dBank21 : Q) ∧
    (dBank21 : Q) < (((sqBank21 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank21Capacity :
    (((4 * sqBank21) * eb) : Q) > ((((3 * (up (bridgeHeight21 * eb))) + (2 * (up (entryWidth21 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight21 * eb)) : Q) < ((up (bridgeParent20 * eb)) : Q) ∧
    ((up (bridgeParent20 * eb)) : Q) < ((up (bridgeParent21 * eb)) : Q) ∧
    (((up (bridgeParent21 * eb)) + 3) : Q) < ((nb / dBank21) : Q) := by decide +kernel

theorem roundedBank21entry :
    ((2 * (((((nb / dBank21) + ((4 * sqBank21) * eb)) + (dBank21 * (up (entryWidth21 * eb)))) + (32 * mb)) + dBank21)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent21 * eb)) + 2) : Q) < ((nb / dBank21) : Q) ∧
    (((4 * sqBank21) * eb) : Q) < ((nb / dBank21) : Q) ∧
    ((((bridgeDegree21 * (((((nb / dBank21) + ((4 * sqBank21) * eb)) + (dBank21 * (up (entryWidth21 * eb)))) + (32 * mb)) + dBank21)) / ((3 * dBank21) * (up (bridgeHeight21 * eb)))) + (((1 / ((3 * bridgeDegree21) * b)) * (1 + (((up (entryWidth21 * eb)) + 1) / ((nb / dBank21) - 2)))) / bridgeParent20)) : Q) < ((entry21Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth21 * eb))) - ((up (bridgeParent21 * eb)) + (up (bridgeHeight21 * eb)))) - (up ((entry21Joint + xi) * ((dBank21 * mb) / bridgeDegree21)))) : Q) ≥ ((xi * ((dBank21 * mb) / bridgeDegree21)) : Q) ∧
    ((15 * ((nb / dBank21) + (dBank21 * ((up (entryWidth21 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank21) + (3 * (up (entryWidth21 * eb)))) + ((up (bridgeParent21 * eb)) + (up (bridgeHeight21 * eb))))) + (32 * dBank21)) : Q) ∧
    ((up (entryWidth21 * eb)) : Q) > (((max (up (bridgeParent21 * eb)) (up (bridgeHeight21 * eb))) + 6) : Q) ∧
    (((up (entryWidth21 * eb)) + 3) : Q) < ((nb / dBank21) : Q) := by decide +kernel

theorem roundedBank21cleanup :
    ((2 * (((((nb / dBank21) + ((4 * sqBank21) * eb)) + (dBank21 * (up (cleanWidth21 * eb)))) + (32 * mb)) + dBank21)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight21 * eb)) + 2) : Q) < ((nb / dBank21) : Q) ∧
    (((4 * sqBank21) * eb) : Q) < ((nb / dBank21) : Q) ∧
    ((((bridgeDegree21 * (((((nb / dBank21) + ((4 * sqBank21) * eb)) + (dBank21 * (up (cleanWidth21 * eb)))) + (32 * mb)) + dBank21)) / ((3 * dBank21) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree21) * b)) * (1 + (((up (cleanWidth21 * eb)) + 1) / ((nb / dBank21) - 2)))) / bridgeParent20)) : Q) < ((cleanup21Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth21 * eb))) - (up (bridgeHeight21 * eb))) - (up ((cleanup21Joint + xi) * ((dBank21 * mb) / bridgeDegree21)))) : Q) ≥ ((xi * ((dBank21 * mb) / bridgeDegree21)) : Q) ∧
    ((15 * ((nb / dBank21) + (dBank21 * ((up (cleanWidth21 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank21) + (3 * (up (cleanWidth21 * eb)))) + (up (bridgeHeight21 * eb)))) + (32 * dBank21)) : Q) ∧
    ((up (cleanWidth21 * eb)) : Q) > (((max (up (bridgeHeight21 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth21 * eb)) + 3) : Q) < ((nb / dBank21) : Q) := by decide +kernel

def dBank22 : Q := 17184464200198383347101418208638634985934113402264293011165438370832910040101285
theorem dBank22Bracket :
    ((((dBank22 - 2) ^ 3) * mb) : Q) < (((bridgeDegree22 ^ 3) * nb) : Q) ∧
    (((bridgeDegree22 ^ 3) * nb) : Q) ≤ (((dBank22 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank22 / 2))) + 1) : Q) = (dBank22 : Q) := by decide +kernel

def sqBank22 : Q := 4145414840543511074371270152624148784950
theorem sqrtBank22 :
    ((sqBank22 ^ 2) : Q) ≤ (dBank22 : Q) ∧
    (dBank22 : Q) < (((sqBank22 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank22Capacity :
    (((4 * sqBank22) * eb) : Q) > ((((3 * (up (bridgeHeight22 * eb))) + (2 * (up (entryWidth22 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight22 * eb)) : Q) < ((up (bridgeParent21 * eb)) : Q) ∧
    ((up (bridgeParent21 * eb)) : Q) < ((up (bridgeParent22 * eb)) : Q) ∧
    (((up (bridgeParent22 * eb)) + 3) : Q) < ((nb / dBank22) : Q) := by decide +kernel

theorem roundedBank22entry :
    ((2 * (((((nb / dBank22) + ((4 * sqBank22) * eb)) + (dBank22 * (up (entryWidth22 * eb)))) + (32 * mb)) + dBank22)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent22 * eb)) + 2) : Q) < ((nb / dBank22) : Q) ∧
    (((4 * sqBank22) * eb) : Q) < ((nb / dBank22) : Q) ∧
    ((((bridgeDegree22 * (((((nb / dBank22) + ((4 * sqBank22) * eb)) + (dBank22 * (up (entryWidth22 * eb)))) + (32 * mb)) + dBank22)) / ((3 * dBank22) * (up (bridgeHeight22 * eb)))) + (((1 / ((3 * bridgeDegree22) * b)) * (1 + (((up (entryWidth22 * eb)) + 1) / ((nb / dBank22) - 2)))) / bridgeParent21)) : Q) < ((entry22Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth22 * eb))) - ((up (bridgeParent22 * eb)) + (up (bridgeHeight22 * eb)))) - (up ((entry22Joint + xi) * ((dBank22 * mb) / bridgeDegree22)))) : Q) ≥ ((xi * ((dBank22 * mb) / bridgeDegree22)) : Q) ∧
    ((15 * ((nb / dBank22) + (dBank22 * ((up (entryWidth22 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank22) + (3 * (up (entryWidth22 * eb)))) + ((up (bridgeParent22 * eb)) + (up (bridgeHeight22 * eb))))) + (32 * dBank22)) : Q) ∧
    ((up (entryWidth22 * eb)) : Q) > (((max (up (bridgeParent22 * eb)) (up (bridgeHeight22 * eb))) + 6) : Q) ∧
    (((up (entryWidth22 * eb)) + 3) : Q) < ((nb / dBank22) : Q) := by decide +kernel

theorem roundedBank22cleanup :
    ((2 * (((((nb / dBank22) + ((4 * sqBank22) * eb)) + (dBank22 * (up (cleanWidth22 * eb)))) + (32 * mb)) + dBank22)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight22 * eb)) + 2) : Q) < ((nb / dBank22) : Q) ∧
    (((4 * sqBank22) * eb) : Q) < ((nb / dBank22) : Q) ∧
    ((((bridgeDegree22 * (((((nb / dBank22) + ((4 * sqBank22) * eb)) + (dBank22 * (up (cleanWidth22 * eb)))) + (32 * mb)) + dBank22)) / ((3 * dBank22) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree22) * b)) * (1 + (((up (cleanWidth22 * eb)) + 1) / ((nb / dBank22) - 2)))) / bridgeParent21)) : Q) < ((cleanup22Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth22 * eb))) - (up (bridgeHeight22 * eb))) - (up ((cleanup22Joint + xi) * ((dBank22 * mb) / bridgeDegree22)))) : Q) ≥ ((xi * ((dBank22 * mb) / bridgeDegree22)) : Q) ∧
    ((15 * ((nb / dBank22) + (dBank22 * ((up (cleanWidth22 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank22) + (3 * (up (cleanWidth22 * eb)))) + (up (bridgeHeight22 * eb)))) + (32 * dBank22)) : Q) ∧
    ((up (cleanWidth22 * eb)) : Q) > (((max (up (bridgeHeight22 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth22 * eb)) + 3) : Q) < ((nb / dBank22) : Q) := by decide +kernel

def dBank23 : Q := 17184464191235387003800943489855110577456134600648447237405531930099382298931949
theorem dBank23Bracket :
    ((((dBank23 - 2) ^ 3) * mb) : Q) < (((bridgeDegree23 ^ 3) * nb) : Q) ∧
    (((bridgeDegree23 ^ 3) * nb) : Q) ≤ (((dBank23 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank23 / 2))) + 1) : Q) = (dBank23 : Q) := by decide +kernel

def sqBank23 : Q := 4145414839462437564332158626326282037669
theorem sqrtBank23 :
    ((sqBank23 ^ 2) : Q) ≤ (dBank23 : Q) ∧
    (dBank23 : Q) < (((sqBank23 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank23Capacity :
    (((4 * sqBank23) * eb) : Q) > ((((3 * (up (bridgeHeight23 * eb))) + (2 * (up (entryWidth23 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight23 * eb)) : Q) < ((up (bridgeParent22 * eb)) : Q) ∧
    ((up (bridgeParent22 * eb)) : Q) < ((up (bridgeParent23 * eb)) : Q) ∧
    (((up (bridgeParent23 * eb)) + 3) : Q) < ((nb / dBank23) : Q) := by decide +kernel

theorem roundedBank23entry :
    ((2 * (((((nb / dBank23) + ((4 * sqBank23) * eb)) + (dBank23 * (up (entryWidth23 * eb)))) + (32 * mb)) + dBank23)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent23 * eb)) + 2) : Q) < ((nb / dBank23) : Q) ∧
    (((4 * sqBank23) * eb) : Q) < ((nb / dBank23) : Q) ∧
    ((((bridgeDegree23 * (((((nb / dBank23) + ((4 * sqBank23) * eb)) + (dBank23 * (up (entryWidth23 * eb)))) + (32 * mb)) + dBank23)) / ((3 * dBank23) * (up (bridgeHeight23 * eb)))) + (((1 / ((3 * bridgeDegree23) * b)) * (1 + (((up (entryWidth23 * eb)) + 1) / ((nb / dBank23) - 2)))) / bridgeParent22)) : Q) < ((entry23Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth23 * eb))) - ((up (bridgeParent23 * eb)) + (up (bridgeHeight23 * eb)))) - (up ((entry23Joint + xi) * ((dBank23 * mb) / bridgeDegree23)))) : Q) ≥ ((xi * ((dBank23 * mb) / bridgeDegree23)) : Q) ∧
    ((15 * ((nb / dBank23) + (dBank23 * ((up (entryWidth23 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank23) + (3 * (up (entryWidth23 * eb)))) + ((up (bridgeParent23 * eb)) + (up (bridgeHeight23 * eb))))) + (32 * dBank23)) : Q) ∧
    ((up (entryWidth23 * eb)) : Q) > (((max (up (bridgeParent23 * eb)) (up (bridgeHeight23 * eb))) + 6) : Q) ∧
    (((up (entryWidth23 * eb)) + 3) : Q) < ((nb / dBank23) : Q) := by decide +kernel

theorem roundedBank23cleanup :
    ((2 * (((((nb / dBank23) + ((4 * sqBank23) * eb)) + (dBank23 * (up (cleanWidth23 * eb)))) + (32 * mb)) + dBank23)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight23 * eb)) + 2) : Q) < ((nb / dBank23) : Q) ∧
    (((4 * sqBank23) * eb) : Q) < ((nb / dBank23) : Q) ∧
    ((((bridgeDegree23 * (((((nb / dBank23) + ((4 * sqBank23) * eb)) + (dBank23 * (up (cleanWidth23 * eb)))) + (32 * mb)) + dBank23)) / ((3 * dBank23) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree23) * b)) * (1 + (((up (cleanWidth23 * eb)) + 1) / ((nb / dBank23) - 2)))) / bridgeParent22)) : Q) < ((cleanup23Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth23 * eb))) - (up (bridgeHeight23 * eb))) - (up ((cleanup23Joint + xi) * ((dBank23 * mb) / bridgeDegree23)))) : Q) ≥ ((xi * ((dBank23 * mb) / bridgeDegree23)) : Q) ∧
    ((15 * ((nb / dBank23) + (dBank23 * ((up (cleanWidth23 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank23) + (3 * (up (cleanWidth23 * eb)))) + (up (bridgeHeight23 * eb)))) + (32 * dBank23)) : Q) ∧
    ((up (cleanWidth23 * eb)) : Q) > (((max (up (bridgeHeight23 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth23 * eb)) + 3) : Q) < ((nb / dBank23) : Q) := by decide +kernel

def dBank24 : Q := 17184464188270131845519061111383908735791468845801054527620179507247570131697955
theorem dBank24Bracket :
    ((((dBank24 - 2) ^ 3) * mb) : Q) < (((bridgeDegree24 ^ 3) * nb) : Q) ∧
    (((bridgeDegree24 ^ 3) * nb) : Q) ≤ (((dBank24 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank24 / 2))) + 1) : Q) = (dBank24 : Q) := by decide +kernel

def sqBank24 : Q := 4145414839104782748922378922245202398017
theorem sqrtBank24 :
    ((sqBank24 ^ 2) : Q) ≤ (dBank24 : Q) ∧
    (dBank24 : Q) < (((sqBank24 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank24Capacity :
    (((4 * sqBank24) * eb) : Q) > ((((3 * (up (bridgeHeight24 * eb))) + (2 * (up (entryWidth24 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight24 * eb)) : Q) < ((up (bridgeParent23 * eb)) : Q) ∧
    ((up (bridgeParent23 * eb)) : Q) < ((up (bridgeParent24 * eb)) : Q) ∧
    (((up (bridgeParent24 * eb)) + 3) : Q) < ((nb / dBank24) : Q) := by decide +kernel

theorem roundedBank24entry :
    ((2 * (((((nb / dBank24) + ((4 * sqBank24) * eb)) + (dBank24 * (up (entryWidth24 * eb)))) + (32 * mb)) + dBank24)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent24 * eb)) + 2) : Q) < ((nb / dBank24) : Q) ∧
    (((4 * sqBank24) * eb) : Q) < ((nb / dBank24) : Q) ∧
    ((((bridgeDegree24 * (((((nb / dBank24) + ((4 * sqBank24) * eb)) + (dBank24 * (up (entryWidth24 * eb)))) + (32 * mb)) + dBank24)) / ((3 * dBank24) * (up (bridgeHeight24 * eb)))) + (((1 / ((3 * bridgeDegree24) * b)) * (1 + (((up (entryWidth24 * eb)) + 1) / ((nb / dBank24) - 2)))) / bridgeParent23)) : Q) < ((entry24Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth24 * eb))) - ((up (bridgeParent24 * eb)) + (up (bridgeHeight24 * eb)))) - (up ((entry24Joint + xi) * ((dBank24 * mb) / bridgeDegree24)))) : Q) ≥ ((xi * ((dBank24 * mb) / bridgeDegree24)) : Q) ∧
    ((15 * ((nb / dBank24) + (dBank24 * ((up (entryWidth24 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank24) + (3 * (up (entryWidth24 * eb)))) + ((up (bridgeParent24 * eb)) + (up (bridgeHeight24 * eb))))) + (32 * dBank24)) : Q) ∧
    ((up (entryWidth24 * eb)) : Q) > (((max (up (bridgeParent24 * eb)) (up (bridgeHeight24 * eb))) + 6) : Q) ∧
    (((up (entryWidth24 * eb)) + 3) : Q) < ((nb / dBank24) : Q) := by decide +kernel

theorem roundedBank24cleanup :
    ((2 * (((((nb / dBank24) + ((4 * sqBank24) * eb)) + (dBank24 * (up (cleanWidth24 * eb)))) + (32 * mb)) + dBank24)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight24 * eb)) + 2) : Q) < ((nb / dBank24) : Q) ∧
    (((4 * sqBank24) * eb) : Q) < ((nb / dBank24) : Q) ∧
    ((((bridgeDegree24 * (((((nb / dBank24) + ((4 * sqBank24) * eb)) + (dBank24 * (up (cleanWidth24 * eb)))) + (32 * mb)) + dBank24)) / ((3 * dBank24) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree24) * b)) * (1 + (((up (cleanWidth24 * eb)) + 1) / ((nb / dBank24) - 2)))) / bridgeParent23)) : Q) < ((cleanup24Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth24 * eb))) - (up (bridgeHeight24 * eb))) - (up ((cleanup24Joint + xi) * ((dBank24 * mb) / bridgeDegree24)))) : Q) ≥ ((xi * ((dBank24 * mb) / bridgeDegree24)) : Q) ∧
    ((15 * ((nb / dBank24) + (dBank24 * ((up (cleanWidth24 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank24) + (3 * (up (cleanWidth24 * eb)))) + (up (bridgeHeight24 * eb)))) + (32 * dBank24)) : Q) ∧
    ((up (cleanWidth24 * eb)) : Q) > (((max (up (bridgeHeight24 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth24 * eb)) + 3) : Q) < ((nb / dBank24) : Q) := by decide +kernel

def dBank25 : Q := 17184464187289127524528258984103264493827772191805527394186275157069561921714933
theorem dBank25Bracket :
    ((((dBank25 - 2) ^ 3) * mb) : Q) < (((bridgeDegree25 ^ 3) * nb) : Q) ∧
    (((bridgeDegree25 ^ 3) * nb) : Q) ≤ (((dBank25 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank25 / 2))) + 1) : Q) = (dBank25 : Q) := by decide +kernel

def sqBank25 : Q := 4145414838986458725986154026260693186269
theorem sqrtBank25 :
    ((sqBank25 ^ 2) : Q) ≤ (dBank25 : Q) ∧
    (dBank25 : Q) < (((sqBank25 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank25Capacity :
    (((4 * sqBank25) * eb) : Q) > ((((3 * (up (bridgeHeight25 * eb))) + (2 * (up (entryWidth25 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight25 * eb)) : Q) < ((up (bridgeParent24 * eb)) : Q) ∧
    ((up (bridgeParent24 * eb)) : Q) < ((up (bridgeParent25 * eb)) : Q) ∧
    (((up (bridgeParent25 * eb)) + 3) : Q) < ((nb / dBank25) : Q) := by decide +kernel

theorem roundedBank25entry :
    ((2 * (((((nb / dBank25) + ((4 * sqBank25) * eb)) + (dBank25 * (up (entryWidth25 * eb)))) + (32 * mb)) + dBank25)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent25 * eb)) + 2) : Q) < ((nb / dBank25) : Q) ∧
    (((4 * sqBank25) * eb) : Q) < ((nb / dBank25) : Q) ∧
    ((((bridgeDegree25 * (((((nb / dBank25) + ((4 * sqBank25) * eb)) + (dBank25 * (up (entryWidth25 * eb)))) + (32 * mb)) + dBank25)) / ((3 * dBank25) * (up (bridgeHeight25 * eb)))) + (((1 / ((3 * bridgeDegree25) * b)) * (1 + (((up (entryWidth25 * eb)) + 1) / ((nb / dBank25) - 2)))) / bridgeParent24)) : Q) < ((entry25Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth25 * eb))) - ((up (bridgeParent25 * eb)) + (up (bridgeHeight25 * eb)))) - (up ((entry25Joint + xi) * ((dBank25 * mb) / bridgeDegree25)))) : Q) ≥ ((xi * ((dBank25 * mb) / bridgeDegree25)) : Q) ∧
    ((15 * ((nb / dBank25) + (dBank25 * ((up (entryWidth25 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank25) + (3 * (up (entryWidth25 * eb)))) + ((up (bridgeParent25 * eb)) + (up (bridgeHeight25 * eb))))) + (32 * dBank25)) : Q) ∧
    ((up (entryWidth25 * eb)) : Q) > (((max (up (bridgeParent25 * eb)) (up (bridgeHeight25 * eb))) + 6) : Q) ∧
    (((up (entryWidth25 * eb)) + 3) : Q) < ((nb / dBank25) : Q) := by decide +kernel

theorem roundedBank25cleanup :
    ((2 * (((((nb / dBank25) + ((4 * sqBank25) * eb)) + (dBank25 * (up (cleanWidth25 * eb)))) + (32 * mb)) + dBank25)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight25 * eb)) + 2) : Q) < ((nb / dBank25) : Q) ∧
    (((4 * sqBank25) * eb) : Q) < ((nb / dBank25) : Q) ∧
    ((((bridgeDegree25 * (((((nb / dBank25) + ((4 * sqBank25) * eb)) + (dBank25 * (up (cleanWidth25 * eb)))) + (32 * mb)) + dBank25)) / ((3 * dBank25) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree25) * b)) * (1 + (((up (cleanWidth25 * eb)) + 1) / ((nb / dBank25) - 2)))) / bridgeParent24)) : Q) < ((cleanup25Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth25 * eb))) - (up (bridgeHeight25 * eb))) - (up ((cleanup25Joint + xi) * ((dBank25 * mb) / bridgeDegree25)))) : Q) ≥ ((xi * ((dBank25 * mb) / bridgeDegree25)) : Q) ∧
    ((15 * ((nb / dBank25) + (dBank25 * ((up (cleanWidth25 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank25) + (3 * (up (cleanWidth25 * eb)))) + (up (bridgeHeight25 * eb)))) + (32 * dBank25)) : Q) ∧
    ((up (cleanWidth25 * eb)) : Q) > (((max (up (bridgeHeight25 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth25 * eb)) + 3) : Q) < ((nb / dBank25) : Q) := by decide +kernel

def dBank26 : Q := 17184464186964578901896807269077165823247009312655817388475001166959022307867581
theorem dBank26Bracket :
    ((((dBank26 - 2) ^ 3) * mb) : Q) < (((bridgeDegree26 ^ 3) * nb) : Q) ∧
    (((bridgeDegree26 ^ 3) * nb) : Q) ≤ (((dBank26 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank26 / 2))) + 1) : Q) = (dBank26 : Q) := by decide +kernel

def sqBank26 : Q := 4145414838947313232080369770389986878480
theorem sqrtBank26 :
    ((sqBank26 ^ 2) : Q) ≤ (dBank26 : Q) ∧
    (dBank26 : Q) < (((sqBank26 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank26Capacity :
    (((4 * sqBank26) * eb) : Q) > ((((3 * (up (bridgeHeight26 * eb))) + (2 * (up (entryWidth26 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight26 * eb)) : Q) < ((up (bridgeParent25 * eb)) : Q) ∧
    ((up (bridgeParent25 * eb)) : Q) < ((up (bridgeParent26 * eb)) : Q) ∧
    (((up (bridgeParent26 * eb)) + 3) : Q) < ((nb / dBank26) : Q) := by decide +kernel

theorem roundedBank26entry :
    ((2 * (((((nb / dBank26) + ((4 * sqBank26) * eb)) + (dBank26 * (up (entryWidth26 * eb)))) + (32 * mb)) + dBank26)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent26 * eb)) + 2) : Q) < ((nb / dBank26) : Q) ∧
    (((4 * sqBank26) * eb) : Q) < ((nb / dBank26) : Q) ∧
    ((((bridgeDegree26 * (((((nb / dBank26) + ((4 * sqBank26) * eb)) + (dBank26 * (up (entryWidth26 * eb)))) + (32 * mb)) + dBank26)) / ((3 * dBank26) * (up (bridgeHeight26 * eb)))) + (((1 / ((3 * bridgeDegree26) * b)) * (1 + (((up (entryWidth26 * eb)) + 1) / ((nb / dBank26) - 2)))) / bridgeParent25)) : Q) < ((entry26Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth26 * eb))) - ((up (bridgeParent26 * eb)) + (up (bridgeHeight26 * eb)))) - (up ((entry26Joint + xi) * ((dBank26 * mb) / bridgeDegree26)))) : Q) ≥ ((xi * ((dBank26 * mb) / bridgeDegree26)) : Q) ∧
    ((15 * ((nb / dBank26) + (dBank26 * ((up (entryWidth26 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank26) + (3 * (up (entryWidth26 * eb)))) + ((up (bridgeParent26 * eb)) + (up (bridgeHeight26 * eb))))) + (32 * dBank26)) : Q) ∧
    ((up (entryWidth26 * eb)) : Q) > (((max (up (bridgeParent26 * eb)) (up (bridgeHeight26 * eb))) + 6) : Q) ∧
    (((up (entryWidth26 * eb)) + 3) : Q) < ((nb / dBank26) : Q) := by decide +kernel

theorem roundedBank26cleanup :
    ((2 * (((((nb / dBank26) + ((4 * sqBank26) * eb)) + (dBank26 * (up (cleanWidth26 * eb)))) + (32 * mb)) + dBank26)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight26 * eb)) + 2) : Q) < ((nb / dBank26) : Q) ∧
    (((4 * sqBank26) * eb) : Q) < ((nb / dBank26) : Q) ∧
    ((((bridgeDegree26 * (((((nb / dBank26) + ((4 * sqBank26) * eb)) + (dBank26 * (up (cleanWidth26 * eb)))) + (32 * mb)) + dBank26)) / ((3 * dBank26) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree26) * b)) * (1 + (((up (cleanWidth26 * eb)) + 1) / ((nb / dBank26) - 2)))) / bridgeParent25)) : Q) < ((cleanup26Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth26 * eb))) - (up (bridgeHeight26 * eb))) - (up ((cleanup26Joint + xi) * ((dBank26 * mb) / bridgeDegree26)))) : Q) ≥ ((xi * ((dBank26 * mb) / bridgeDegree26)) : Q) ∧
    ((15 * ((nb / dBank26) + (dBank26 * ((up (cleanWidth26 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank26) + (3 * (up (cleanWidth26 * eb)))) + (up (bridgeHeight26 * eb)))) + (32 * dBank26)) : Q) ∧
    ((up (cleanWidth26 * eb)) : Q) > (((max (up (bridgeHeight26 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth26 * eb)) + 3) : Q) < ((nb / dBank26) : Q) := by decide +kernel

def dBank27 : Q := 17184464186857207500790269286526277407407516442295508846098477516159396668221555
theorem dBank27Bracket :
    ((((dBank27 - 2) ^ 3) * mb) : Q) < (((bridgeDegree27 ^ 3) * nb) : Q) ∧
    (((bridgeDegree27 ^ 3) * nb) : Q) ≤ (((dBank27 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank27 / 2))) + 1) : Q) = (dBank27 : Q) := by decide +kernel

def sqBank27 : Q := 4145414838934362610094613141270309138619
theorem sqrtBank27 :
    ((sqBank27 ^ 2) : Q) ≤ (dBank27 : Q) ∧
    (dBank27 : Q) < (((sqBank27 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank27Capacity :
    (((4 * sqBank27) * eb) : Q) > ((((3 * (up (bridgeHeight27 * eb))) + (2 * (up (entryWidth27 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight27 * eb)) : Q) < ((up (bridgeParent26 * eb)) : Q) ∧
    ((up (bridgeParent26 * eb)) : Q) < ((up (bridgeParent27 * eb)) : Q) ∧
    (((up (bridgeParent27 * eb)) + 3) : Q) < ((nb / dBank27) : Q) := by decide +kernel

theorem roundedBank27entry :
    ((2 * (((((nb / dBank27) + ((4 * sqBank27) * eb)) + (dBank27 * (up (entryWidth27 * eb)))) + (32 * mb)) + dBank27)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent27 * eb)) + 2) : Q) < ((nb / dBank27) : Q) ∧
    (((4 * sqBank27) * eb) : Q) < ((nb / dBank27) : Q) ∧
    ((((bridgeDegree27 * (((((nb / dBank27) + ((4 * sqBank27) * eb)) + (dBank27 * (up (entryWidth27 * eb)))) + (32 * mb)) + dBank27)) / ((3 * dBank27) * (up (bridgeHeight27 * eb)))) + (((1 / ((3 * bridgeDegree27) * b)) * (1 + (((up (entryWidth27 * eb)) + 1) / ((nb / dBank27) - 2)))) / bridgeParent26)) : Q) < ((entry27Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth27 * eb))) - ((up (bridgeParent27 * eb)) + (up (bridgeHeight27 * eb)))) - (up ((entry27Joint + xi) * ((dBank27 * mb) / bridgeDegree27)))) : Q) ≥ ((xi * ((dBank27 * mb) / bridgeDegree27)) : Q) ∧
    ((15 * ((nb / dBank27) + (dBank27 * ((up (entryWidth27 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank27) + (3 * (up (entryWidth27 * eb)))) + ((up (bridgeParent27 * eb)) + (up (bridgeHeight27 * eb))))) + (32 * dBank27)) : Q) ∧
    ((up (entryWidth27 * eb)) : Q) > (((max (up (bridgeParent27 * eb)) (up (bridgeHeight27 * eb))) + 6) : Q) ∧
    (((up (entryWidth27 * eb)) + 3) : Q) < ((nb / dBank27) : Q) := by decide +kernel

theorem roundedBank27cleanup :
    ((2 * (((((nb / dBank27) + ((4 * sqBank27) * eb)) + (dBank27 * (up (cleanWidth27 * eb)))) + (32 * mb)) + dBank27)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight27 * eb)) + 2) : Q) < ((nb / dBank27) : Q) ∧
    (((4 * sqBank27) * eb) : Q) < ((nb / dBank27) : Q) ∧
    ((((bridgeDegree27 * (((((nb / dBank27) + ((4 * sqBank27) * eb)) + (dBank27 * (up (cleanWidth27 * eb)))) + (32 * mb)) + dBank27)) / ((3 * dBank27) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree27) * b)) * (1 + (((up (cleanWidth27 * eb)) + 1) / ((nb / dBank27) - 2)))) / bridgeParent26)) : Q) < ((cleanup27Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth27 * eb))) - (up (bridgeHeight27 * eb))) - (up ((cleanup27Joint + xi) * ((dBank27 * mb) / bridgeDegree27)))) : Q) ≥ ((xi * ((dBank27 * mb) / bridgeDegree27)) : Q) ∧
    ((15 * ((nb / dBank27) + (dBank27 * ((up (cleanWidth27 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank27) + (3 * (up (cleanWidth27 * eb)))) + (up (bridgeHeight27 * eb)))) + (32 * dBank27)) : Q) ∧
    ((up (cleanWidth27 * eb)) : Q) > (((max (up (bridgeHeight27 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth27 * eb)) + 3) : Q) < ((nb / dBank27) : Q) := by decide +kernel

def dBank28 : Q := 17184464186821685495854488165421468774821300708756063343713654000443812944285543
theorem dBank28Bracket :
    ((((dBank28 - 2) ^ 3) * mb) : Q) < (((bridgeDegree28 ^ 3) * nb) : Q) ∧
    (((bridgeDegree28 ^ 3) * nb) : Q) ≤ (((dBank28 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank28 / 2))) + 1) : Q) = (dBank28 : Q) := by decide +kernel

def sqBank28 : Q := 4145414838930078116706620769596055357451
theorem sqrtBank28 :
    ((sqBank28 ^ 2) : Q) ≤ (dBank28 : Q) ∧
    (dBank28 : Q) < (((sqBank28 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank28Capacity :
    (((4 * sqBank28) * eb) : Q) > ((((3 * (up (bridgeHeight28 * eb))) + (2 * (up (entryWidth28 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight28 * eb)) : Q) < ((up (bridgeParent27 * eb)) : Q) ∧
    ((up (bridgeParent27 * eb)) : Q) < ((up (bridgeParent28 * eb)) : Q) ∧
    (((up (bridgeParent28 * eb)) + 3) : Q) < ((nb / dBank28) : Q) := by decide +kernel

theorem roundedBank28entry :
    ((2 * (((((nb / dBank28) + ((4 * sqBank28) * eb)) + (dBank28 * (up (entryWidth28 * eb)))) + (32 * mb)) + dBank28)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent28 * eb)) + 2) : Q) < ((nb / dBank28) : Q) ∧
    (((4 * sqBank28) * eb) : Q) < ((nb / dBank28) : Q) ∧
    ((((bridgeDegree28 * (((((nb / dBank28) + ((4 * sqBank28) * eb)) + (dBank28 * (up (entryWidth28 * eb)))) + (32 * mb)) + dBank28)) / ((3 * dBank28) * (up (bridgeHeight28 * eb)))) + (((1 / ((3 * bridgeDegree28) * b)) * (1 + (((up (entryWidth28 * eb)) + 1) / ((nb / dBank28) - 2)))) / bridgeParent27)) : Q) < ((entry28Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth28 * eb))) - ((up (bridgeParent28 * eb)) + (up (bridgeHeight28 * eb)))) - (up ((entry28Joint + xi) * ((dBank28 * mb) / bridgeDegree28)))) : Q) ≥ ((xi * ((dBank28 * mb) / bridgeDegree28)) : Q) ∧
    ((15 * ((nb / dBank28) + (dBank28 * ((up (entryWidth28 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank28) + (3 * (up (entryWidth28 * eb)))) + ((up (bridgeParent28 * eb)) + (up (bridgeHeight28 * eb))))) + (32 * dBank28)) : Q) ∧
    ((up (entryWidth28 * eb)) : Q) > (((max (up (bridgeParent28 * eb)) (up (bridgeHeight28 * eb))) + 6) : Q) ∧
    (((up (entryWidth28 * eb)) + 3) : Q) < ((nb / dBank28) : Q) := by decide +kernel

theorem roundedBank28cleanup :
    ((2 * (((((nb / dBank28) + ((4 * sqBank28) * eb)) + (dBank28 * (up (cleanWidth28 * eb)))) + (32 * mb)) + dBank28)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight28 * eb)) + 2) : Q) < ((nb / dBank28) : Q) ∧
    (((4 * sqBank28) * eb) : Q) < ((nb / dBank28) : Q) ∧
    ((((bridgeDegree28 * (((((nb / dBank28) + ((4 * sqBank28) * eb)) + (dBank28 * (up (cleanWidth28 * eb)))) + (32 * mb)) + dBank28)) / ((3 * dBank28) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree28) * b)) * (1 + (((up (cleanWidth28 * eb)) + 1) / ((nb / dBank28) - 2)))) / bridgeParent27)) : Q) < ((cleanup28Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth28 * eb))) - (up (bridgeHeight28 * eb))) - (up ((cleanup28Joint + xi) * ((dBank28 * mb) / bridgeDegree28)))) : Q) ≥ ((xi * ((dBank28 * mb) / bridgeDegree28)) : Q) ∧
    ((15 * ((nb / dBank28) + (dBank28 * ((up (cleanWidth28 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank28) + (3 * (up (cleanWidth28 * eb)))) + (up (bridgeHeight28 * eb)))) + (32 * dBank28)) : Q) ∧
    ((up (cleanWidth28 * eb)) : Q) > (((max (up (bridgeHeight28 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth28 * eb)) + 3) : Q) < ((nb / dBank28) : Q) := by decide +kernel

def dBank29 : Q := 17184464186809933643670076817764794240261807425445415738645606882298849740569535
theorem dBank29Bracket :
    ((((dBank29 - 2) ^ 3) * mb) : Q) < (((bridgeDegree29 ^ 3) * nb) : Q) ∧
    (((bridgeDegree29 ^ 3) * nb) : Q) ≤ (((dBank29 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank29 / 2))) + 1) : Q) = (dBank29 : Q) := by decide +kernel

def sqBank29 : Q := 4145414838928660664818084750072536297653
theorem sqrtBank29 :
    ((sqBank29 ^ 2) : Q) ≤ (dBank29 : Q) ∧
    (dBank29 : Q) < (((sqBank29 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank29Capacity :
    (((4 * sqBank29) * eb) : Q) > ((((3 * (up (bridgeHeight29 * eb))) + (2 * (up (entryWidth29 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight29 * eb)) : Q) < ((up (bridgeParent28 * eb)) : Q) ∧
    ((up (bridgeParent28 * eb)) : Q) < ((up (bridgeParent29 * eb)) : Q) ∧
    (((up (bridgeParent29 * eb)) + 3) : Q) < ((nb / dBank29) : Q) := by decide +kernel

theorem roundedBank29entry :
    ((2 * (((((nb / dBank29) + ((4 * sqBank29) * eb)) + (dBank29 * (up (entryWidth29 * eb)))) + (32 * mb)) + dBank29)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent29 * eb)) + 2) : Q) < ((nb / dBank29) : Q) ∧
    (((4 * sqBank29) * eb) : Q) < ((nb / dBank29) : Q) ∧
    ((((bridgeDegree29 * (((((nb / dBank29) + ((4 * sqBank29) * eb)) + (dBank29 * (up (entryWidth29 * eb)))) + (32 * mb)) + dBank29)) / ((3 * dBank29) * (up (bridgeHeight29 * eb)))) + (((1 / ((3 * bridgeDegree29) * b)) * (1 + (((up (entryWidth29 * eb)) + 1) / ((nb / dBank29) - 2)))) / bridgeParent28)) : Q) < ((entry29Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth29 * eb))) - ((up (bridgeParent29 * eb)) + (up (bridgeHeight29 * eb)))) - (up ((entry29Joint + xi) * ((dBank29 * mb) / bridgeDegree29)))) : Q) ≥ ((xi * ((dBank29 * mb) / bridgeDegree29)) : Q) ∧
    ((15 * ((nb / dBank29) + (dBank29 * ((up (entryWidth29 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank29) + (3 * (up (entryWidth29 * eb)))) + ((up (bridgeParent29 * eb)) + (up (bridgeHeight29 * eb))))) + (32 * dBank29)) : Q) ∧
    ((up (entryWidth29 * eb)) : Q) > (((max (up (bridgeParent29 * eb)) (up (bridgeHeight29 * eb))) + 6) : Q) ∧
    (((up (entryWidth29 * eb)) + 3) : Q) < ((nb / dBank29) : Q) := by decide +kernel

theorem roundedBank29cleanup :
    ((2 * (((((nb / dBank29) + ((4 * sqBank29) * eb)) + (dBank29 * (up (cleanWidth29 * eb)))) + (32 * mb)) + dBank29)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight29 * eb)) + 2) : Q) < ((nb / dBank29) : Q) ∧
    (((4 * sqBank29) * eb) : Q) < ((nb / dBank29) : Q) ∧
    ((((bridgeDegree29 * (((((nb / dBank29) + ((4 * sqBank29) * eb)) + (dBank29 * (up (cleanWidth29 * eb)))) + (32 * mb)) + dBank29)) / ((3 * dBank29) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree29) * b)) * (1 + (((up (cleanWidth29 * eb)) + 1) / ((nb / dBank29) - 2)))) / bridgeParent28)) : Q) < ((cleanup29Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth29 * eb))) - (up (bridgeHeight29 * eb))) - (up ((cleanup29Joint + xi) * ((dBank29 * mb) / bridgeDegree29)))) : Q) ≥ ((xi * ((dBank29 * mb) / bridgeDegree29)) : Q) ∧
    ((15 * ((nb / dBank29) + (dBank29 * ((up (cleanWidth29 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank29) + (3 * (up (cleanWidth29 * eb)))) + (up (bridgeHeight29 * eb)))) + (32 * dBank29)) : Q) ∧
    ((up (cleanWidth29 * eb)) : Q) > (((max (up (bridgeHeight29 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth29 * eb)) + 3) : Q) < ((nb / dBank29) : Q) := by decide +kernel

def dBank30 : Q := 17184464186806045742916355604476342539147677901806664097818336635052211589377893
theorem dBank30Bracket :
    ((((dBank30 - 2) ^ 3) * mb) : Q) < (((bridgeDegree30 ^ 3) * nb) : Q) ∧
    (((bridgeDegree30 ^ 3) * nb) : Q) ≤ (((dBank30 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank30 / 2))) + 1) : Q) = (dBank30 : Q) := by decide +kernel

def sqBank30 : Q := 4145414838928191724928497460819215971131
theorem sqrtBank30 :
    ((sqBank30 ^ 2) : Q) ≤ (dBank30 : Q) ∧
    (dBank30 : Q) < (((sqBank30 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank30Capacity :
    (((4 * sqBank30) * eb) : Q) > ((((3 * (up (bridgeHeight30 * eb))) + (2 * (up (entryWidth30 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight30 * eb)) : Q) < ((up (bridgeParent29 * eb)) : Q) ∧
    ((up (bridgeParent29 * eb)) : Q) < ((up (bridgeParent30 * eb)) : Q) ∧
    (((up (bridgeParent30 * eb)) + 3) : Q) < ((nb / dBank30) : Q) := by decide +kernel

theorem roundedBank30entry :
    ((2 * (((((nb / dBank30) + ((4 * sqBank30) * eb)) + (dBank30 * (up (entryWidth30 * eb)))) + (32 * mb)) + dBank30)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent30 * eb)) + 2) : Q) < ((nb / dBank30) : Q) ∧
    (((4 * sqBank30) * eb) : Q) < ((nb / dBank30) : Q) ∧
    ((((bridgeDegree30 * (((((nb / dBank30) + ((4 * sqBank30) * eb)) + (dBank30 * (up (entryWidth30 * eb)))) + (32 * mb)) + dBank30)) / ((3 * dBank30) * (up (bridgeHeight30 * eb)))) + (((1 / ((3 * bridgeDegree30) * b)) * (1 + (((up (entryWidth30 * eb)) + 1) / ((nb / dBank30) - 2)))) / bridgeParent29)) : Q) < ((entry30Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth30 * eb))) - ((up (bridgeParent30 * eb)) + (up (bridgeHeight30 * eb)))) - (up ((entry30Joint + xi) * ((dBank30 * mb) / bridgeDegree30)))) : Q) ≥ ((xi * ((dBank30 * mb) / bridgeDegree30)) : Q) ∧
    ((15 * ((nb / dBank30) + (dBank30 * ((up (entryWidth30 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank30) + (3 * (up (entryWidth30 * eb)))) + ((up (bridgeParent30 * eb)) + (up (bridgeHeight30 * eb))))) + (32 * dBank30)) : Q) ∧
    ((up (entryWidth30 * eb)) : Q) > (((max (up (bridgeParent30 * eb)) (up (bridgeHeight30 * eb))) + 6) : Q) ∧
    (((up (entryWidth30 * eb)) + 3) : Q) < ((nb / dBank30) : Q) := by decide +kernel

theorem roundedBank30cleanup :
    ((2 * (((((nb / dBank30) + ((4 * sqBank30) * eb)) + (dBank30 * (up (cleanWidth30 * eb)))) + (32 * mb)) + dBank30)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight30 * eb)) + 2) : Q) < ((nb / dBank30) : Q) ∧
    (((4 * sqBank30) * eb) : Q) < ((nb / dBank30) : Q) ∧
    ((((bridgeDegree30 * (((((nb / dBank30) + ((4 * sqBank30) * eb)) + (dBank30 * (up (cleanWidth30 * eb)))) + (32 * mb)) + dBank30)) / ((3 * dBank30) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree30) * b)) * (1 + (((up (cleanWidth30 * eb)) + 1) / ((nb / dBank30) - 2)))) / bridgeParent29)) : Q) < ((cleanup30Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth30 * eb))) - (up (bridgeHeight30 * eb))) - (up ((cleanup30Joint + xi) * ((dBank30 * mb) / bridgeDegree30)))) : Q) ≥ ((xi * ((dBank30 * mb) / bridgeDegree30)) : Q) ∧
    ((15 * ((nb / dBank30) + (dBank30 * ((up (cleanWidth30 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank30) + (3 * (up (cleanWidth30 * eb)))) + (up (bridgeHeight30 * eb)))) + (32 * dBank30)) : Q) ∧
    ((up (cleanWidth30 * eb)) : Q) > (((max (up (bridgeHeight30 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth30 * eb)) + 3) : Q) < ((nb / dBank30) : Q) := by decide +kernel

def dBank31 : Q := 17184464186804759496966903486362245187432412636244110790017677857033091641183657
theorem dBank31Bracket :
    ((((dBank31 - 2) ^ 3) * mb) : Q) < (((bridgeDegree31 ^ 3) * nb) : Q) ∧
    (((bridgeDegree31 ^ 3) * nb) : Q) ≤ (((dBank31 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank31 / 2))) + 1) : Q) = (dBank31 : Q) := by decide +kernel

def sqBank31 : Q := 4145414838928036584128429221500446863045
theorem sqrtBank31 :
    ((sqBank31 ^ 2) : Q) ≤ (dBank31 : Q) ∧
    (dBank31 : Q) < (((sqBank31 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank31Capacity :
    (((4 * sqBank31) * eb) : Q) > ((((3 * (up (bridgeHeight31 * eb))) + (2 * (up (entryWidth31 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight31 * eb)) : Q) < ((up (bridgeParent30 * eb)) : Q) ∧
    ((up (bridgeParent30 * eb)) : Q) < ((up (bridgeParent31 * eb)) : Q) ∧
    (((up (bridgeParent31 * eb)) + 3) : Q) < ((nb / dBank31) : Q) := by decide +kernel

theorem roundedBank31entry :
    ((2 * (((((nb / dBank31) + ((4 * sqBank31) * eb)) + (dBank31 * (up (entryWidth31 * eb)))) + (32 * mb)) + dBank31)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent31 * eb)) + 2) : Q) < ((nb / dBank31) : Q) ∧
    (((4 * sqBank31) * eb) : Q) < ((nb / dBank31) : Q) ∧
    ((((bridgeDegree31 * (((((nb / dBank31) + ((4 * sqBank31) * eb)) + (dBank31 * (up (entryWidth31 * eb)))) + (32 * mb)) + dBank31)) / ((3 * dBank31) * (up (bridgeHeight31 * eb)))) + (((1 / ((3 * bridgeDegree31) * b)) * (1 + (((up (entryWidth31 * eb)) + 1) / ((nb / dBank31) - 2)))) / bridgeParent30)) : Q) < ((entry31Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth31 * eb))) - ((up (bridgeParent31 * eb)) + (up (bridgeHeight31 * eb)))) - (up ((entry31Joint + xi) * ((dBank31 * mb) / bridgeDegree31)))) : Q) ≥ ((xi * ((dBank31 * mb) / bridgeDegree31)) : Q) ∧
    ((15 * ((nb / dBank31) + (dBank31 * ((up (entryWidth31 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank31) + (3 * (up (entryWidth31 * eb)))) + ((up (bridgeParent31 * eb)) + (up (bridgeHeight31 * eb))))) + (32 * dBank31)) : Q) ∧
    ((up (entryWidth31 * eb)) : Q) > (((max (up (bridgeParent31 * eb)) (up (bridgeHeight31 * eb))) + 6) : Q) ∧
    (((up (entryWidth31 * eb)) + 3) : Q) < ((nb / dBank31) : Q) := by decide +kernel

theorem roundedBank31cleanup :
    ((2 * (((((nb / dBank31) + ((4 * sqBank31) * eb)) + (dBank31 * (up (cleanWidth31 * eb)))) + (32 * mb)) + dBank31)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight31 * eb)) + 2) : Q) < ((nb / dBank31) : Q) ∧
    (((4 * sqBank31) * eb) : Q) < ((nb / dBank31) : Q) ∧
    ((((bridgeDegree31 * (((((nb / dBank31) + ((4 * sqBank31) * eb)) + (dBank31 * (up (cleanWidth31 * eb)))) + (32 * mb)) + dBank31)) / ((3 * dBank31) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree31) * b)) * (1 + (((up (cleanWidth31 * eb)) + 1) / ((nb / dBank31) - 2)))) / bridgeParent30)) : Q) < ((cleanup31Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth31 * eb))) - (up (bridgeHeight31 * eb))) - (up ((cleanup31Joint + xi) * ((dBank31 * mb) / bridgeDegree31)))) : Q) ≥ ((xi * ((dBank31 * mb) / bridgeDegree31)) : Q) ∧
    ((15 * ((nb / dBank31) + (dBank31 * ((up (cleanWidth31 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank31) + (3 * (up (cleanWidth31 * eb)))) + (up (bridgeHeight31 * eb)))) + (32 * dBank31)) : Q) ∧
    ((up (cleanWidth31 * eb)) : Q) > (((max (up (bridgeHeight31 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth31 * eb)) + 3) : Q) < ((nb / dBank31) : Q) := by decide +kernel

def dBank32 : Q := 17184464186804333964334441736756133642814751837872281378856541195244576901683319
theorem dBank32Bracket :
    ((((dBank32 - 2) ^ 3) * mb) : Q) < (((bridgeDegree32 ^ 3) * nb) : Q) ∧
    (((bridgeDegree32 ^ 3) * nb) : Q) ≤ (((dBank32 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank32 / 2))) + 1) : Q) = (dBank32 : Q) := by decide +kernel

def sqBank32 : Q := 4145414838927985258428952086567347382711
theorem sqrtBank32 :
    ((sqBank32 ^ 2) : Q) ≤ (dBank32 : Q) ∧
    (dBank32 : Q) < (((sqBank32 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank32Capacity :
    (((4 * sqBank32) * eb) : Q) > ((((3 * (up (bridgeHeight32 * eb))) + (2 * (up (entryWidth32 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight32 * eb)) : Q) < ((up (bridgeParent31 * eb)) : Q) ∧
    ((up (bridgeParent31 * eb)) : Q) < ((up (bridgeParent32 * eb)) : Q) ∧
    (((up (bridgeParent32 * eb)) + 3) : Q) < ((nb / dBank32) : Q) := by decide +kernel

theorem roundedBank32entry :
    ((2 * (((((nb / dBank32) + ((4 * sqBank32) * eb)) + (dBank32 * (up (entryWidth32 * eb)))) + (32 * mb)) + dBank32)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent32 * eb)) + 2) : Q) < ((nb / dBank32) : Q) ∧
    (((4 * sqBank32) * eb) : Q) < ((nb / dBank32) : Q) ∧
    ((((bridgeDegree32 * (((((nb / dBank32) + ((4 * sqBank32) * eb)) + (dBank32 * (up (entryWidth32 * eb)))) + (32 * mb)) + dBank32)) / ((3 * dBank32) * (up (bridgeHeight32 * eb)))) + (((1 / ((3 * bridgeDegree32) * b)) * (1 + (((up (entryWidth32 * eb)) + 1) / ((nb / dBank32) - 2)))) / bridgeParent31)) : Q) < ((entry32Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth32 * eb))) - ((up (bridgeParent32 * eb)) + (up (bridgeHeight32 * eb)))) - (up ((entry32Joint + xi) * ((dBank32 * mb) / bridgeDegree32)))) : Q) ≥ ((xi * ((dBank32 * mb) / bridgeDegree32)) : Q) ∧
    ((15 * ((nb / dBank32) + (dBank32 * ((up (entryWidth32 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank32) + (3 * (up (entryWidth32 * eb)))) + ((up (bridgeParent32 * eb)) + (up (bridgeHeight32 * eb))))) + (32 * dBank32)) : Q) ∧
    ((up (entryWidth32 * eb)) : Q) > (((max (up (bridgeParent32 * eb)) (up (bridgeHeight32 * eb))) + 6) : Q) ∧
    (((up (entryWidth32 * eb)) + 3) : Q) < ((nb / dBank32) : Q) := by decide +kernel

theorem roundedBank32cleanup :
    ((2 * (((((nb / dBank32) + ((4 * sqBank32) * eb)) + (dBank32 * (up (cleanWidth32 * eb)))) + (32 * mb)) + dBank32)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight32 * eb)) + 2) : Q) < ((nb / dBank32) : Q) ∧
    (((4 * sqBank32) * eb) : Q) < ((nb / dBank32) : Q) ∧
    ((((bridgeDegree32 * (((((nb / dBank32) + ((4 * sqBank32) * eb)) + (dBank32 * (up (cleanWidth32 * eb)))) + (32 * mb)) + dBank32)) / ((3 * dBank32) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree32) * b)) * (1 + (((up (cleanWidth32 * eb)) + 1) / ((nb / dBank32) - 2)))) / bridgeParent31)) : Q) < ((cleanup32Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth32 * eb))) - (up (bridgeHeight32 * eb))) - (up ((cleanup32Joint + xi) * ((dBank32 * mb) / bridgeDegree32)))) : Q) ≥ ((xi * ((dBank32 * mb) / bridgeDegree32)) : Q) ∧
    ((15 * ((nb / dBank32) + (dBank32 * ((up (cleanWidth32 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank32) + (3 * (up (cleanWidth32 * eb)))) + (up (bridgeHeight32 * eb)))) + (32 * dBank32)) : Q) ∧
    ((up (cleanWidth32 * eb)) : Q) > (((max (up (bridgeHeight32 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth32 * eb)) + 3) : Q) < ((nb / dBank32) : Q) := by decide +kernel

def dBank33 : Q := 17184464186804193184088356668648724766088060910673755028568470729023922806434041
theorem dBank33Bracket :
    ((((dBank33 - 2) ^ 3) * mb) : Q) < (((bridgeDegree33 ^ 3) * nb) : Q) ∧
    (((bridgeDegree33 ^ 3) * nb) : Q) ≤ (((dBank33 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank33 / 2))) + 1) : Q) = (dBank33 : Q) := by decide +kernel

def sqBank33 : Q := 4145414838927968278192768839521950968845
theorem sqrtBank33 :
    ((sqBank33 ^ 2) : Q) ≤ (dBank33 : Q) ∧
    (dBank33 : Q) < (((sqBank33 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank33Capacity :
    (((4 * sqBank33) * eb) : Q) > ((((3 * (up (bridgeHeight33 * eb))) + (2 * (up (entryWidth33 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight33 * eb)) : Q) < ((up (bridgeParent32 * eb)) : Q) ∧
    ((up (bridgeParent32 * eb)) : Q) < ((up (bridgeParent33 * eb)) : Q) ∧
    (((up (bridgeParent33 * eb)) + 3) : Q) < ((nb / dBank33) : Q) := by decide +kernel

theorem roundedBank33entry :
    ((2 * (((((nb / dBank33) + ((4 * sqBank33) * eb)) + (dBank33 * (up (entryWidth33 * eb)))) + (32 * mb)) + dBank33)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent33 * eb)) + 2) : Q) < ((nb / dBank33) : Q) ∧
    (((4 * sqBank33) * eb) : Q) < ((nb / dBank33) : Q) ∧
    ((((bridgeDegree33 * (((((nb / dBank33) + ((4 * sqBank33) * eb)) + (dBank33 * (up (entryWidth33 * eb)))) + (32 * mb)) + dBank33)) / ((3 * dBank33) * (up (bridgeHeight33 * eb)))) + (((1 / ((3 * bridgeDegree33) * b)) * (1 + (((up (entryWidth33 * eb)) + 1) / ((nb / dBank33) - 2)))) / bridgeParent32)) : Q) < ((entry33Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth33 * eb))) - ((up (bridgeParent33 * eb)) + (up (bridgeHeight33 * eb)))) - (up ((entry33Joint + xi) * ((dBank33 * mb) / bridgeDegree33)))) : Q) ≥ ((xi * ((dBank33 * mb) / bridgeDegree33)) : Q) ∧
    ((15 * ((nb / dBank33) + (dBank33 * ((up (entryWidth33 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank33) + (3 * (up (entryWidth33 * eb)))) + ((up (bridgeParent33 * eb)) + (up (bridgeHeight33 * eb))))) + (32 * dBank33)) : Q) ∧
    ((up (entryWidth33 * eb)) : Q) > (((max (up (bridgeParent33 * eb)) (up (bridgeHeight33 * eb))) + 6) : Q) ∧
    (((up (entryWidth33 * eb)) + 3) : Q) < ((nb / dBank33) : Q) := by decide +kernel

theorem roundedBank33cleanup :
    ((2 * (((((nb / dBank33) + ((4 * sqBank33) * eb)) + (dBank33 * (up (cleanWidth33 * eb)))) + (32 * mb)) + dBank33)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight33 * eb)) + 2) : Q) < ((nb / dBank33) : Q) ∧
    (((4 * sqBank33) * eb) : Q) < ((nb / dBank33) : Q) ∧
    ((((bridgeDegree33 * (((((nb / dBank33) + ((4 * sqBank33) * eb)) + (dBank33 * (up (cleanWidth33 * eb)))) + (32 * mb)) + dBank33)) / ((3 * dBank33) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree33) * b)) * (1 + (((up (cleanWidth33 * eb)) + 1) / ((nb / dBank33) - 2)))) / bridgeParent32)) : Q) < ((cleanup33Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth33 * eb))) - (up (bridgeHeight33 * eb))) - (up ((cleanup33Joint + xi) * ((dBank33 * mb) / bridgeDegree33)))) : Q) ≥ ((xi * ((dBank33 * mb) / bridgeDegree33)) : Q) ∧
    ((15 * ((nb / dBank33) + (dBank33 * ((up (cleanWidth33 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank33) + (3 * (up (cleanWidth33 * eb)))) + (up (bridgeHeight33 * eb)))) + (32 * dBank33)) : Q) ∧
    ((up (cleanWidth33 * eb)) : Q) > (((max (up (bridgeHeight33 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth33 * eb)) + 3) : Q) < ((nb / dBank33) : Q) := by decide +kernel

def dBank34 : Q := 17184464186804146609334328720952439809358664143109411751160245727045330843089687
theorem dBank34Bracket :
    ((((dBank34 - 2) ^ 3) * mb) : Q) < (((bridgeDegree34 ^ 3) * nb) : Q) ∧
    (((bridgeDegree34 ^ 3) * nb) : Q) ≤ (((dBank34 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank34 / 2))) + 1) : Q) = (dBank34 : Q) := by decide +kernel

def sqBank34 : Q := 4145414838927962660569944872371346142390
theorem sqrtBank34 :
    ((sqBank34 ^ 2) : Q) ≤ (dBank34 : Q) ∧
    (dBank34 : Q) < (((sqBank34 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank34Capacity :
    (((4 * sqBank34) * eb) : Q) > ((((3 * (up (bridgeHeight34 * eb))) + (2 * (up (entryWidth34 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight34 * eb)) : Q) < ((up (bridgeParent33 * eb)) : Q) ∧
    ((up (bridgeParent33 * eb)) : Q) < ((up (bridgeParent34 * eb)) : Q) ∧
    (((up (bridgeParent34 * eb)) + 3) : Q) < ((nb / dBank34) : Q) := by decide +kernel

theorem roundedBank34entry :
    ((2 * (((((nb / dBank34) + ((4 * sqBank34) * eb)) + (dBank34 * (up (entryWidth34 * eb)))) + (32 * mb)) + dBank34)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent34 * eb)) + 2) : Q) < ((nb / dBank34) : Q) ∧
    (((4 * sqBank34) * eb) : Q) < ((nb / dBank34) : Q) ∧
    ((((bridgeDegree34 * (((((nb / dBank34) + ((4 * sqBank34) * eb)) + (dBank34 * (up (entryWidth34 * eb)))) + (32 * mb)) + dBank34)) / ((3 * dBank34) * (up (bridgeHeight34 * eb)))) + (((1 / ((3 * bridgeDegree34) * b)) * (1 + (((up (entryWidth34 * eb)) + 1) / ((nb / dBank34) - 2)))) / bridgeParent33)) : Q) < ((entry34Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth34 * eb))) - ((up (bridgeParent34 * eb)) + (up (bridgeHeight34 * eb)))) - (up ((entry34Joint + xi) * ((dBank34 * mb) / bridgeDegree34)))) : Q) ≥ ((xi * ((dBank34 * mb) / bridgeDegree34)) : Q) ∧
    ((15 * ((nb / dBank34) + (dBank34 * ((up (entryWidth34 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank34) + (3 * (up (entryWidth34 * eb)))) + ((up (bridgeParent34 * eb)) + (up (bridgeHeight34 * eb))))) + (32 * dBank34)) : Q) ∧
    ((up (entryWidth34 * eb)) : Q) > (((max (up (bridgeParent34 * eb)) (up (bridgeHeight34 * eb))) + 6) : Q) ∧
    (((up (entryWidth34 * eb)) + 3) : Q) < ((nb / dBank34) : Q) := by decide +kernel

theorem roundedBank34cleanup :
    ((2 * (((((nb / dBank34) + ((4 * sqBank34) * eb)) + (dBank34 * (up (cleanWidth34 * eb)))) + (32 * mb)) + dBank34)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight34 * eb)) + 2) : Q) < ((nb / dBank34) : Q) ∧
    (((4 * sqBank34) * eb) : Q) < ((nb / dBank34) : Q) ∧
    ((((bridgeDegree34 * (((((nb / dBank34) + ((4 * sqBank34) * eb)) + (dBank34 * (up (cleanWidth34 * eb)))) + (32 * mb)) + dBank34)) / ((3 * dBank34) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree34) * b)) * (1 + (((up (cleanWidth34 * eb)) + 1) / ((nb / dBank34) - 2)))) / bridgeParent33)) : Q) < ((cleanup34Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth34 * eb))) - (up (bridgeHeight34 * eb))) - (up ((cleanup34Joint + xi) * ((dBank34 * mb) / bridgeDegree34)))) : Q) ≥ ((xi * ((dBank34 * mb) / bridgeDegree34)) : Q) ∧
    ((15 * ((nb / dBank34) + (dBank34 * ((up (cleanWidth34 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank34) + (3 * (up (cleanWidth34 * eb)))) + (up (bridgeHeight34 * eb)))) + (32 * dBank34)) : Q) ∧
    ((up (cleanWidth34 * eb)) : Q) > (((max (up (bridgeHeight34 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth34 * eb)) + 3) : Q) < ((nb / dBank34) : Q) := by decide +kernel

def dBank35 : Q := 17184464186804131200867778285922610931837176241305390745371894709359281729977789
theorem dBank35Bracket :
    ((((dBank35 - 2) ^ 3) * mb) : Q) < (((bridgeDegree35 ^ 3) * nb) : Q) ∧
    (((bridgeDegree35 ^ 3) * nb) : Q) ≤ (((dBank35 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank35 / 2))) + 1) : Q) = (dBank35 : Q) := by decide +kernel

def sqBank35 : Q := 4145414838927960802074818432892297012356
theorem sqrtBank35 :
    ((sqBank35 ^ 2) : Q) ≤ (dBank35 : Q) ∧
    (dBank35 : Q) < (((sqBank35 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank35Capacity :
    (((4 * sqBank35) * eb) : Q) > ((((3 * (up (bridgeHeight35 * eb))) + (2 * (up (entryWidth35 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight35 * eb)) : Q) < ((up (bridgeParent34 * eb)) : Q) ∧
    ((up (bridgeParent34 * eb)) : Q) < ((up (bridgeParent35 * eb)) : Q) ∧
    (((up (bridgeParent35 * eb)) + 3) : Q) < ((nb / dBank35) : Q) := by decide +kernel

theorem roundedBank35entry :
    ((2 * (((((nb / dBank35) + ((4 * sqBank35) * eb)) + (dBank35 * (up (entryWidth35 * eb)))) + (32 * mb)) + dBank35)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent35 * eb)) + 2) : Q) < ((nb / dBank35) : Q) ∧
    (((4 * sqBank35) * eb) : Q) < ((nb / dBank35) : Q) ∧
    ((((bridgeDegree35 * (((((nb / dBank35) + ((4 * sqBank35) * eb)) + (dBank35 * (up (entryWidth35 * eb)))) + (32 * mb)) + dBank35)) / ((3 * dBank35) * (up (bridgeHeight35 * eb)))) + (((1 / ((3 * bridgeDegree35) * b)) * (1 + (((up (entryWidth35 * eb)) + 1) / ((nb / dBank35) - 2)))) / bridgeParent34)) : Q) < ((entry35Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth35 * eb))) - ((up (bridgeParent35 * eb)) + (up (bridgeHeight35 * eb)))) - (up ((entry35Joint + xi) * ((dBank35 * mb) / bridgeDegree35)))) : Q) ≥ ((xi * ((dBank35 * mb) / bridgeDegree35)) : Q) ∧
    ((15 * ((nb / dBank35) + (dBank35 * ((up (entryWidth35 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank35) + (3 * (up (entryWidth35 * eb)))) + ((up (bridgeParent35 * eb)) + (up (bridgeHeight35 * eb))))) + (32 * dBank35)) : Q) ∧
    ((up (entryWidth35 * eb)) : Q) > (((max (up (bridgeParent35 * eb)) (up (bridgeHeight35 * eb))) + 6) : Q) ∧
    (((up (entryWidth35 * eb)) + 3) : Q) < ((nb / dBank35) : Q) := by decide +kernel

theorem roundedBank35cleanup :
    ((2 * (((((nb / dBank35) + ((4 * sqBank35) * eb)) + (dBank35 * (up (cleanWidth35 * eb)))) + (32 * mb)) + dBank35)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight35 * eb)) + 2) : Q) < ((nb / dBank35) : Q) ∧
    (((4 * sqBank35) * eb) : Q) < ((nb / dBank35) : Q) ∧
    ((((bridgeDegree35 * (((((nb / dBank35) + ((4 * sqBank35) * eb)) + (dBank35 * (up (cleanWidth35 * eb)))) + (32 * mb)) + dBank35)) / ((3 * dBank35) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree35) * b)) * (1 + (((up (cleanWidth35 * eb)) + 1) / ((nb / dBank35) - 2)))) / bridgeParent34)) : Q) < ((cleanup35Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth35 * eb))) - (up (bridgeHeight35 * eb))) - (up ((cleanup35Joint + xi) * ((dBank35 * mb) / bridgeDegree35)))) : Q) ≥ ((xi * ((dBank35 * mb) / bridgeDegree35)) : Q) ∧
    ((15 * ((nb / dBank35) + (dBank35 * ((up (cleanWidth35 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank35) + (3 * (up (cleanWidth35 * eb)))) + (up (bridgeHeight35 * eb)))) + (32 * dBank35)) : Q) ∧
    ((up (cleanWidth35 * eb)) : Q) > (((max (up (bridgeHeight35 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth35 * eb)) + 3) : Q) < ((nb / dBank35) : Q) := by decide +kernel

def dBank36 : Q := 17184464186804126103238249348281390000814742162091963300991906889792490666977607
theorem dBank36Bracket :
    ((((dBank36 - 2) ^ 3) * mb) : Q) < (((bridgeDegree36 ^ 3) * nb) : Q) ∧
    (((bridgeDegree36 ^ 3) * nb) : Q) ≤ (((dBank36 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank36 / 2))) + 1) : Q) = (dBank36 : Q) := by decide +kernel

def sqBank36 : Q := 4145414838927960187223262315057352283316
theorem sqrtBank36 :
    ((sqBank36 ^ 2) : Q) ≤ (dBank36 : Q) ∧
    (dBank36 : Q) < (((sqBank36 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank36Capacity :
    (((4 * sqBank36) * eb) : Q) > ((((3 * (up (bridgeHeight36 * eb))) + (2 * (up (entryWidth36 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight36 * eb)) : Q) < ((up (bridgeParent35 * eb)) : Q) ∧
    ((up (bridgeParent35 * eb)) : Q) < ((up (bridgeParent36 * eb)) : Q) ∧
    (((up (bridgeParent36 * eb)) + 3) : Q) < ((nb / dBank36) : Q) := by decide +kernel

theorem roundedBank36entry :
    ((2 * (((((nb / dBank36) + ((4 * sqBank36) * eb)) + (dBank36 * (up (entryWidth36 * eb)))) + (32 * mb)) + dBank36)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent36 * eb)) + 2) : Q) < ((nb / dBank36) : Q) ∧
    (((4 * sqBank36) * eb) : Q) < ((nb / dBank36) : Q) ∧
    ((((bridgeDegree36 * (((((nb / dBank36) + ((4 * sqBank36) * eb)) + (dBank36 * (up (entryWidth36 * eb)))) + (32 * mb)) + dBank36)) / ((3 * dBank36) * (up (bridgeHeight36 * eb)))) + (((1 / ((3 * bridgeDegree36) * b)) * (1 + (((up (entryWidth36 * eb)) + 1) / ((nb / dBank36) - 2)))) / bridgeParent35)) : Q) < ((entry36Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth36 * eb))) - ((up (bridgeParent36 * eb)) + (up (bridgeHeight36 * eb)))) - (up ((entry36Joint + xi) * ((dBank36 * mb) / bridgeDegree36)))) : Q) ≥ ((xi * ((dBank36 * mb) / bridgeDegree36)) : Q) ∧
    ((15 * ((nb / dBank36) + (dBank36 * ((up (entryWidth36 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank36) + (3 * (up (entryWidth36 * eb)))) + ((up (bridgeParent36 * eb)) + (up (bridgeHeight36 * eb))))) + (32 * dBank36)) : Q) ∧
    ((up (entryWidth36 * eb)) : Q) > (((max (up (bridgeParent36 * eb)) (up (bridgeHeight36 * eb))) + 6) : Q) ∧
    (((up (entryWidth36 * eb)) + 3) : Q) < ((nb / dBank36) : Q) := by decide +kernel

theorem roundedBank36cleanup :
    ((2 * (((((nb / dBank36) + ((4 * sqBank36) * eb)) + (dBank36 * (up (cleanWidth36 * eb)))) + (32 * mb)) + dBank36)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight36 * eb)) + 2) : Q) < ((nb / dBank36) : Q) ∧
    (((4 * sqBank36) * eb) : Q) < ((nb / dBank36) : Q) ∧
    ((((bridgeDegree36 * (((((nb / dBank36) + ((4 * sqBank36) * eb)) + (dBank36 * (up (cleanWidth36 * eb)))) + (32 * mb)) + dBank36)) / ((3 * dBank36) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree36) * b)) * (1 + (((up (cleanWidth36 * eb)) + 1) / ((nb / dBank36) - 2)))) / bridgeParent35)) : Q) < ((cleanup36Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth36 * eb))) - (up (bridgeHeight36 * eb))) - (up ((cleanup36Joint + xi) * ((dBank36 * mb) / bridgeDegree36)))) : Q) ≥ ((xi * ((dBank36 * mb) / bridgeDegree36)) : Q) ∧
    ((15 * ((nb / dBank36) + (dBank36 * ((up (cleanWidth36 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank36) + (3 * (up (cleanWidth36 * eb)))) + (up (bridgeHeight36 * eb)))) + (32 * dBank36)) : Q) ∧
    ((up (cleanWidth36 * eb)) : Q) > (((max (up (bridgeHeight36 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth36 * eb)) + 3) : Q) < ((nb / dBank36) : Q) := by decide +kernel

def dBank37 : Q := 17184464186804124416774075302144782745861734797263808413877619375970301626734857
theorem dBank37Bracket :
    ((((dBank37 - 2) ^ 3) * mb) : Q) < (((bridgeDegree37 ^ 3) * nb) : Q) ∧
    (((bridgeDegree37 ^ 3) * nb) : Q) ≤ (((dBank37 ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank37 / 2))) + 1) : Q) = (dBank37 : Q) := by decide +kernel

def sqBank37 : Q := 4145414838927959983810064893991679059755
theorem sqrtBank37 :
    ((sqBank37 ^ 2) : Q) ≤ (dBank37 : Q) ∧
    (dBank37 : Q) < (((sqBank37 + 1) ^ 2) : Q) := by decide +kernel

theorem Bank37Capacity :
    (((4 * sqBank37) * eb) : Q) > ((((3 * (up (bridgeHeight37 * eb))) + (2 * (up (entryWidth37 * eb)))) + (100 * mb)) : Q) ∧
    ((up (bridgeHeight37 * eb)) : Q) < ((up (bridgeParent36 * eb)) : Q) ∧
    ((up (bridgeParent36 * eb)) : Q) < ((up (bridgeParent37 * eb)) : Q) ∧
    (((up (bridgeParent37 * eb)) + 3) : Q) < ((nb / dBank37) : Q) := by decide +kernel

theorem roundedBank37entry :
    ((2 * (((((nb / dBank37) + ((4 * sqBank37) * eb)) + (dBank37 * (up (entryWidth37 * eb)))) + (32 * mb)) + dBank37)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeParent37 * eb)) + 2) : Q) < ((nb / dBank37) : Q) ∧
    (((4 * sqBank37) * eb) : Q) < ((nb / dBank37) : Q) ∧
    ((((bridgeDegree37 * (((((nb / dBank37) + ((4 * sqBank37) * eb)) + (dBank37 * (up (entryWidth37 * eb)))) + (32 * mb)) + dBank37)) / ((3 * dBank37) * (up (bridgeHeight37 * eb)))) + (((1 / ((3 * bridgeDegree37) * b)) * (1 + (((up (entryWidth37 * eb)) + 1) / ((nb / dBank37) - 2)))) / bridgeParent36)) : Q) < ((entry37Joint + xi) : Q) ∧
    ((((2 * (up (entryWidth37 * eb))) - ((up (bridgeParent37 * eb)) + (up (bridgeHeight37 * eb)))) - (up ((entry37Joint + xi) * ((dBank37 * mb) / bridgeDegree37)))) : Q) ≥ ((xi * ((dBank37 * mb) / bridgeDegree37)) : Q) ∧
    ((15 * ((nb / dBank37) + (dBank37 * ((up (entryWidth37 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank37) + (3 * (up (entryWidth37 * eb)))) + ((up (bridgeParent37 * eb)) + (up (bridgeHeight37 * eb))))) + (32 * dBank37)) : Q) ∧
    ((up (entryWidth37 * eb)) : Q) > (((max (up (bridgeParent37 * eb)) (up (bridgeHeight37 * eb))) + 6) : Q) ∧
    (((up (entryWidth37 * eb)) + 3) : Q) < ((nb / dBank37) : Q) := by decide +kernel

theorem roundedBank37cleanup :
    ((2 * (((((nb / dBank37) + ((4 * sqBank37) * eb)) + (dBank37 * (up (cleanWidth37 * eb)))) + (32 * mb)) + dBank37)) : Q) < ((nb - 1) : Q) ∧
    (((up (bridgeHeight37 * eb)) + 2) : Q) < ((nb / dBank37) : Q) ∧
    (((4 * sqBank37) * eb) : Q) < ((nb / dBank37) : Q) ∧
    ((((bridgeDegree37 * (((((nb / dBank37) + ((4 * sqBank37) * eb)) + (dBank37 * (up (cleanWidth37 * eb)))) + (32 * mb)) + dBank37)) / ((3 * dBank37) * (up (1 * eb)))) + (((1 / ((3 * bridgeDegree37) * b)) * (1 + (((up (cleanWidth37 * eb)) + 1) / ((nb / dBank37) - 2)))) / bridgeParent36)) : Q) < ((cleanup37Joint + xi) : Q) ∧
    ((((2 * (up (cleanWidth37 * eb))) - (up (bridgeHeight37 * eb))) - (up ((cleanup37Joint + xi) * ((dBank37 * mb) / bridgeDegree37)))) : Q) ≥ ((xi * ((dBank37 * mb) / bridgeDegree37)) : Q) ∧
    ((15 * ((nb / dBank37) + (dBank37 * ((up (cleanWidth37 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank37) + (3 * (up (cleanWidth37 * eb)))) + (up (bridgeHeight37 * eb)))) + (32 * dBank37)) : Q) ∧
    ((up (cleanWidth37 * eb)) : Q) > (((max (up (bridgeHeight37 * eb)) (up (1 * eb))) + 6) : Q) ∧
    (((up (cleanWidth37 * eb)) + 3) : Q) < ((nb / dBank37) : Q) := by decide +kernel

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
#print axioms dTier148Bracket
#print axioms sqrtTier148
#print axioms roundedTier148
#print axioms dTier149Bracket
#print axioms sqrtTier149
#print axioms roundedTier149
#print axioms dTier150Bracket
#print axioms sqrtTier150
#print axioms roundedTier150
#print axioms dTier151Bracket
#print axioms sqrtTier151
#print axioms roundedTier151
#print axioms dTier152Bracket
#print axioms sqrtTier152
#print axioms roundedTier152
#print axioms dTier153Bracket
#print axioms sqrtTier153
#print axioms roundedTier153
#print axioms dTier154Bracket
#print axioms sqrtTier154
#print axioms roundedTier154
#print axioms dTier155Bracket
#print axioms sqrtTier155
#print axioms roundedTier155
#print axioms dTier156Bracket
#print axioms sqrtTier156
#print axioms roundedTier156
#print axioms dTier157Bracket
#print axioms sqrtTier157
#print axioms roundedTier157
#print axioms dTier158Bracket
#print axioms sqrtTier158
#print axioms roundedTier158
#print axioms dTier159Bracket
#print axioms sqrtTier159
#print axioms roundedTier159
#print axioms dTier160Bracket
#print axioms sqrtTier160
#print axioms roundedTier160
#print axioms dTier161Bracket
#print axioms sqrtTier161
#print axioms roundedTier161
#print axioms dTier162Bracket
#print axioms sqrtTier162
#print axioms roundedTier162
#print axioms dTier163Bracket
#print axioms sqrtTier163
#print axioms roundedTier163
#print axioms dTier164Bracket
#print axioms sqrtTier164
#print axioms roundedTier164
#print axioms dTier165Bracket
#print axioms sqrtTier165
#print axioms roundedTier165
#print axioms dTier166Bracket
#print axioms sqrtTier166
#print axioms roundedTier166
#print axioms dTier167Bracket
#print axioms sqrtTier167
#print axioms roundedTier167
#print axioms dTier168Bracket
#print axioms sqrtTier168
#print axioms roundedTier168
#print axioms dTier169Bracket
#print axioms sqrtTier169
#print axioms roundedTier169
#print axioms dTier170Bracket
#print axioms sqrtTier170
#print axioms roundedTier170
#print axioms dTier171Bracket
#print axioms sqrtTier171
#print axioms roundedTier171
#print axioms dTier172Bracket
#print axioms sqrtTier172
#print axioms roundedTier172
#print axioms dTier173Bracket
#print axioms sqrtTier173
#print axioms roundedTier173
#print axioms dTier174Bracket
#print axioms sqrtTier174
#print axioms roundedTier174
#print axioms dTier175Bracket
#print axioms sqrtTier175
#print axioms roundedTier175
#print axioms dTier176Bracket
#print axioms sqrtTier176
#print axioms roundedTier176
#print axioms dTier177Bracket
#print axioms sqrtTier177
#print axioms roundedTier177
#print axioms dTier178Bracket
#print axioms sqrtTier178
#print axioms roundedTier178
#print axioms dTier179Bracket
#print axioms sqrtTier179
#print axioms roundedTier179
#print axioms dTier180Bracket
#print axioms sqrtTier180
#print axioms roundedTier180
#print axioms dTier181Bracket
#print axioms sqrtTier181
#print axioms roundedTier181
#print axioms dTier182Bracket
#print axioms sqrtTier182
#print axioms roundedTier182
#print axioms dTier183Bracket
#print axioms sqrtTier183
#print axioms roundedTier183
#print axioms dTier184Bracket
#print axioms sqrtTier184
#print axioms roundedTier184
#print axioms dTier185Bracket
#print axioms sqrtTier185
#print axioms roundedTier185
#print axioms dTier186Bracket
#print axioms sqrtTier186
#print axioms roundedTier186
#print axioms dTier187Bracket
#print axioms sqrtTier187
#print axioms roundedTier187
#print axioms dTier188Bracket
#print axioms sqrtTier188
#print axioms roundedTier188
#print axioms dTier189Bracket
#print axioms sqrtTier189
#print axioms roundedTier189
#print axioms dTier190Bracket
#print axioms sqrtTier190
#print axioms roundedTier190
#print axioms dTier191Bracket
#print axioms sqrtTier191
#print axioms roundedTier191
#print axioms dTier192Bracket
#print axioms sqrtTier192
#print axioms roundedTier192
#print axioms dTier193Bracket
#print axioms sqrtTier193
#print axioms roundedTier193
#print axioms dTier194Bracket
#print axioms sqrtTier194
#print axioms roundedTier194
#print axioms dTier195Bracket
#print axioms sqrtTier195
#print axioms roundedTier195
#print axioms dTier196Bracket
#print axioms sqrtTier196
#print axioms roundedTier196
#print axioms dTier197Bracket
#print axioms sqrtTier197
#print axioms roundedTier197
#print axioms dTier198Bracket
#print axioms sqrtTier198
#print axioms roundedTier198
#print axioms dTier199Bracket
#print axioms sqrtTier199
#print axioms roundedTier199
#print axioms dTier200Bracket
#print axioms sqrtTier200
#print axioms roundedTier200
#print axioms dTier201Bracket
#print axioms sqrtTier201
#print axioms roundedTier201
#print axioms dTier202Bracket
#print axioms sqrtTier202
#print axioms roundedTier202
#print axioms dTier203Bracket
#print axioms sqrtTier203
#print axioms roundedTier203
#print axioms dTier204Bracket
#print axioms sqrtTier204
#print axioms roundedTier204
#print axioms dTier205Bracket
#print axioms sqrtTier205
#print axioms roundedTier205
#print axioms dTier206Bracket
#print axioms sqrtTier206
#print axioms roundedTier206
#print axioms dTier207Bracket
#print axioms sqrtTier207
#print axioms roundedTier207
#print axioms dTier208Bracket
#print axioms sqrtTier208
#print axioms roundedTier208
#print axioms dTier209Bracket
#print axioms sqrtTier209
#print axioms roundedTier209
#print axioms dTier210Bracket
#print axioms sqrtTier210
#print axioms roundedTier210
#print axioms dTier211Bracket
#print axioms sqrtTier211
#print axioms roundedTier211
#print axioms dTier212Bracket
#print axioms sqrtTier212
#print axioms roundedTier212
#print axioms dTier213Bracket
#print axioms sqrtTier213
#print axioms roundedTier213
#print axioms dTier214Bracket
#print axioms sqrtTier214
#print axioms roundedTier214
#print axioms dTier215Bracket
#print axioms sqrtTier215
#print axioms roundedTier215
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
#print axioms dBank12Bracket
#print axioms sqrtBank12
#print axioms Bank12Capacity
#print axioms roundedBank12entry
#print axioms roundedBank12cleanup
#print axioms dBank13Bracket
#print axioms sqrtBank13
#print axioms Bank13Capacity
#print axioms roundedBank13entry
#print axioms roundedBank13cleanup
#print axioms dBank14Bracket
#print axioms sqrtBank14
#print axioms Bank14Capacity
#print axioms roundedBank14entry
#print axioms roundedBank14cleanup
#print axioms dBank15Bracket
#print axioms sqrtBank15
#print axioms Bank15Capacity
#print axioms roundedBank15entry
#print axioms roundedBank15cleanup
#print axioms dBank16Bracket
#print axioms sqrtBank16
#print axioms Bank16Capacity
#print axioms roundedBank16entry
#print axioms roundedBank16cleanup
#print axioms dBank17Bracket
#print axioms sqrtBank17
#print axioms Bank17Capacity
#print axioms roundedBank17entry
#print axioms roundedBank17cleanup
#print axioms dBank18Bracket
#print axioms sqrtBank18
#print axioms Bank18Capacity
#print axioms roundedBank18entry
#print axioms roundedBank18cleanup
#print axioms dBank19Bracket
#print axioms sqrtBank19
#print axioms Bank19Capacity
#print axioms roundedBank19entry
#print axioms roundedBank19cleanup
#print axioms dBank20Bracket
#print axioms sqrtBank20
#print axioms Bank20Capacity
#print axioms roundedBank20entry
#print axioms roundedBank20cleanup
#print axioms dBank21Bracket
#print axioms sqrtBank21
#print axioms Bank21Capacity
#print axioms roundedBank21entry
#print axioms roundedBank21cleanup
#print axioms dBank22Bracket
#print axioms sqrtBank22
#print axioms Bank22Capacity
#print axioms roundedBank22entry
#print axioms roundedBank22cleanup
#print axioms dBank23Bracket
#print axioms sqrtBank23
#print axioms Bank23Capacity
#print axioms roundedBank23entry
#print axioms roundedBank23cleanup
#print axioms dBank24Bracket
#print axioms sqrtBank24
#print axioms Bank24Capacity
#print axioms roundedBank24entry
#print axioms roundedBank24cleanup
#print axioms dBank25Bracket
#print axioms sqrtBank25
#print axioms Bank25Capacity
#print axioms roundedBank25entry
#print axioms roundedBank25cleanup
#print axioms dBank26Bracket
#print axioms sqrtBank26
#print axioms Bank26Capacity
#print axioms roundedBank26entry
#print axioms roundedBank26cleanup
#print axioms dBank27Bracket
#print axioms sqrtBank27
#print axioms Bank27Capacity
#print axioms roundedBank27entry
#print axioms roundedBank27cleanup
#print axioms dBank28Bracket
#print axioms sqrtBank28
#print axioms Bank28Capacity
#print axioms roundedBank28entry
#print axioms roundedBank28cleanup
#print axioms dBank29Bracket
#print axioms sqrtBank29
#print axioms Bank29Capacity
#print axioms roundedBank29entry
#print axioms roundedBank29cleanup
#print axioms dBank30Bracket
#print axioms sqrtBank30
#print axioms Bank30Capacity
#print axioms roundedBank30entry
#print axioms roundedBank30cleanup
#print axioms dBank31Bracket
#print axioms sqrtBank31
#print axioms Bank31Capacity
#print axioms roundedBank31entry
#print axioms roundedBank31cleanup
#print axioms dBank32Bracket
#print axioms sqrtBank32
#print axioms Bank32Capacity
#print axioms roundedBank32entry
#print axioms roundedBank32cleanup
#print axioms dBank33Bracket
#print axioms sqrtBank33
#print axioms Bank33Capacity
#print axioms roundedBank33entry
#print axioms roundedBank33cleanup
#print axioms dBank34Bracket
#print axioms sqrtBank34
#print axioms Bank34Capacity
#print axioms roundedBank34entry
#print axioms roundedBank34cleanup
#print axioms dBank35Bracket
#print axioms sqrtBank35
#print axioms Bank35Capacity
#print axioms roundedBank35entry
#print axioms roundedBank35cleanup
#print axioms dBank36Bracket
#print axioms sqrtBank36
#print axioms Bank36Capacity
#print axioms roundedBank36entry
#print axioms roundedBank36cleanup
#print axioms dBank37Bracket
#print axioms sqrtBank37
#print axioms Bank37Capacity
#print axioms roundedBank37entry
#print axioms roundedBank37cleanup
end Rounded17
