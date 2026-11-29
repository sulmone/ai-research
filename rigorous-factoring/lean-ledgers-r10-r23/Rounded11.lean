import Round11

open Ledger
open Round11
namespace Rounded11
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 25130995372651916102038825853584056464013377528864359604825890082206749818481849
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 5013082422287899716678141184441980285750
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

theorem auxiliaryScale :
    ((up (auxWidth * eb)) : Q) > (((up (v * eb)) + 6) : Q) ∧
    ((up (v * eb)) : Q) < ((nb / 2) : Q) ∧
    (((4 * splitAt) - (2 * (up (auxWidth * eb)))) : Q) > ((12 * mb) : Q) ∧
    ((((2 * (up (auxWidth * eb))) - (up (v * eb))) - (up ((auxJoint + xi) * scaleOld))) : Q) > ((xi * scaleOld) : Q) := by decide +kernel

#print axioms dOldBracket
#print axioms allBandEndpoints
#print axioms activeStepGaps
#print axioms allNearEndpoints
#print axioms allFarEndpoints
#print axioms auxiliaryScale
end Rounded11
