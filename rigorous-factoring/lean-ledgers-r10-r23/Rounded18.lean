import Round18

open Ledger
open Round18
namespace Rounded18
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 20230451274984792462141254812135165453530768910735809481884841516176433603877889
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4497827394974688494815018811970266382794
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

def tupleBits : Q := (2 ^ 33)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((34 + 3) : Q) ∧
    ((1 / (2 ^ 53)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 26)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 53) - 26) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 53) - 1) : Q) > (29 : Q) ∧
    ((((tupleBits / 4) - 26) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def dBank : Q := 29053472066966560568451849599730177133221720097686583201852771521053685817766205
theorem dBankBracket :
    ((((dBank - 2) ^ 3) * mb) : Q) < (((ka ^ 3) * nb) : Q) ∧
    (((ka ^ 3) * nb) : Q) ≤ (((dBank ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank / 2))) + 1) : Q) = (dBank : Q) := by decide +kernel

def sqBank : Q := 5390127277436643292204507273558299912001
theorem sqrtBank :
    ((sqBank ^ 2) : Q) ≤ (dBank : Q) ∧
    (dBank : Q) < (((sqBank + 1) ^ 2) : Q) := by decide +kernel

theorem bankCapacity :
    (((4 * sqBank) * eb) : Q) > ((((3 * (up (v * eb))) + (2 * (up (boxWidth41 * eb)))) + (100 * mb)) : Q) ∧
    ((up (v * eb)) : Q) < ((nb - 2) : Q) := by decide +kernel

theorem roundedIdeal1 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth1 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent1 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth1 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (baseCeiling * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth1 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth1 * eb))) - (up (parent1 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth1 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth1 * eb)))) + (up (parent1 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth1 * eb)) : Q) > (((max (up (parent1 * eb)) (up (baseCeiling * eb))) + 6) : Q) ∧
    (((up (boxWidth1 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal2 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth2 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent2 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth2 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent1 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth2 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth2 * eb))) - (up (parent2 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth2 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth2 * eb)))) + (up (parent2 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth2 * eb)) : Q) > (((max (up (parent2 * eb)) (up (parent1 * eb))) + 6) : Q) ∧
    (((up (boxWidth2 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal3 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth3 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent3 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth3 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent2 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth3 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth3 * eb))) - (up (parent3 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth3 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth3 * eb)))) + (up (parent3 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth3 * eb)) : Q) > (((max (up (parent3 * eb)) (up (parent2 * eb))) + 6) : Q) ∧
    (((up (boxWidth3 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal4 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth4 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent4 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth4 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent3 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth4 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth4 * eb))) - (up (parent4 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth4 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth4 * eb)))) + (up (parent4 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth4 * eb)) : Q) > (((max (up (parent4 * eb)) (up (parent3 * eb))) + 6) : Q) ∧
    (((up (boxWidth4 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal5 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth5 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent5 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth5 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent4 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth5 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth5 * eb))) - (up (parent5 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth5 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth5 * eb)))) + (up (parent5 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth5 * eb)) : Q) > (((max (up (parent5 * eb)) (up (parent4 * eb))) + 6) : Q) ∧
    (((up (boxWidth5 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal6 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth6 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent6 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth6 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent5 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth6 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth6 * eb))) - (up (parent6 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth6 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth6 * eb)))) + (up (parent6 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth6 * eb)) : Q) > (((max (up (parent6 * eb)) (up (parent5 * eb))) + 6) : Q) ∧
    (((up (boxWidth6 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal7 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth7 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent7 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth7 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent6 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth7 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth7 * eb))) - (up (parent7 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth7 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth7 * eb)))) + (up (parent7 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth7 * eb)) : Q) > (((max (up (parent7 * eb)) (up (parent6 * eb))) + 6) : Q) ∧
    (((up (boxWidth7 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal8 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth8 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent8 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth8 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent7 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth8 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth8 * eb))) - (up (parent8 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth8 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth8 * eb)))) + (up (parent8 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth8 * eb)) : Q) > (((max (up (parent8 * eb)) (up (parent7 * eb))) + 6) : Q) ∧
    (((up (boxWidth8 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal9 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth9 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent9 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth9 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent8 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth9 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth9 * eb))) - (up (parent9 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth9 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth9 * eb)))) + (up (parent9 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth9 * eb)) : Q) > (((max (up (parent9 * eb)) (up (parent8 * eb))) + 6) : Q) ∧
    (((up (boxWidth9 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal10 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth10 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent10 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth10 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent9 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth10 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth10 * eb))) - (up (parent10 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth10 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth10 * eb)))) + (up (parent10 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth10 * eb)) : Q) > (((max (up (parent10 * eb)) (up (parent9 * eb))) + 6) : Q) ∧
    (((up (boxWidth10 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal11 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth11 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent11 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth11 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent10 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth11 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth11 * eb))) - (up (parent11 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth11 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth11 * eb)))) + (up (parent11 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth11 * eb)) : Q) > (((max (up (parent11 * eb)) (up (parent10 * eb))) + 6) : Q) ∧
    (((up (boxWidth11 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal12 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth12 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent12 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth12 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent11 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth12 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth12 * eb))) - (up (parent12 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth12 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth12 * eb)))) + (up (parent12 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth12 * eb)) : Q) > (((max (up (parent12 * eb)) (up (parent11 * eb))) + 6) : Q) ∧
    (((up (boxWidth12 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal13 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth13 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent13 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth13 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent12 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth13 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth13 * eb))) - (up (parent13 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth13 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth13 * eb)))) + (up (parent13 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth13 * eb)) : Q) > (((max (up (parent13 * eb)) (up (parent12 * eb))) + 6) : Q) ∧
    (((up (boxWidth13 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal14 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth14 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent14 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth14 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent13 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth14 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth14 * eb))) - (up (parent14 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth14 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth14 * eb)))) + (up (parent14 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth14 * eb)) : Q) > (((max (up (parent14 * eb)) (up (parent13 * eb))) + 6) : Q) ∧
    (((up (boxWidth14 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal15 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth15 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent15 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth15 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent14 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth15 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth15 * eb))) - (up (parent15 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth15 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth15 * eb)))) + (up (parent15 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth15 * eb)) : Q) > (((max (up (parent15 * eb)) (up (parent14 * eb))) + 6) : Q) ∧
    (((up (boxWidth15 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal16 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth16 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent16 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth16 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent15 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth16 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth16 * eb))) - (up (parent16 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth16 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth16 * eb)))) + (up (parent16 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth16 * eb)) : Q) > (((max (up (parent16 * eb)) (up (parent15 * eb))) + 6) : Q) ∧
    (((up (boxWidth16 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal17 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth17 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent17 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth17 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent16 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth17 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth17 * eb))) - (up (parent17 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth17 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth17 * eb)))) + (up (parent17 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth17 * eb)) : Q) > (((max (up (parent17 * eb)) (up (parent16 * eb))) + 6) : Q) ∧
    (((up (boxWidth17 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal18 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth18 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent18 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth18 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent17 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth18 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth18 * eb))) - (up (parent18 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth18 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth18 * eb)))) + (up (parent18 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth18 * eb)) : Q) > (((max (up (parent18 * eb)) (up (parent17 * eb))) + 6) : Q) ∧
    (((up (boxWidth18 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal19 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth19 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent19 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth19 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent18 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth19 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth19 * eb))) - (up (parent19 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth19 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth19 * eb)))) + (up (parent19 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth19 * eb)) : Q) > (((max (up (parent19 * eb)) (up (parent18 * eb))) + 6) : Q) ∧
    (((up (boxWidth19 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal20 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth20 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent20 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth20 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent19 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth20 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth20 * eb))) - (up (parent20 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth20 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth20 * eb)))) + (up (parent20 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth20 * eb)) : Q) > (((max (up (parent20 * eb)) (up (parent19 * eb))) + 6) : Q) ∧
    (((up (boxWidth20 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal21 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth21 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent21 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth21 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent20 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth21 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth21 * eb))) - (up (parent21 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth21 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth21 * eb)))) + (up (parent21 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth21 * eb)) : Q) > (((max (up (parent21 * eb)) (up (parent20 * eb))) + 6) : Q) ∧
    (((up (boxWidth21 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal22 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth22 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent22 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth22 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent21 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth22 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth22 * eb))) - (up (parent22 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth22 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth22 * eb)))) + (up (parent22 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth22 * eb)) : Q) > (((max (up (parent22 * eb)) (up (parent21 * eb))) + 6) : Q) ∧
    (((up (boxWidth22 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal23 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth23 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent23 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth23 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent22 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth23 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth23 * eb))) - (up (parent23 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth23 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth23 * eb)))) + (up (parent23 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth23 * eb)) : Q) > (((max (up (parent23 * eb)) (up (parent22 * eb))) + 6) : Q) ∧
    (((up (boxWidth23 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal24 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth24 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent24 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth24 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent23 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth24 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth24 * eb))) - (up (parent24 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth24 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth24 * eb)))) + (up (parent24 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth24 * eb)) : Q) > (((max (up (parent24 * eb)) (up (parent23 * eb))) + 6) : Q) ∧
    (((up (boxWidth24 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal25 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth25 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent25 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth25 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent24 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth25 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth25 * eb))) - (up (parent25 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth25 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth25 * eb)))) + (up (parent25 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth25 * eb)) : Q) > (((max (up (parent25 * eb)) (up (parent24 * eb))) + 6) : Q) ∧
    (((up (boxWidth25 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal26 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth26 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent26 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth26 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent25 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth26 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth26 * eb))) - (up (parent26 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth26 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth26 * eb)))) + (up (parent26 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth26 * eb)) : Q) > (((max (up (parent26 * eb)) (up (parent25 * eb))) + 6) : Q) ∧
    (((up (boxWidth26 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal27 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth27 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent27 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth27 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent26 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth27 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth27 * eb))) - (up (parent27 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth27 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth27 * eb)))) + (up (parent27 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth27 * eb)) : Q) > (((max (up (parent27 * eb)) (up (parent26 * eb))) + 6) : Q) ∧
    (((up (boxWidth27 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal28 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth28 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent28 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth28 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent27 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth28 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth28 * eb))) - (up (parent28 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth28 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth28 * eb)))) + (up (parent28 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth28 * eb)) : Q) > (((max (up (parent28 * eb)) (up (parent27 * eb))) + 6) : Q) ∧
    (((up (boxWidth28 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal29 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth29 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent29 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth29 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent28 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth29 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth29 * eb))) - (up (parent29 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth29 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth29 * eb)))) + (up (parent29 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth29 * eb)) : Q) > (((max (up (parent29 * eb)) (up (parent28 * eb))) + 6) : Q) ∧
    (((up (boxWidth29 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal30 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth30 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent30 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth30 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent29 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth30 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth30 * eb))) - (up (parent30 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth30 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth30 * eb)))) + (up (parent30 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth30 * eb)) : Q) > (((max (up (parent30 * eb)) (up (parent29 * eb))) + 6) : Q) ∧
    (((up (boxWidth30 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal31 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth31 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent31 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth31 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent30 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth31 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth31 * eb))) - (up (parent31 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth31 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth31 * eb)))) + (up (parent31 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth31 * eb)) : Q) > (((max (up (parent31 * eb)) (up (parent30 * eb))) + 6) : Q) ∧
    (((up (boxWidth31 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal32 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth32 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent32 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth32 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent31 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth32 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth32 * eb))) - (up (parent32 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth32 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth32 * eb)))) + (up (parent32 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth32 * eb)) : Q) > (((max (up (parent32 * eb)) (up (parent31 * eb))) + 6) : Q) ∧
    (((up (boxWidth32 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal33 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth33 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent33 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth33 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent32 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth33 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth33 * eb))) - (up (parent33 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth33 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth33 * eb)))) + (up (parent33 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth33 * eb)) : Q) > (((max (up (parent33 * eb)) (up (parent32 * eb))) + 6) : Q) ∧
    (((up (boxWidth33 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal34 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth34 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent34 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth34 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent33 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth34 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth34 * eb))) - (up (parent34 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth34 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth34 * eb)))) + (up (parent34 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth34 * eb)) : Q) > (((max (up (parent34 * eb)) (up (parent33 * eb))) + 6) : Q) ∧
    (((up (boxWidth34 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal35 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth35 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent35 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth35 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent34 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth35 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth35 * eb))) - (up (parent35 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth35 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth35 * eb)))) + (up (parent35 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth35 * eb)) : Q) > (((max (up (parent35 * eb)) (up (parent34 * eb))) + 6) : Q) ∧
    (((up (boxWidth35 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal36 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth36 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent36 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth36 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent35 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth36 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth36 * eb))) - (up (parent36 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth36 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth36 * eb)))) + (up (parent36 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth36 * eb)) : Q) > (((max (up (parent36 * eb)) (up (parent35 * eb))) + 6) : Q) ∧
    (((up (boxWidth36 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal37 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth37 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent37 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth37 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent36 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth37 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth37 * eb))) - (up (parent37 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth37 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth37 * eb)))) + (up (parent37 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth37 * eb)) : Q) > (((max (up (parent37 * eb)) (up (parent36 * eb))) + 6) : Q) ∧
    (((up (boxWidth37 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal38 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth38 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent38 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth38 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent37 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth38 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth38 * eb))) - (up (parent38 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth38 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth38 * eb)))) + (up (parent38 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth38 * eb)) : Q) > (((max (up (parent38 * eb)) (up (parent37 * eb))) + 6) : Q) ∧
    (((up (boxWidth38 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal39 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth39 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent39 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth39 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent38 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth39 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth39 * eb))) - (up (parent39 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth39 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth39 * eb)))) + (up (parent39 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth39 * eb)) : Q) > (((max (up (parent39 * eb)) (up (parent38 * eb))) + 6) : Q) ∧
    (((up (boxWidth39 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal40 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth40 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent40 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth40 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent39 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth40 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth40 * eb))) - (up (parent40 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth40 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth40 * eb)))) + (up (parent40 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth40 * eb)) : Q) > (((max (up (parent40 * eb)) (up (parent39 * eb))) + 6) : Q) ∧
    (((up (boxWidth40 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal41 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth41 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent41 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth41 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent40 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth41 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth41 * eb))) - ((up (parent41 * eb)) + (up (parent40 * eb)))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth41 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth41 * eb)))) + ((up (parent41 * eb)) + (up (parent40 * eb))))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth41 * eb)) : Q) > (((max (up (parent41 * eb)) (up (parent40 * eb))) + 6) : Q) ∧
    (((up (boxWidth41 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

#print axioms dOldBracket
#print axioms allBandEndpoints
#print axioms activeStepGaps
#print axioms allNearEndpoints
#print axioms allFarEndpoints
#print axioms symbolicTuple
#print axioms dBankBracket
#print axioms sqrtBank
#print axioms bankCapacity
#print axioms roundedIdeal1
#print axioms roundedIdeal2
#print axioms roundedIdeal3
#print axioms roundedIdeal4
#print axioms roundedIdeal5
#print axioms roundedIdeal6
#print axioms roundedIdeal7
#print axioms roundedIdeal8
#print axioms roundedIdeal9
#print axioms roundedIdeal10
#print axioms roundedIdeal11
#print axioms roundedIdeal12
#print axioms roundedIdeal13
#print axioms roundedIdeal14
#print axioms roundedIdeal15
#print axioms roundedIdeal16
#print axioms roundedIdeal17
#print axioms roundedIdeal18
#print axioms roundedIdeal19
#print axioms roundedIdeal20
#print axioms roundedIdeal21
#print axioms roundedIdeal22
#print axioms roundedIdeal23
#print axioms roundedIdeal24
#print axioms roundedIdeal25
#print axioms roundedIdeal26
#print axioms roundedIdeal27
#print axioms roundedIdeal28
#print axioms roundedIdeal29
#print axioms roundedIdeal30
#print axioms roundedIdeal31
#print axioms roundedIdeal32
#print axioms roundedIdeal33
#print axioms roundedIdeal34
#print axioms roundedIdeal35
#print axioms roundedIdeal36
#print axioms roundedIdeal37
#print axioms roundedIdeal38
#print axioms roundedIdeal39
#print axioms roundedIdeal40
#print axioms roundedIdeal41
end Rounded18
