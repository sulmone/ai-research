import Round20

open Ledger
open Round20
namespace Rounded20
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nb : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 20543946215780392256630653157622520054517822414734626138233715514922712328326931
theorem dOldBracket :
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * nb) : Q) ∧
    (((k ^ 3) * nb) : Q) ≤ (((dOld ^ 3) * mb) : Q) ∧
    (((2 * (down (dOld / 2))) + 1) : Q) = (dOld : Q) := by decide +kernel

def scaleOld : Q := ((dOld * mb) / k)
def eb : Q := (up (b * scaleOld))
def ml : Q := (nb / dOld)
def mlLow : Q := ((down ((nb - 1) / dOld)) - 1)
def sqrtOld : Q := 4532543018635387674132708657414307511398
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
    ((255 * mlLow) : Q) > (4 : Q) ∧
    (((255 * mlLow) + (((255 * (wl - pr)) - (513 * ch)) * (m ^ 2))) : Q) > (4 : Q) ∧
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

def tupleBits : Q := (2 ^ 73)
theorem symbolicTuple :
    ((1 / 2) : Q) ≤ (k : Q) ∧
    (k : Q) < (2 : Q) ∧
    (tupleBits : Q) ≥ (64 : Q) ∧
    ((tupleBits / 4) : Q) > ((74 + 3) : Q) ∧
    ((1 / (2 ^ 133)) : Q) < ((z / (m ^ 2)) : Q) ∧
    (z : Q) < (1 : Q) ∧
    (((min lastMass mass) / k) : Q) > ((1 / (2 ^ 66)) : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((tupleBits - 133) - 66) : Q) > (6 : Q) ∧
    ((((tupleBits / 2) - 133) - 1) : Q) > (69 : Q) ∧
    ((((tupleBits / 4) - 66) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

theorem localModulus :
    ((((2 * (down (h * mlLow))) - (2 * (down (x * ml)))) - (eb + (down (shrink * ((down (x * ml)) - eb))))) : Q) > ((((20 * ((((327 + 2) + 119) + 10) ^ 6)) * dOld) * mb) : Q) ∧
    ((((2 * (up (h * ml))) + (10 * mb)) + 4) : Q) < ((3 * (down (x * ml))) : Q) := by decide +kernel

theorem maximumSampleDepth :
    afterShrink 326 emax.floor.toNat = 0 ∧
    0 < afterShrink 325 emax.floor.toNat := by decide +kernel

def dBank : Q := 29053527363020053758581909258092937213670996972209355577035992139550419130606611
theorem dBankBracket :
    ((((dBank - 2) ^ 3) * mb) : Q) < (((ka ^ 3) * nb) : Q) ∧
    (((ka ^ 3) * nb) : Q) ≤ (((dBank ^ 3) * mb) : Q) ∧
    (((2 * (down (dBank / 2))) + 1) : Q) = (dBank : Q) := by decide +kernel

def sqBank : Q := 5390132406817113964780240504787152077761
theorem sqrtBank :
    ((sqBank ^ 2) : Q) ≤ (dBank : Q) ∧
    (dBank : Q) < (((sqBank + 1) ^ 2) : Q) := by decide +kernel

theorem bankCapacity :
    (((4 * sqBank) * eb) : Q) > ((((3 * (up (v * eb))) + (2 * (up (boxWidth120 * eb)))) + (100 * mb)) : Q) ∧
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
    ((((2 * (up (boxWidth41 * eb))) - (up (parent41 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth41 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth41 * eb)))) + (up (parent41 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth41 * eb)) : Q) > (((max (up (parent41 * eb)) (up (parent40 * eb))) + 6) : Q) ∧
    (((up (boxWidth41 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal42 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth42 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent42 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth42 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent41 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth42 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth42 * eb))) - (up (parent42 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth42 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth42 * eb)))) + (up (parent42 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth42 * eb)) : Q) > (((max (up (parent42 * eb)) (up (parent41 * eb))) + 6) : Q) ∧
    (((up (boxWidth42 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal43 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth43 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent43 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth43 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent42 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth43 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth43 * eb))) - (up (parent43 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth43 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth43 * eb)))) + (up (parent43 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth43 * eb)) : Q) > (((max (up (parent43 * eb)) (up (parent42 * eb))) + 6) : Q) ∧
    (((up (boxWidth43 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal44 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth44 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent44 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth44 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent43 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth44 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth44 * eb))) - (up (parent44 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth44 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth44 * eb)))) + (up (parent44 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth44 * eb)) : Q) > (((max (up (parent44 * eb)) (up (parent43 * eb))) + 6) : Q) ∧
    (((up (boxWidth44 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal45 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth45 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent45 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth45 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent44 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth45 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth45 * eb))) - (up (parent45 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth45 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth45 * eb)))) + (up (parent45 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth45 * eb)) : Q) > (((max (up (parent45 * eb)) (up (parent44 * eb))) + 6) : Q) ∧
    (((up (boxWidth45 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal46 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth46 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent46 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth46 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent45 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth46 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth46 * eb))) - (up (parent46 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth46 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth46 * eb)))) + (up (parent46 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth46 * eb)) : Q) > (((max (up (parent46 * eb)) (up (parent45 * eb))) + 6) : Q) ∧
    (((up (boxWidth46 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal47 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth47 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent47 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth47 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent46 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth47 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth47 * eb))) - (up (parent47 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth47 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth47 * eb)))) + (up (parent47 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth47 * eb)) : Q) > (((max (up (parent47 * eb)) (up (parent46 * eb))) + 6) : Q) ∧
    (((up (boxWidth47 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal48 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth48 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent48 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth48 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent47 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth48 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth48 * eb))) - (up (parent48 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth48 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth48 * eb)))) + (up (parent48 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth48 * eb)) : Q) > (((max (up (parent48 * eb)) (up (parent47 * eb))) + 6) : Q) ∧
    (((up (boxWidth48 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal49 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth49 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent49 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth49 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent48 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth49 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth49 * eb))) - (up (parent49 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth49 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth49 * eb)))) + (up (parent49 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth49 * eb)) : Q) > (((max (up (parent49 * eb)) (up (parent48 * eb))) + 6) : Q) ∧
    (((up (boxWidth49 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal50 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth50 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent50 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth50 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent49 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth50 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth50 * eb))) - (up (parent50 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth50 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth50 * eb)))) + (up (parent50 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth50 * eb)) : Q) > (((max (up (parent50 * eb)) (up (parent49 * eb))) + 6) : Q) ∧
    (((up (boxWidth50 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal51 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth51 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent51 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth51 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent50 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth51 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth51 * eb))) - (up (parent51 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth51 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth51 * eb)))) + (up (parent51 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth51 * eb)) : Q) > (((max (up (parent51 * eb)) (up (parent50 * eb))) + 6) : Q) ∧
    (((up (boxWidth51 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal52 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth52 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent52 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth52 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent51 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth52 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth52 * eb))) - (up (parent52 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth52 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth52 * eb)))) + (up (parent52 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth52 * eb)) : Q) > (((max (up (parent52 * eb)) (up (parent51 * eb))) + 6) : Q) ∧
    (((up (boxWidth52 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal53 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth53 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent53 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth53 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent52 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth53 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth53 * eb))) - (up (parent53 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth53 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth53 * eb)))) + (up (parent53 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth53 * eb)) : Q) > (((max (up (parent53 * eb)) (up (parent52 * eb))) + 6) : Q) ∧
    (((up (boxWidth53 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal54 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth54 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent54 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth54 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent53 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth54 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth54 * eb))) - (up (parent54 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth54 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth54 * eb)))) + (up (parent54 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth54 * eb)) : Q) > (((max (up (parent54 * eb)) (up (parent53 * eb))) + 6) : Q) ∧
    (((up (boxWidth54 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal55 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth55 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent55 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth55 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent54 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth55 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth55 * eb))) - (up (parent55 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth55 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth55 * eb)))) + (up (parent55 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth55 * eb)) : Q) > (((max (up (parent55 * eb)) (up (parent54 * eb))) + 6) : Q) ∧
    (((up (boxWidth55 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal56 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth56 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent56 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth56 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent55 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth56 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth56 * eb))) - (up (parent56 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth56 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth56 * eb)))) + (up (parent56 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth56 * eb)) : Q) > (((max (up (parent56 * eb)) (up (parent55 * eb))) + 6) : Q) ∧
    (((up (boxWidth56 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal57 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth57 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent57 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth57 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent56 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth57 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth57 * eb))) - (up (parent57 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth57 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth57 * eb)))) + (up (parent57 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth57 * eb)) : Q) > (((max (up (parent57 * eb)) (up (parent56 * eb))) + 6) : Q) ∧
    (((up (boxWidth57 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal58 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth58 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent58 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth58 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent57 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth58 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth58 * eb))) - (up (parent58 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth58 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth58 * eb)))) + (up (parent58 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth58 * eb)) : Q) > (((max (up (parent58 * eb)) (up (parent57 * eb))) + 6) : Q) ∧
    (((up (boxWidth58 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal59 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth59 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent59 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth59 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent58 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth59 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth59 * eb))) - (up (parent59 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth59 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth59 * eb)))) + (up (parent59 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth59 * eb)) : Q) > (((max (up (parent59 * eb)) (up (parent58 * eb))) + 6) : Q) ∧
    (((up (boxWidth59 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal60 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth60 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent60 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth60 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent59 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth60 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth60 * eb))) - (up (parent60 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth60 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth60 * eb)))) + (up (parent60 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth60 * eb)) : Q) > (((max (up (parent60 * eb)) (up (parent59 * eb))) + 6) : Q) ∧
    (((up (boxWidth60 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal61 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth61 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent61 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth61 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent60 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth61 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth61 * eb))) - (up (parent61 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth61 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth61 * eb)))) + (up (parent61 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth61 * eb)) : Q) > (((max (up (parent61 * eb)) (up (parent60 * eb))) + 6) : Q) ∧
    (((up (boxWidth61 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal62 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth62 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent62 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth62 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent61 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth62 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth62 * eb))) - (up (parent62 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth62 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth62 * eb)))) + (up (parent62 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth62 * eb)) : Q) > (((max (up (parent62 * eb)) (up (parent61 * eb))) + 6) : Q) ∧
    (((up (boxWidth62 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal63 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth63 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent63 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth63 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent62 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth63 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth63 * eb))) - (up (parent63 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth63 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth63 * eb)))) + (up (parent63 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth63 * eb)) : Q) > (((max (up (parent63 * eb)) (up (parent62 * eb))) + 6) : Q) ∧
    (((up (boxWidth63 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal64 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth64 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent64 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth64 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent63 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth64 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth64 * eb))) - (up (parent64 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth64 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth64 * eb)))) + (up (parent64 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth64 * eb)) : Q) > (((max (up (parent64 * eb)) (up (parent63 * eb))) + 6) : Q) ∧
    (((up (boxWidth64 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal65 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth65 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent65 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth65 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent64 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth65 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth65 * eb))) - (up (parent65 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth65 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth65 * eb)))) + (up (parent65 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth65 * eb)) : Q) > (((max (up (parent65 * eb)) (up (parent64 * eb))) + 6) : Q) ∧
    (((up (boxWidth65 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal66 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth66 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent66 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth66 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent65 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth66 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth66 * eb))) - (up (parent66 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth66 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth66 * eb)))) + (up (parent66 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth66 * eb)) : Q) > (((max (up (parent66 * eb)) (up (parent65 * eb))) + 6) : Q) ∧
    (((up (boxWidth66 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal67 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth67 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent67 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth67 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent66 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth67 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth67 * eb))) - (up (parent67 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth67 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth67 * eb)))) + (up (parent67 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth67 * eb)) : Q) > (((max (up (parent67 * eb)) (up (parent66 * eb))) + 6) : Q) ∧
    (((up (boxWidth67 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal68 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth68 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent68 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth68 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent67 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth68 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth68 * eb))) - (up (parent68 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth68 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth68 * eb)))) + (up (parent68 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth68 * eb)) : Q) > (((max (up (parent68 * eb)) (up (parent67 * eb))) + 6) : Q) ∧
    (((up (boxWidth68 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal69 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth69 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent69 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth69 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent68 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth69 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth69 * eb))) - (up (parent69 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth69 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth69 * eb)))) + (up (parent69 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth69 * eb)) : Q) > (((max (up (parent69 * eb)) (up (parent68 * eb))) + 6) : Q) ∧
    (((up (boxWidth69 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal70 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth70 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent70 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth70 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent69 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth70 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth70 * eb))) - (up (parent70 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth70 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth70 * eb)))) + (up (parent70 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth70 * eb)) : Q) > (((max (up (parent70 * eb)) (up (parent69 * eb))) + 6) : Q) ∧
    (((up (boxWidth70 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal71 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth71 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent71 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth71 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent70 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth71 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth71 * eb))) - (up (parent71 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth71 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth71 * eb)))) + (up (parent71 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth71 * eb)) : Q) > (((max (up (parent71 * eb)) (up (parent70 * eb))) + 6) : Q) ∧
    (((up (boxWidth71 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal72 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth72 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent72 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth72 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent71 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth72 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth72 * eb))) - (up (parent72 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth72 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth72 * eb)))) + (up (parent72 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth72 * eb)) : Q) > (((max (up (parent72 * eb)) (up (parent71 * eb))) + 6) : Q) ∧
    (((up (boxWidth72 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal73 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth73 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent73 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth73 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent72 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth73 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth73 * eb))) - (up (parent73 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth73 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth73 * eb)))) + (up (parent73 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth73 * eb)) : Q) > (((max (up (parent73 * eb)) (up (parent72 * eb))) + 6) : Q) ∧
    (((up (boxWidth73 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal74 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth74 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent74 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth74 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent73 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth74 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth74 * eb))) - (up (parent74 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth74 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth74 * eb)))) + (up (parent74 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth74 * eb)) : Q) > (((max (up (parent74 * eb)) (up (parent73 * eb))) + 6) : Q) ∧
    (((up (boxWidth74 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal75 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth75 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent75 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth75 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent74 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth75 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth75 * eb))) - (up (parent75 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth75 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth75 * eb)))) + (up (parent75 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth75 * eb)) : Q) > (((max (up (parent75 * eb)) (up (parent74 * eb))) + 6) : Q) ∧
    (((up (boxWidth75 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal76 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth76 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent76 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth76 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent75 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth76 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth76 * eb))) - (up (parent76 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth76 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth76 * eb)))) + (up (parent76 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth76 * eb)) : Q) > (((max (up (parent76 * eb)) (up (parent75 * eb))) + 6) : Q) ∧
    (((up (boxWidth76 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal77 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth77 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent77 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth77 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent76 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth77 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth77 * eb))) - (up (parent77 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth77 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth77 * eb)))) + (up (parent77 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth77 * eb)) : Q) > (((max (up (parent77 * eb)) (up (parent76 * eb))) + 6) : Q) ∧
    (((up (boxWidth77 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal78 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth78 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent78 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth78 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent77 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth78 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth78 * eb))) - (up (parent78 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth78 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth78 * eb)))) + (up (parent78 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth78 * eb)) : Q) > (((max (up (parent78 * eb)) (up (parent77 * eb))) + 6) : Q) ∧
    (((up (boxWidth78 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal79 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth79 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent79 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth79 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent78 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth79 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth79 * eb))) - (up (parent79 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth79 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth79 * eb)))) + (up (parent79 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth79 * eb)) : Q) > (((max (up (parent79 * eb)) (up (parent78 * eb))) + 6) : Q) ∧
    (((up (boxWidth79 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal80 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth80 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent80 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth80 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent79 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth80 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth80 * eb))) - (up (parent80 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth80 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth80 * eb)))) + (up (parent80 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth80 * eb)) : Q) > (((max (up (parent80 * eb)) (up (parent79 * eb))) + 6) : Q) ∧
    (((up (boxWidth80 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal81 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth81 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent81 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth81 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent80 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth81 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth81 * eb))) - (up (parent81 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth81 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth81 * eb)))) + (up (parent81 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth81 * eb)) : Q) > (((max (up (parent81 * eb)) (up (parent80 * eb))) + 6) : Q) ∧
    (((up (boxWidth81 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal82 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth82 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent82 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth82 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent81 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth82 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth82 * eb))) - (up (parent82 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth82 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth82 * eb)))) + (up (parent82 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth82 * eb)) : Q) > (((max (up (parent82 * eb)) (up (parent81 * eb))) + 6) : Q) ∧
    (((up (boxWidth82 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal83 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth83 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent83 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth83 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent82 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth83 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth83 * eb))) - (up (parent83 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth83 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth83 * eb)))) + (up (parent83 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth83 * eb)) : Q) > (((max (up (parent83 * eb)) (up (parent82 * eb))) + 6) : Q) ∧
    (((up (boxWidth83 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal84 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth84 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent84 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth84 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent83 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth84 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth84 * eb))) - (up (parent84 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth84 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth84 * eb)))) + (up (parent84 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth84 * eb)) : Q) > (((max (up (parent84 * eb)) (up (parent83 * eb))) + 6) : Q) ∧
    (((up (boxWidth84 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal85 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth85 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent85 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth85 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent84 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth85 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth85 * eb))) - (up (parent85 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth85 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth85 * eb)))) + (up (parent85 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth85 * eb)) : Q) > (((max (up (parent85 * eb)) (up (parent84 * eb))) + 6) : Q) ∧
    (((up (boxWidth85 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal86 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth86 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent86 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth86 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent85 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth86 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth86 * eb))) - (up (parent86 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth86 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth86 * eb)))) + (up (parent86 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth86 * eb)) : Q) > (((max (up (parent86 * eb)) (up (parent85 * eb))) + 6) : Q) ∧
    (((up (boxWidth86 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal87 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth87 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent87 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth87 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent86 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth87 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth87 * eb))) - (up (parent87 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth87 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth87 * eb)))) + (up (parent87 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth87 * eb)) : Q) > (((max (up (parent87 * eb)) (up (parent86 * eb))) + 6) : Q) ∧
    (((up (boxWidth87 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal88 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth88 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent88 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth88 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent87 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth88 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth88 * eb))) - (up (parent88 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth88 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth88 * eb)))) + (up (parent88 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth88 * eb)) : Q) > (((max (up (parent88 * eb)) (up (parent87 * eb))) + 6) : Q) ∧
    (((up (boxWidth88 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal89 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth89 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent89 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth89 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent88 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth89 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth89 * eb))) - (up (parent89 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth89 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth89 * eb)))) + (up (parent89 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth89 * eb)) : Q) > (((max (up (parent89 * eb)) (up (parent88 * eb))) + 6) : Q) ∧
    (((up (boxWidth89 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal90 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth90 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent90 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth90 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent89 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth90 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth90 * eb))) - (up (parent90 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth90 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth90 * eb)))) + (up (parent90 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth90 * eb)) : Q) > (((max (up (parent90 * eb)) (up (parent89 * eb))) + 6) : Q) ∧
    (((up (boxWidth90 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal91 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth91 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent91 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth91 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent90 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth91 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth91 * eb))) - (up (parent91 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth91 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth91 * eb)))) + (up (parent91 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth91 * eb)) : Q) > (((max (up (parent91 * eb)) (up (parent90 * eb))) + 6) : Q) ∧
    (((up (boxWidth91 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal92 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth92 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent92 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth92 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent91 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth92 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth92 * eb))) - (up (parent92 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth92 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth92 * eb)))) + (up (parent92 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth92 * eb)) : Q) > (((max (up (parent92 * eb)) (up (parent91 * eb))) + 6) : Q) ∧
    (((up (boxWidth92 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal93 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth93 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent93 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth93 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent92 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth93 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth93 * eb))) - (up (parent93 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth93 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth93 * eb)))) + (up (parent93 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth93 * eb)) : Q) > (((max (up (parent93 * eb)) (up (parent92 * eb))) + 6) : Q) ∧
    (((up (boxWidth93 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal94 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth94 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent94 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth94 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent93 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth94 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth94 * eb))) - (up (parent94 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth94 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth94 * eb)))) + (up (parent94 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth94 * eb)) : Q) > (((max (up (parent94 * eb)) (up (parent93 * eb))) + 6) : Q) ∧
    (((up (boxWidth94 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal95 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth95 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent95 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth95 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent94 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth95 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth95 * eb))) - (up (parent95 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth95 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth95 * eb)))) + (up (parent95 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth95 * eb)) : Q) > (((max (up (parent95 * eb)) (up (parent94 * eb))) + 6) : Q) ∧
    (((up (boxWidth95 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal96 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth96 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent96 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth96 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent95 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth96 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth96 * eb))) - (up (parent96 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth96 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth96 * eb)))) + (up (parent96 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth96 * eb)) : Q) > (((max (up (parent96 * eb)) (up (parent95 * eb))) + 6) : Q) ∧
    (((up (boxWidth96 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal97 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth97 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent97 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth97 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent96 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth97 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth97 * eb))) - (up (parent97 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth97 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth97 * eb)))) + (up (parent97 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth97 * eb)) : Q) > (((max (up (parent97 * eb)) (up (parent96 * eb))) + 6) : Q) ∧
    (((up (boxWidth97 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal98 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth98 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent98 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth98 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent97 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth98 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth98 * eb))) - (up (parent98 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth98 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth98 * eb)))) + (up (parent98 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth98 * eb)) : Q) > (((max (up (parent98 * eb)) (up (parent97 * eb))) + 6) : Q) ∧
    (((up (boxWidth98 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal99 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth99 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent99 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth99 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent98 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth99 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth99 * eb))) - (up (parent99 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth99 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth99 * eb)))) + (up (parent99 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth99 * eb)) : Q) > (((max (up (parent99 * eb)) (up (parent98 * eb))) + 6) : Q) ∧
    (((up (boxWidth99 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal100 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth100 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent100 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth100 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent99 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth100 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth100 * eb))) - (up (parent100 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth100 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth100 * eb)))) + (up (parent100 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth100 * eb)) : Q) > (((max (up (parent100 * eb)) (up (parent99 * eb))) + 6) : Q) ∧
    (((up (boxWidth100 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal101 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth101 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent101 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth101 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent100 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth101 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth101 * eb))) - (up (parent101 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth101 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth101 * eb)))) + (up (parent101 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth101 * eb)) : Q) > (((max (up (parent101 * eb)) (up (parent100 * eb))) + 6) : Q) ∧
    (((up (boxWidth101 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal102 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth102 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent102 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth102 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent101 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth102 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth102 * eb))) - (up (parent102 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth102 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth102 * eb)))) + (up (parent102 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth102 * eb)) : Q) > (((max (up (parent102 * eb)) (up (parent101 * eb))) + 6) : Q) ∧
    (((up (boxWidth102 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal103 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth103 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent103 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth103 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent102 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth103 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth103 * eb))) - (up (parent103 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth103 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth103 * eb)))) + (up (parent103 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth103 * eb)) : Q) > (((max (up (parent103 * eb)) (up (parent102 * eb))) + 6) : Q) ∧
    (((up (boxWidth103 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal104 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth104 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent104 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth104 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent103 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth104 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth104 * eb))) - (up (parent104 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth104 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth104 * eb)))) + (up (parent104 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth104 * eb)) : Q) > (((max (up (parent104 * eb)) (up (parent103 * eb))) + 6) : Q) ∧
    (((up (boxWidth104 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal105 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth105 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent105 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth105 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent104 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth105 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth105 * eb))) - (up (parent105 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth105 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth105 * eb)))) + (up (parent105 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth105 * eb)) : Q) > (((max (up (parent105 * eb)) (up (parent104 * eb))) + 6) : Q) ∧
    (((up (boxWidth105 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal106 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth106 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent106 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth106 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent105 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth106 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth106 * eb))) - (up (parent106 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth106 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth106 * eb)))) + (up (parent106 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth106 * eb)) : Q) > (((max (up (parent106 * eb)) (up (parent105 * eb))) + 6) : Q) ∧
    (((up (boxWidth106 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal107 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth107 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent107 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth107 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent106 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth107 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth107 * eb))) - (up (parent107 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth107 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth107 * eb)))) + (up (parent107 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth107 * eb)) : Q) > (((max (up (parent107 * eb)) (up (parent106 * eb))) + 6) : Q) ∧
    (((up (boxWidth107 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal108 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth108 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent108 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth108 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent107 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth108 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth108 * eb))) - (up (parent108 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth108 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth108 * eb)))) + (up (parent108 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth108 * eb)) : Q) > (((max (up (parent108 * eb)) (up (parent107 * eb))) + 6) : Q) ∧
    (((up (boxWidth108 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal109 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth109 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent109 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth109 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent108 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth109 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth109 * eb))) - (up (parent109 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth109 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth109 * eb)))) + (up (parent109 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth109 * eb)) : Q) > (((max (up (parent109 * eb)) (up (parent108 * eb))) + 6) : Q) ∧
    (((up (boxWidth109 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal110 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth110 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent110 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth110 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent109 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth110 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth110 * eb))) - (up (parent110 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth110 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth110 * eb)))) + (up (parent110 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth110 * eb)) : Q) > (((max (up (parent110 * eb)) (up (parent109 * eb))) + 6) : Q) ∧
    (((up (boxWidth110 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal111 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth111 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent111 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth111 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent110 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth111 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth111 * eb))) - (up (parent111 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth111 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth111 * eb)))) + (up (parent111 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth111 * eb)) : Q) > (((max (up (parent111 * eb)) (up (parent110 * eb))) + 6) : Q) ∧
    (((up (boxWidth111 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal112 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth112 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent112 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth112 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent111 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth112 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth112 * eb))) - (up (parent112 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth112 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth112 * eb)))) + (up (parent112 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth112 * eb)) : Q) > (((max (up (parent112 * eb)) (up (parent111 * eb))) + 6) : Q) ∧
    (((up (boxWidth112 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal113 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth113 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent113 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth113 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent112 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth113 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth113 * eb))) - (up (parent113 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth113 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth113 * eb)))) + (up (parent113 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth113 * eb)) : Q) > (((max (up (parent113 * eb)) (up (parent112 * eb))) + 6) : Q) ∧
    (((up (boxWidth113 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal114 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth114 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent114 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth114 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent113 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth114 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth114 * eb))) - (up (parent114 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth114 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth114 * eb)))) + (up (parent114 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth114 * eb)) : Q) > (((max (up (parent114 * eb)) (up (parent113 * eb))) + 6) : Q) ∧
    (((up (boxWidth114 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal115 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth115 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent115 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth115 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent114 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth115 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth115 * eb))) - (up (parent115 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth115 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth115 * eb)))) + (up (parent115 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth115 * eb)) : Q) > (((max (up (parent115 * eb)) (up (parent114 * eb))) + 6) : Q) ∧
    (((up (boxWidth115 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal116 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth116 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent116 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth116 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent115 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth116 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth116 * eb))) - (up (parent116 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth116 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth116 * eb)))) + (up (parent116 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth116 * eb)) : Q) > (((max (up (parent116 * eb)) (up (parent115 * eb))) + 6) : Q) ∧
    (((up (boxWidth116 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal117 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth117 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent117 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth117 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent116 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth117 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth117 * eb))) - (up (parent117 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth117 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth117 * eb)))) + (up (parent117 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth117 * eb)) : Q) > (((max (up (parent117 * eb)) (up (parent116 * eb))) + 6) : Q) ∧
    (((up (boxWidth117 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal118 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth118 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent118 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth118 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent117 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth118 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth118 * eb))) - (up (parent118 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth118 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth118 * eb)))) + (up (parent118 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth118 * eb)) : Q) > (((max (up (parent118 * eb)) (up (parent117 * eb))) + 6) : Q) ∧
    (((up (boxWidth118 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal119 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth119 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent119 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth119 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent118 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth119 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth119 * eb))) - (up (parent119 * eb))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth119 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth119 * eb)))) + (up (parent119 * eb)))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth119 * eb)) : Q) > (((max (up (parent119 * eb)) (up (parent118 * eb))) + 6) : Q) ∧
    (((up (boxWidth119 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

theorem roundedIdeal120 :
    ((2 * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth120 * eb)))) + (32 * mb)) + dBank)) : Q) < ((nb - 1) : Q) ∧
    (((up (parent120 * eb)) + 2) : Q) < ((nb / dBank) : Q) ∧
    (((4 * sqBank) * eb) : Q) < ((nb / dBank) : Q) ∧
    ((((ka * (((((nb / dBank) + ((4 * sqBank) * eb)) + (dBank * (up (boxWidth120 * eb)))) + (32 * mb)) + dBank)) / ((3 * dBank) * (up (parent119 * eb)))) + (((1 / ((3 * ka) * b)) * (1 + (((up (boxWidth120 * eb)) + 1) / ((nb / dBank) - 2)))) / 1)) : Q) < ((j + xi) : Q) ∧
    ((((2 * (up (boxWidth120 * eb))) - ((up (parent120 * eb)) + (up (parent119 * eb)))) - (up ((j + xi) * ((dBank * mb) / ka)))) : Q) ≥ ((xi * ((dBank * mb) / ka)) : Q) ∧
    ((15 * ((nb / dBank) + (dBank * ((up (boxWidth120 * eb)) - 1)))) : Q) > (((33 * (((nb / dBank) + (3 * (up (boxWidth120 * eb)))) + ((up (parent120 * eb)) + (up (parent119 * eb))))) + (32 * dBank)) : Q) ∧
    ((up (boxWidth120 * eb)) : Q) > (((max (up (parent120 * eb)) (up (parent119 * eb))) + 6) : Q) ∧
    (((up (boxWidth120 * eb)) + 3) : Q) < ((nb / dBank) : Q) := by decide +kernel

#print axioms dOldBracket
#print axioms allBandEndpoints
#print axioms activeStepGaps
#print axioms allNearEndpoints
#print axioms allFarEndpoints
#print axioms symbolicTuple
#print axioms localModulus
#print axioms maximumSampleDepth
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
#print axioms roundedIdeal42
#print axioms roundedIdeal43
#print axioms roundedIdeal44
#print axioms roundedIdeal45
#print axioms roundedIdeal46
#print axioms roundedIdeal47
#print axioms roundedIdeal48
#print axioms roundedIdeal49
#print axioms roundedIdeal50
#print axioms roundedIdeal51
#print axioms roundedIdeal52
#print axioms roundedIdeal53
#print axioms roundedIdeal54
#print axioms roundedIdeal55
#print axioms roundedIdeal56
#print axioms roundedIdeal57
#print axioms roundedIdeal58
#print axioms roundedIdeal59
#print axioms roundedIdeal60
#print axioms roundedIdeal61
#print axioms roundedIdeal62
#print axioms roundedIdeal63
#print axioms roundedIdeal64
#print axioms roundedIdeal65
#print axioms roundedIdeal66
#print axioms roundedIdeal67
#print axioms roundedIdeal68
#print axioms roundedIdeal69
#print axioms roundedIdeal70
#print axioms roundedIdeal71
#print axioms roundedIdeal72
#print axioms roundedIdeal73
#print axioms roundedIdeal74
#print axioms roundedIdeal75
#print axioms roundedIdeal76
#print axioms roundedIdeal77
#print axioms roundedIdeal78
#print axioms roundedIdeal79
#print axioms roundedIdeal80
#print axioms roundedIdeal81
#print axioms roundedIdeal82
#print axioms roundedIdeal83
#print axioms roundedIdeal84
#print axioms roundedIdeal85
#print axioms roundedIdeal86
#print axioms roundedIdeal87
#print axioms roundedIdeal88
#print axioms roundedIdeal89
#print axioms roundedIdeal90
#print axioms roundedIdeal91
#print axioms roundedIdeal92
#print axioms roundedIdeal93
#print axioms roundedIdeal94
#print axioms roundedIdeal95
#print axioms roundedIdeal96
#print axioms roundedIdeal97
#print axioms roundedIdeal98
#print axioms roundedIdeal99
#print axioms roundedIdeal100
#print axioms roundedIdeal101
#print axioms roundedIdeal102
#print axioms roundedIdeal103
#print axioms roundedIdeal104
#print axioms roundedIdeal105
#print axioms roundedIdeal106
#print axioms roundedIdeal107
#print axioms roundedIdeal108
#print axioms roundedIdeal109
#print axioms roundedIdeal110
#print axioms roundedIdeal111
#print axioms roundedIdeal112
#print axioms roundedIdeal113
#print axioms roundedIdeal114
#print axioms roundedIdeal115
#print axioms roundedIdeal116
#print axioms roundedIdeal117
#print axioms roundedIdeal118
#print axioms roundedIdeal119
#print axioms roundedIdeal120
end Rounded20
