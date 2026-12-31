/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedSignedSplitCm
public import SignedFieldProductCm
public import Wave3GCRTFieldPacketLink
public import Batteries.Tactic.OpenPrivate
import all Wave3GCRTFieldPacketLink

@[expose] public section

/-! A signed field packet uses the ordinary positive multiplicity
numerator. Its denominator factor is the reached unscaled atom word
for a negative occurrence, and the field leading coefficient otherwise. -/
noncomputable section
namespace ExpandedSignedFieldPacketCm

open BitTape BitTape.Order LiteralPublicOrder LiteralPhysicalFieldData
open BitPublicOrderClock (product_value)
open LiteralPublicFieldRoot (evaluate evaluate_eq)
open Wave3GCRTFieldPacketLink (atAtom packetValue root_of_reply)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedSplitCm (SignedAtom)
open MainInternalChildLoop (Outcome)
open Polynomial
open scoped Polynomial
open private product_at_root from Wave3GCRTFieldPacketLink

set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

abbrev Occurrence := StampedAtom × Bool

def copies (e : SignedAtom) : List Occurrence :=
  List.replicate e.2.natAbs (e.1, decide (e.2 < 0))

def occurrences (xs : List SignedAtom) := xs.flatMap copies

def numeratorWord (a : ℤ) (o : Occurrence) : Word := scale a (atomWord a o.1.atom)

def denominatorWord (low : Word) (a : ℤ) (o : Occurrence) : Word :=
  if o.2 then atomWord a o.1.atom else initial low.length a

def numerator (a : ℤ) (xs : List SignedAtom) := (occurrences xs).map (numeratorWord a)

def denominatorWords (low : Word) (a : ℤ) (xs : List SignedAtom) :=
  (occurrences xs).map (denominatorWord low a)

theorem occurrence_count (xs : List SignedAtom) :
    (occurrences xs).length = (xs.map (fun p => p.2.natAbs)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [occurrences, List.flatMap_cons, copies, List.length_append, List.length_replicate,
      List.map_cons, List.sum_cons]
    rw [← ih]
    rfl

variable {N : ℕ}

theorem unscaled (a : ℤ) (m : ZMod N) (o : Occurrence) :
    evaluate ((a : ZMod N)*m) (atomWord a o.1.atom) = (a : ZMod N)*atAtom m o.1.atom := by
  rw [evaluate_eq, atom_value]
  have cast (x : ℤ) : (algebraMap ℤ (ZMod N)) x = (x : ZMod N) := by simp
  simp only [SignedCertificates.atom, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, cast]
  push_cast
  unfold atAtom
  ring

theorem denominator_sample (low : Word) (a : ℤ) (m : ZMod N) (o : Occurrence)
    (positive : 0 < low.length) :
    evaluate ((a : ZMod N)*m) (denominatorWord low a o) =
      (a : ZMod N) * (if o.2 then atAtom m o.1.atom else 1) := by
  cases neg : o.2
  · rw [denominatorWord, neg]
    simp only [Bool.false_eq_true, ite_false, mul_one, evaluate_eq, initial_value positive,
      Polynomial.aeval_C]
    simp
  · simpa only [denominatorWord, neg, ite_true] using unscaled a m o

def unitTerm (read : StampedAtom → (ZMod N)ˣ) (e : SignedAtom) : (ZMod N)ˣ :=
  read e.1 ^ e.2

private theorem products (read : StampedAtom → (ZMod N)ˣ) (lead : (ZMod N)ˣ)
    (xs : List SignedAtom) :
    (((occurrences xs).map (fun o => lead^2 * read o.1)).prod) *
      (((occurrences xs).map (fun o => lead * (if o.2 then read o.1 else 1))).prod)⁻¹ ^ 2 =
      (xs.map (unitTerm read)).prod := by
  induction xs with
  | nil => simp [occurrences]
  | cons e xs ih =>
    have one :
        (((copies e).map (fun o => lead^2 * read o.1)).prod) *
          (((copies e).map (fun o => lead * (if o.2 then read o.1 else 1))).prod)⁻¹ ^ 2 =
          unitTerm read e := by
      simp only [copies, List.map_replicate, List.prod_replicate, mul_pow, ← pow_mul]
      rw [mul_inv_rev, mul_pow]
      have flag : (if decide (e.2 < 0) = true then read e.1 else 1)^e.2.natAbs =
          read e.1 ^ SignedFieldProductCm.negative e.2 := by
        by_cases neg : e.2 < 0
        · simp [neg, SignedFieldProductCm.negative]
        · simp [neg, SignedFieldProductCm.negative]
      have cancel : lead ^ (2*e.2.natAbs) * (lead ^ e.2.natAbs)⁻¹ ^ 2 = 1 := by
        rw [Nat.mul_comm 2 e.2.natAbs, pow_mul, ← mul_pow, mul_inv_cancel, one_pow]
      calc
        _ = (lead ^ (2*e.2.natAbs) * (lead ^ e.2.natAbs)⁻¹ ^ 2) *
            (read e.1 ^ e.2.natAbs *
              (((if decide (e.2 < 0) = true then read e.1 else 1)^e.2.natAbs)⁻¹ ^ 2)) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = unitTerm read e := by
          rw [cancel, one_mul, flag]
          exact (SignedFieldProductCm.one (read e.1) e.2).symm
    simp only [occurrences, List.flatMap_cons, List.map_append, List.prod_append, mul_inv_rev,
      mul_pow, List.map_cons, List.prod_cons] at ih ⊢
    rw [← ih, ← one]
    ac_rfl

structure Link (p : MultiFieldFoldCm.Packet N) (m : ZMod N) (xs : List SignedAtom) where
  leading : ℤ
  leadingUnit : (ZMod N)ˣ
  leading_eq : (leadingUnit : ZMod N) = (leading : ZMod N)
  root_eq : p.root = (leading : ZMod N) * m
  factors_eq : p.factors = numerator leading xs
  denominator_eq : p.denominator = product p.modulus (denominatorWords p.modulus leading xs)

private theorem coe_prod (xs : List (ZMod N)ˣ) :
    (xs.prod : ZMod N) = (List.map (Units.val : (ZMod N)ˣ → ZMod N) xs).prod := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [List.prod_cons, List.map_cons, Units.val_mul, ih]

private theorem coe_pow (z : (ZMod N)ˣ) (n : ℕ) :
    ((z^n : (ZMod N)ˣ) : ZMod N) = (z : ZMod N)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ, Units.val_mul, ih]

theorem value_at_root [NeZero N] {p : MultiFieldFoldCm.Packet N} {m : ZMod N} {xs : List SignedAtom}
    (code : Link p m xs) (read : StampedAtom → (ZMod N)ˣ)
    (exactRead : ∀ o ∈ occurrences xs, (read o.1 : ZMod N) = atAtom m o.1.atom)
    (charge : ℕ) (x : ZMod N) (hit : p.answer charge = .row x) :
    packetValue p = ((xs.map (unitTerm read)).prod : (ZMod N)ˣ) := by
  have root := root_of_reply charge p x hit
  have top : (p.factors.map (evaluate p.root)).prod =
      (((occurrences xs).map (fun o => code.leadingUnit^2 * read o.1)).prod : (ZMod N)ˣ) := by
    rw [code.factors_eq, numerator, List.map_map, coe_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro o mem
    simp only [Function.comp_apply, numeratorWord, code.root_eq,
      Wave3GCRTFieldPacketLink.evaluate_atom_word, Units.val_mul, coe_pow,
      code.leading_eq, exactRead o mem]
  have bottom : evaluate p.root p.denominator =
      (((occurrences xs).map (fun o => code.leadingUnit * (if o.2 then read o.1 else 1))).prod : (ZMod N)ˣ) := by
    rw [code.denominator_eq, product_at_root _ _ p.positive root, denominatorWords, List.map_map,
      coe_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro o mem
    change evaluate p.root (denominatorWord p.modulus code.leading o) =
      ((code.leadingUnit * (if o.2 then read o.1 else 1) : (ZMod N)ˣ) : ZMod N)
    rw [code.root_eq, denominator_sample _ _ _ _ p.positive, Units.val_mul, code.leading_eq]
    cases o.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, Units.val_one, exactRead o mem]
  rw [packetValue, top, bottom]
  have h := congrArg (fun z : (ZMod N)ˣ => (z : ZMod N)) (products read code.leadingUnit xs)
  simpa only [Units.val_mul, coe_pow, ZMod.inv_coe_unit] using h

end ExpandedSignedFieldPacketCm

#print axioms ExpandedSignedFieldPacketCm.value_at_root
