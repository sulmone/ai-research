/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DLP.Algorithm.Format
public import ToTuring.Lib.List3
import all ToTuring.Lib.List2
import all DLP.Algorithm.Arithmetic

@[expose] public section

namespace DLP.Frontend
open Groundwork Groundwork.Prog Polynomial DLP.Algorithm DLP.Net

set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

/-- A frame consists of a unary bit length, a zero delimiter and the payload. -/
def frame (w : List Bool) : List Bool :=
  List.replicate w.length true ++ false :: w

def unframe (w : List Bool) : List Bool × List Bool :=
  let n := (w.takeWhile id).length
  let rest := w.drop (n + 1)
  (rest.take n, rest.drop n)

@[fun_prop] theorem frame_poly : PolyT frame := by
  have h : PolyT (fun w : List Bool => List.replicate w.length true) :=
    (PolyT.map (f := fun (_ : List Bool) (_ : Unit) => true) (by fun_prop)
      (Unary.of_length (w := fun w : List Bool => w) (by fun_prop))).congr
      (fun w => by simp)
  unfold frame
  fun_prop

@[fun_prop] theorem unframe_poly : PolyT unframe := by
  unfold unframe
  fun_prop

private theorem takeWhile_prefix (n : ℕ) (w : List Bool) :
    ((List.replicate n true) ++ false :: w).takeWhile id = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem unframe_frame (w rest : List Bool) :
    unframe (frame w ++ rest) = (w, rest) := by
  simp only [unframe, frame, List.append_assoc, List.cons_append, takeWhile_prefix,
    List.length_replicate]
  rw [List.drop_add_one_eq_tail_drop, List.drop_left']
  · simp
  · simp

def encodeCoords (width : ℕ) (xs : List ℕ) : List Bool :=
  xs.flatMap (toWord width)

def decodeCoords (width : ℕ) (bits : List Bool) : List ℕ :=
  (chunks (List.replicate (bits.length / width) width) bits).map ofWord

@[fun_prop] theorem decodeCoords_poly :
    PolyT (fun x : ℕ × List Bool => decodeCoords x.1 x.2) := by
  have hu : Unary (fun x : ℕ × List Bool => x.2.length / x.1) :=
    (Unary.of_length (w := Prod.snd) (by fun_prop)).of_le (by fun_prop)
      (fun x => Nat.div_le_self ..)
  have h : PolyT (fun x : ℕ × List Bool => List.replicate (x.2.length / x.1) x.1) :=
    (PolyT.map (f := fun (x : ℕ × List Bool) (_ : Unit) => x.1) (by fun_prop) hu).congr
      (fun x => List.map_replicate)
  unfold decodeCoords
  fun_prop

@[simp] theorem encodeCoords_length (width : ℕ) (xs : List ℕ) :
    (encodeCoords width xs).length = xs.length * width := by
  induction xs with
  | nil => simp [encodeCoords]
  | cons x xs ih => simp [encodeCoords, show (xs.flatMap (toWord width)).length = xs.length * width from ih,
      Nat.succ_mul, Nat.add_comm]

private theorem chunks_encodeCoords (width : ℕ) (xs : List ℕ) (rest : List Bool) :
    chunks (List.replicate xs.length width) (encodeCoords width xs ++ rest) = xs.map (toWord width) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, encodeCoords, List.flatMap_cons, List.map_cons,
      List.append_assoc, chunks]
    have ht : (toWord width x ++ (xs.flatMap (toWord width) ++ rest)).take width =
        toWord width x := by
      conv_lhs => congr; · rw [← length_toWord width x]
      rw [List.take_left]
    have hd : (toWord width x ++ (xs.flatMap (toWord width) ++ rest)).drop width =
        xs.flatMap (toWord width) ++ rest := List.drop_left' (length_toWord _ _)
    rw [ht, hd]
    exact congrArg (List.cons (toWord width x)) ih

theorem decodeCoords_encodeCoords {width : ℕ} (hw : 0 < width)
    (xs : List ℕ) (hx : ∀ x ∈ xs, x < 2 ^ width) :
    decodeCoords width (encodeCoords width xs) = xs := by
  unfold decodeCoords
  rw [encodeCoords_length, Nat.mul_div_cancel _ hw,
    show encodeCoords width xs = encodeCoords width xs ++ [] by simp,
    chunks_encodeCoords, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun x hm => ofWord_toWord (hx x hm)

/-- The prime is framed. Each of the three arrays uses fixed-width, little-endian
coordinates. The first two arrays are framed and the target consumes the suffix. -/
def encodeCode (x : FieldInputCode) : List Bool :=
  let w := Nat.size x.1.1
  frame (Nat.bits x.1.1) ++
    (frame (encodeCoords w x.1.2) ++
      (frame (encodeCoords w x.2.1) ++ encodeCoords w x.2.2))

@[fun_prop] theorem encodeCode_poly : PolyT encodeCode := by
  have hw : Unary (fun x : (ℕ × List ℕ) × ℕ => Nat.size x.1.1) :=
    (Unary.of_length (w := fun x : (ℕ × List ℕ) × ℕ => Nat.bits x.1.1)
      (by fun_prop)).congr (fun x => congrArg (fun n => List.replicate n ()) (Nat.size_eq_bits_len x.1.1))
  have hc : PolyT (fun x : ℕ × List ℕ => encodeCoords (Nat.size x.1) x.2) :=
    PolyT.flatMap (PolyT.toWord' hw (by fun_prop)) (by fun_prop)
  have hf := frame_poly.comp (by fun_prop : PolyT (fun x : FieldInputCode => Nat.bits x.1.1))
  have h1 := hc.comp (g := fun x : FieldInputCode => (x.1.1,x.1.2)) (by fun_prop)
  have h2 := hc.comp (g := fun x : FieldInputCode => (x.1.1,x.2.1)) (by fun_prop)
  have h3 := hc.comp (g := fun x : FieldInputCode => (x.1.1,x.2.2)) (by fun_prop)
  exact hf.append ((frame_poly.comp h1).append ((frame_poly.comp h2).append h3))

def parse (bits : List Bool) : FieldInputCode :=
  let p := ofWord (unframe bits).1
  let lower := unframe (unframe bits).2
  let operands := unframe lower.2
  let w := Nat.size p
  ((p, decodeCoords w lower.1), decodeCoords w operands.1, decodeCoords w operands.2)

@[fun_prop] theorem parse_poly : PolyT parse := by
  unfold parse
  fun_prop

open private Groundwork.PolyT.foldr_bit from ToTuring.Lib.List2

theorem ofWord_bits (n : ℕ) : ofWord (Nat.bits n) = n := by
  rw [← Groundwork.PolyT.foldr_bit]
  exact Groundwork.PolyT.bval_bits n

theorem parse_encodeCode (x : FieldInputCode) (hp : 0 < x.1.1)
    (hf : ∀ a ∈ x.1.2, a < x.1.1) (ha : ∀ a ∈ x.2.1, a < x.1.1)
    (hh : ∀ a ∈ x.2.2, a < x.1.1) : parse (encodeCode x) = x := by
  have hw : 0 < Nat.size x.1.1 := Nat.size_pos.2 (by omega)
  have hu : x.1.1 < 2 ^ Nat.size x.1.1 := Nat.lt_size_self _
  simp only [parse, encodeCode, unframe_frame, ofWord_bits]
  rw [decodeCoords_encodeCoords hw _ (fun a h => (hf a h).trans hu),
    decodeCoords_encodeCoords hw _ (fun a h => (ha a h).trans hu),
    decodeCoords_encodeCoords hw _ (fun a h => (hh a h).trans hu)]

def request (x : List Bool × ℕ) : List Bool := frame (Nat.bits x.2) ++ x.1

@[fun_prop] theorem request_poly : PolyT request := by
  unfold request
  fun_prop

def parseRequest (x : List Bool) : FieldInputCode × ℕ :=
  (parse (unframe x).2, ofWord (unframe x).1)

@[fun_prop] theorem parseRequest_poly : PolyT parseRequest := by
  unfold parseRequest
  fun_prop

@[simp] theorem parseRequest_request (x : List Bool) (m : ℕ) :
    parseRequest (request (x,m)) = (parse x,m) := by
  simp [parseRequest, request, ofWord_bits]

open private DLP.Algorithm.evalCoeffs_range from DLP.Algorithm.Arithmetic

noncomputable def monicModulus (i : Input) : Polynomial (ZMod i.p) :=
  letI : Fact i.p.Prime := ⟨i.prime⟩
  i.f * C i.f.leadingCoeff⁻¹

private theorem monicModulus_monic (i : Input) : (monicModulus i).Monic := by
  letI : Fact i.p.Prime := ⟨i.prime⟩
  exact monic_mul_leadingCoeff_inv i.irreducible.ne_zero

private theorem monicModulus_degree (i : Input) : (monicModulus i).natDegree = i.f.natDegree := by
  letI : Fact i.p.Prime := ⟨i.prime⟩
  have h : C i.f.leadingCoeff⁻¹ ≠ 0 := by
    simpa using i.irreducible.ne_zero
  simp [monicModulus, natDegree_mul i.irreducible.ne_zero h]

noncomputable def coordinates (i : Input) (a : AdjoinRoot i.f) : List ℕ :=
  letI : Fact i.p.Prime := ⟨i.prime⟩
  let B := AdjoinRoot.powerBasisAux i.irreducible.ne_zero
  List.ofFn fun j => (B.repr a j).val

private theorem coordinates_eval (i : Input) (a : AdjoinRoot i.f) :
    evalCoeffs (AdjoinRoot.root i.f) (coordinates i a) = a := by
  letI : Fact i.p.Prime := ⟨i.prime⟩
  let B := AdjoinRoot.powerBasisAux i.irreducible.ne_zero
  rw [show coordinates i a = (List.range i.f.natDegree).map
      (fun j => if hj : j < i.f.natDegree then (B.repr a ⟨j,hj⟩).val else 0) by
    apply List.ext_getElem
    · simp [coordinates]
    · intro j h _
      simp [coordinates, B, show j < i.f.natDegree by simpa [coordinates] using h]]
  rw [DLP.Algorithm.evalCoeffs_range, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin i.f.natDegree, B.repr a j • B j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [dite_eq_left j.isLt, Algebra.smul_def, ← map_natCast (algebraMap (ZMod i.p) (AdjoinRoot i.f)),
        ZMod.natCast_zmod_val]
      simp [B, AdjoinRoot.powerBasisAux]
    _ = a := B.sum_repr a

noncomputable def inputCode (i : Input) : FieldInputCode :=
  ((i.p, (List.range i.f.natDegree).map fun j => ((monicModulus i).coeff j).val),
    coordinates i i.a, coordinates i i.h)

private theorem inputCode_bounds (i : Input) :
    (∀ x ∈ (inputCode i).1.2, x < i.p) ∧ (∀ x ∈ (inputCode i).2.1, x < i.p) ∧
      (∀ x ∈ (inputCode i).2.2, x < i.p) := by
  letI : Fact i.p.Prime := ⟨i.prime⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact ZMod.val_lt _
  all_goals
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt _

noncomputable def encode (i : Input) : List Bool := encodeCode (inputCode i)

@[simp] theorem parse_encode (i : Input) : parse (encode i) = inputCode i :=
  parse_encodeCode _ i.prime.pos (inputCode_bounds i).1 (inputCode_bounds i).2.1 (inputCode_bounds i).2.2

theorem fieldFacts (i : Input) : FieldInputFacts i (parse (encode i)) := by
  rw [parse_encode]
  letI : Fact i.p.Prime := ⟨i.prime⟩
  refine ⟨rfl, by simp [inputCode], ?_, coordinates_eval i i.a, coordinates_eval i i.h,
    by simp [inputCode, coordinates], (inputCode_bounds i).2.2⟩
  let r := AdjoinRoot.root i.f
  change r ^ ((List.range i.f.natDegree).map _).length +
    evalCoeffs r ((List.range i.f.natDegree).map fun j => ((monicModulus i).coeff j).val) = 0
  rw [List.length_map, List.length_range, DLP.Algorithm.evalCoeffs_range]
  simp_rw [← map_natCast (AdjoinRoot.of i.f), ZMod.natCast_zmod_val]
  have h : (monicModulus i).eval₂ (AdjoinRoot.of i.f) r = 0 := by
    unfold monicModulus
    rw [eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  rw [eval₂_eq_sum_range, monicModulus_degree, Finset.sum_range_succ] at h
  rw [← monicModulus_degree i, (monicModulus_monic i).coeff_natDegree, map_one, one_mul] at h
  simpa only [monicModulus_degree, add_comm] using h

theorem degree_le_width (i : Input) : i.f.natDegree ≤ i.width := by
  letI : Fact i.p.Prime := ⟨i.prime⟩
  letI : Fact (Irreducible i.f) := ⟨i.irreducible⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
  calc
    2 ^ i.f.natDegree ≤ i.p ^ i.f.natDegree := Nat.pow_le_pow_left i.prime.two_le _
    _ ≤ 2 ^ i.width := qCard_le_two_pow_bitLength

theorem primeSize_le_width (i : Input) : Nat.size i.p ≤ i.width + 1 := by
  letI : Fact i.p.Prime := ⟨i.prime⟩
  letI : Fact (Irreducible i.f) := ⟨i.irreducible⟩
  have hd := i.irreducible.natDegree_pos
  have h : i.p ≤ 2 ^ i.width :=
    (Nat.le_self_pow (by omega : i.f.natDegree ≠ 0) i.p).trans qCard_le_two_pow_bitLength
  apply Nat.size_le.2
  rw [pow_succ]
  have := Nat.two_pow_pos i.width
  omega

theorem encode_length (i : Input) : (encode i).length ≤ 8 * (i.width + 1)^2 := by
  have hp := primeSize_le_width i
  have hm := Nat.mul_le_mul (degree_le_width i) hp
  simp only [encode, encodeCode, frame, inputCode, coordinates, List.length_append, List.length_replicate,
    List.length_cons, encodeCoords_length, List.length_map, List.length_range, List.length_ofFn,
    Nat.size_eq_bits_len]
  calc
    _ ≤ 2*(i.width + 1)+5*(i.width*(i.width+1))+3 := by omega
    _ ≤ _ := by nlinarith

end DLP.Frontend
