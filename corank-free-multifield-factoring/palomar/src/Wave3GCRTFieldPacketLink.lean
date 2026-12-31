/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTRecoveredSquare
public import SelectedDenominatorCm

@[expose] public section

noncomputable section

namespace Wave3GCRTFieldPacketLink

open BitTape
open BitPublicBackendClock (atomsRun atoms_value)
open BitPublicModularClock (answerRun answer_value)
open BitPublicOrderClock (product_value)
open MainInternalRequestLoop (Atom)
open MainInternalChildLoop (Outcome)
open LiteralPublicFieldRoot (evaluate evaluate_eq eval_same)
open LiteralPublicOrder LiteralPhysicalFieldData
open Polynomial
open scoped Classical BigOperators Polynomial

set_option maxRecDepth 27000
set_option maxHeartbeats 3600000

variable {N : ℕ} [NeZero N]

def atAtom (m : ZMod N) (a : Atom) : ZMod N :=
  (a.point.1:ZMod N)-(a.point.2:ZMod N)*m

omit [NeZero N] in
theorem evaluate_atom_word (A : ℤ) (m : ZMod N) (atom : Atom) :
    evaluate ((A:ZMod N)*m) (scale A (atomWord A atom)) =
      (A:ZMod N)^2*atAtom m atom := by
  rw [evaluate_eq,value_scale,atom_value]
  have cast (x : ℤ) : (algebraMap ℤ (ZMod N)) x=(x:ZMod N) := by simp
  simp only [SignedCertificates.atom,map_mul,map_sub,Polynomial.aeval_C,Polynomial.aeval_X,cast]
  push_cast
  unfold atAtom
  ring

omit [NeZero N] in
theorem numerator (budget : ℕ) (A : ℤ) (m : ZMod N) (atoms : List Atom) :
    (((atomsRun budget A atoms).1).map (evaluate ((A:ZMod N)*m))).prod =
      ((A:ZMod N)^atoms.length)^2*(atoms.map (atAtom m)).prod := by
  rw [atoms_value,List.map_map]
  change (atoms.map (fun x=>evaluate ((A:ZMod N)*m) (scale A (atomWord A x)))).prod=_
  simp_rw [evaluate_atom_word]
  rw [List.prod_map_mul]
  have constants :
      (atoms.map (fun _=>(A:ZMod N)^2)).prod=((A:ZMod N)^atoms.length)^2 := by
    change (atoms.map (Function.const Atom ((A:ZMod N)^2))).prod=_
    rw [List.map_const,List.prod_replicate,←pow_mul,←pow_mul]
    exact congrArg (fun i=>(A:ZMod N)^i) (Nat.mul_comm _ _)
  rw [constants]

omit [NeZero N] in
private theorem product_at_root (low : Word) (x : ZMod N) (positive : 0<low.length)
    (root : aeval x (modulus low)=0) (words : List Word) :
    evaluate x (product low words)=(words.map (evaluate x)).prod := by
  have fold (xs : List Word) (seed : Word) :
      evaluate x (xs.foldl (multiply low) seed) =
        evaluate x seed*(xs.map (evaluate x)).prod := by
    induction xs generalizing seed with
    | nil => simp
    | cons a l ih =>
      have one : evaluate x (multiply low seed a)=evaluate x seed*evaluate x a := by
        have h := multiply_order low seed a positive
        have hw : AdjoinRoot.mk (modulus low) (value (multiply low seed a)) =
            AdjoinRoot.mk (modulus low) (value seed*value a) := by simpa only [inOrder,map_mul] using h
        simpa only [evaluate_eq,map_mul] using eval_same root hw
      rw [List.foldl_cons,ih,one,List.map_cons,List.prod_cons,mul_assoc]
  rw [product,fold,evaluate_eq,initial_value positive,Polynomial.aeval_C,map_one,one_mul]

omit [NeZero N] in
theorem denominator (budget : ℕ) (low : Word) (A : ℤ) (x : ZMod N) (atoms : List Atom)
    (positive : 0<low.length) (root : aeval x (modulus low)=0) :
    evaluate x (BitTape.Order.Field.productsRun budget low A atoms).1.2 =
      (A:ZMod N)^atoms.length := by
  simp only [BitTape.Order.Field.productsRun,BitTape.Order.Field.folds,BitTape.Order.Field.one,
    product_value]
  change evaluate x (product low (atoms.map (fun _=>initial low.length A)))=_
  rw [product_at_root low x positive root]
  have init : evaluate x (initial low.length A)=(A:ZMod N) := by
    rw [evaluate_eq,initial_value positive,Polynomial.aeval_C]
    simp
  rw [List.map_map]
  change (atoms.map (fun _=>evaluate x (initial low.length A))).prod=_
  rw [init]
  change (atoms.map (Function.const Atom (A:ZMod N))).prod=_
  rw [List.map_const,List.prod_replicate]

theorem root_of_reply (budget : ℕ) (p : MultiFieldFoldCm.Packet N) (a : ZMod N)
    (reply : p.answer budget=.row a) :
    aeval p.root (modulus p.modulus)=0 := by
  change (answerRun budget p.modulus p.product p.denominator p.root).1=.row a at reply
  rw [answer_value _ (Nat.pos_of_ne_zero (NeZero.ne N))] at reply
  have test : evaluate p.root (p.modulus++[1])=0 := by
    by_contra off
    simp only [LiteralPublicFieldRoot.answer,ite_eq_right off] at reply
    cases reply
  rwa [evaluate_eq,value_append,C_1,mul_one,←modulus] at test

/-- Relate a field packet to the exact selected atom inputs. The denominator
and numerator use one leading coefficient for each of those same atoms. -/
structure Link (budget : ℕ) (p : MultiFieldFoldCm.Packet N) (m : ZMod N) (atoms : List Atom) where
  leading : ℤ
  leadingUnit : IsUnit (leading:ZMod N)
  point : p.root=(leading:ZMod N)*m
  numerator_words : p.factors=(atomsRun budget leading atoms).1
  denominator_word : p.denominator=(BitTape.Order.Field.productsRun budget p.modulus leading atoms).1.2

def packetValue (p : MultiFieldFoldCm.Packet N) : ZMod N :=
    (p.factors.map (evaluate p.root)).prod*(evaluate p.root p.denominator)⁻¹^2

theorem packet_value {budget : ℕ} {p : MultiFieldFoldCm.Packet N}
    {m : ZMod N} {atoms : List Atom} (encoded : Link budget p m atoms)
    (b : ZMod N) (hit : p.answer budget=.row b) :
    packetValue p=(atoms.map (atAtom m)).prod := by
  have top : (p.factors.map (evaluate p.root)).prod =
      ((encoded.leading:ZMod N)^atoms.length)^2*(atoms.map (atAtom m)).prod := by
    rw [encoded.numerator_words,encoded.point,numerator]
  have bottom : evaluate p.root p.denominator=(encoded.leading:ZMod N)^atoms.length := by
    rw [encoded.denominator_word]
    exact denominator budget p.modulus encoded.leading p.root atoms p.positive (root_of_reply budget p b hit)
  let d := (encoded.leading:ZMod N)^atoms.length
  have undo : d*d⁻¹=1 := ZMod.mul_inv_of_unit _ (encoded.leadingUnit.pow _)
  rw [packetValue,top,bottom]
  change d^2*(atoms.map (atAtom m)).prod*d⁻¹^2=_
  calc
    _ = (d*d⁻¹)^2*(atoms.map (atAtom m)).prod := by ring
    _ = _ := by rw [undo,one_pow,one_mul]

omit [NeZero N] in
theorem every_packet_returns (budget : ℕ) (packets : List (MultiFieldFoldCm.Packet N)) (a z : ZMod N)
    (reached : MultiFieldFoldCm.outcome budget packets a=.row z) :
    ∀ p∈packets,∃ b,p.answer budget=.row b := by
  induction packets generalizing a with
  | nil => simp
  | cons p rest ih =>
    rw [MultiFieldFoldCm.outcome] at reached
    cases out : p.answer budget with
    | failed => rw [out] at reached; cases reached
    | factor d hd => rw [out] at reached; cases reached
    | row b =>
      rw [out] at reached
      intro q mem
      rcases List.mem_cons.mp mem with eq|tail
      · subst q
        exact ⟨b,out⟩
      · exact ih (a*b) reached q tail

/-- A field packet gets precisely the occurrences from the same selected
record list. Multiplication across the serialized itinerary then gives
the field column product required by the endpoint proof. -/
theorem field_values {R F : Type} (budget : ℕ) (rows : List R) (fields : List F)
    (p : F  →  MultiFieldFoldCm.Packet N) (point : F  →  ZMod N) (atoms : R  →  F  →  List Atom)
    (a z : ZMod N) (reached : MultiFieldFoldCm.outcome budget (fields.map p) a=.row z)
    (encoded : ∀ j∈fields, Link budget (p j) (point j) (rows.flatMap (fun r=>atoms r j))) :
    ((fields.map p).map packetValue).prod =
      (fields.map (fun j=>(rows.map (fun r=>((atoms r j).map (atAtom (point j))).prod)).prod)).prod := by
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j here
  obtain ⟨b,got⟩ := every_packet_returns budget _ a z reached (p j) (List.mem_map_of_mem here)
  rw [Function.comp_apply,packet_value (encoded j here) b got]
  have fold (rs : List R) : ((rs.flatMap (fun r=>atoms r j)).map (atAtom (point j))).prod =
      (rs.map (fun r=>((atoms r j).map (atAtom (point j))).prod)).prod := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
  exact fold rows

end Wave3GCRTFieldPacketLink

#print axioms Wave3GCRTFieldPacketLink.packet_value
#print axioms Wave3GCRTFieldPacketLink.field_values
