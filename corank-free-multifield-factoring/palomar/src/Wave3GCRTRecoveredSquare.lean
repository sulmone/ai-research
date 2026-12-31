/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MultiFieldFoldCm
public import SelectedRationalRootsCm

@[expose] public section

noncomputable section

namespace Wave3GCRTRecoveredSquare

open BitTape BitPublicModularClock LiteralPublicOrder LiteralPublicSquare LiteralPublicFieldRoot
open MainInternalChildLoop (Outcome)
open Polynomial
open FifthSignedSourceWord (RationalKey)
open scoped Classical Polynomial BigOperators

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

variable {N : ℕ} [NeZero N]

private theorem unit_guard_row {V : Type} (x : ZMod N) (next : Unit→Outcome N V)
    (z : V) (reached : unitGuard x next=.row z) :
    IsUnit x ∧ next ()=.row z := by
  unfold unitGuard at reached
  by_cases guard : x.val.gcd N=1
  · refine ⟨?_,?_⟩
    · rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
      exact Nat.coprime_iff_gcd_eq_one.mpr guard
    · simpa only [guard,ite_true] using reached
  · rw [ite_eq_right guard] at reached
    split at reached <;> cases reached

/-- Read the verified modular square directly from a successful physical
Hensel packet. The derivative inverse cancels and the denominator remains
at its actual evaluated value. -/
theorem packet_square (budget : ℕ) (p : MultiFieldFoldCm.Packet N) (z : ZMod N)
    (reached : p.answer budget=.row z) :
    z^2=evaluate p.root p.product * (evaluate p.root p.denominator)⁻¹^2 := by
  change (answerRun budget p.modulus p.product p.denominator p.root).1=.row z at reached
  rw [answer_value _ (Nat.pos_of_ne_zero (NeZero.ne N))] at reached
  have root : evaluate p.root (p.modulus++[1])=0 := by
    by_contra h
    simp only [answer,ite_eq_right h] at reached
    cases reached
  rw [answer,ite_eq_left root] at reached
  obtain ⟨unit,inner⟩ := unit_guard_row _ _ _ reached
  obtain ⟨_,found⟩ := unit_guard_row _ _ _ inner
  cases recover : recoverPrepared p.modulus p.product with
  | none => simp only [recover] at found; cases found
  | some a =>
    rw [recover] at found
    have value : evaluate p.root a * (evaluate p.root (derivativeWord p.modulus))⁻¹ *
        (evaluate p.root p.denominator)⁻¹=z := by cases found; rfl
    have polynomialRoot : aeval p.root (modulus p.modulus)=0 := by
      rwa [evaluate_eq,value_append,C_1,mul_one,←modulus] at root
    have square := (prepared_sound p.modulus p.product a p.positive recover).2
    have evalSquare : (evaluate p.root a)^2 =
        (evaluate p.root (derivativeWord p.modulus))^2 * evaluate p.root p.product := by
      simp only [inOrder,PublicRootSearch.target,←map_pow] at square
      have eval := eval_same polynomialRoot square
      simpa only [evaluate_eq,derivative_value,map_mul,map_pow] using eval
    let d := evaluate p.root (derivativeWord p.modulus)
    let den := evaluate p.root p.denominator
    change (evaluate p.root a)^2=d^2*evaluate p.root p.product at evalSquare
    have inv : d*d⁻¹=1 := ZMod.mul_inv_of_unit _ unit
    rw [←value]
    change (evaluate p.root a*d⁻¹*den⁻¹)^2=evaluate p.root p.product*den⁻¹^2
    calc
      _ = (evaluate p.root a)^2*(d⁻¹)^2*den⁻¹^2 := by ring
      _ = (d*d⁻¹)^2*(evaluate p.root p.product)*den⁻¹^2 := by rw [evalSquare]; ring
      _ = _ := by rw [inv,one_pow,one_mul]

omit [NeZero N] in
/-- The modular evaluation of the packet product is the product of the
evaluations of the serialized factors when its encoded point is a root. -/
theorem packet_evaluated_product (p : MultiFieldFoldCm.Packet N)
    (root : aeval p.root (modulus p.modulus)=0) :
    evaluate p.root p.product=(p.factors.map (evaluate p.root)).prod := by
  have flattened (ps : List Word) (seed : Word) :
      evaluate p.root (ps.foldl (multiply p.modulus) seed) =
        evaluate p.root seed*(ps.map (evaluate p.root)).prod := by
    induction ps generalizing seed with
    | nil => simp
    | cons q qs ih =>
      have evaluation : evaluate p.root (multiply p.modulus seed q) =
          evaluate p.root seed*evaluate p.root q := by
        have row := multiply_order p.modulus seed q p.positive
        have eq : AdjoinRoot.mk (modulus p.modulus) (value (multiply p.modulus seed q)) =
            AdjoinRoot.mk (modulus p.modulus) (value seed*value q) := by
          simpa only [inOrder,map_mul] using row
        simpa only [evaluate_eq,map_mul] using eval_same root eq
      rw [List.foldl_cons,ih,evaluation,List.map_cons,List.prod_cons,mul_assoc]
  change evaluate p.root (p.factors.foldl (multiply p.modulus) (initial p.modulus.length 1))=_
  rw [flattened,evaluate_eq,initial_value p.positive,aeval_C,map_one,one_mul]

/-- The reached rational fold squares to its selected signed exponent
product when the serialized residues are the corresponding units. -/
theorem rational_square (budget : ℕ) (r : RationalKey→ZMod N) (v : RationalKey→(ZMod N)ˣ)
    (rows : List (List LiteralPublicRational.Entry)) (reply : Pick.Answer) (a : ZMod N)
    (base : Finset RationalKey)
    (unit : ∀ e∈SelectedRationalRootsCm.selectedEntries rows reply,r e.1=(v e.1:ZMod N))
    (parity : ∀ k,Even (PrintedPublicMatrixLayout.exponentVector
      (SelectedRationalRootsCm.selectedEntries rows reply) k))
    (cover : (PrintedPublicMatrixLayout.exponentVector (SelectedRationalRootsCm.selectedEntries rows reply)).support ⊆ base)
    (reached : SelectedRationalRootsCm.publicOutcome budget r rows reply=.row a) :
    a^2=((∏ k∈base,v k^(PrintedPublicMatrixLayout.exponentVector
      (SelectedRationalRootsCm.selectedEntries rows reply) k) : (ZMod N)ˣ):ZMod N) := by
  let e := PrintedPublicMatrixLayout.exponentVector (SelectedRationalRootsCm.selectedEntries rows reply)
  have scan := LiteralPublicRationalEval.run_exact r v (SelectedRationalRootsCm.selectedEntries rows reply)
    unit parity base cover
  rw [SelectedRationalRootsCm.publicOutcome,
    BitPublicBackendClock.rational_value _ (Nat.pos_of_ne_zero (NeZero.ne N)),scan] at reached
  have value : a=((∏ k∈base,v k^(e k / 2):(ZMod N)ˣ):ZMod N) := by cases reached; rfl
  change a^2=((∏ k∈base,v k^(e k):(ZMod N)ˣ):ZMod N)
  rw [value,←Units.val_pow_eq_pow_val]
  apply congrArg (fun x : (ZMod N)ˣ=>(x:ZMod N))
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k _
  have double : (e k/2)*2=e k := by
    obtain ⟨h,even⟩ := parity k
    change e k=h+h at even
    omega
  rw [←zpow_natCast,←zpow_mul]
  change v k ^ ((e k/2)*2)=v k ^ e k
  rw [double]

/-- The actual multifield fold squares to the rational square times
the field values carried by the successful physical packets. -/
theorem outcome_square (budget : ℕ) (ps : List (MultiFieldFoldCm.Packet N)) (a z : ZMod N)
    (reached : MultiFieldFoldCm.outcome budget ps a=.row z) :
    z^2=a^2*(ps.map (fun p=>evaluate p.root p.product*(evaluate p.root p.denominator)⁻¹^2)).prod := by
  induction ps generalizing a with
  | nil =>
    change Outcome.row a=.row z at reached
    cases reached
    simp
  | cons p ps ih =>
    rw [MultiFieldFoldCm.outcome] at reached
    cases packet : p.answer budget with
    | failed => rw [packet] at reached; cases reached
    | factor d safe => rw [packet] at reached; cases reached
    | row b =>
      rw [packet] at reached
      rw [ih (a*b) reached,List.map_cons,List.prod_cons,mul_pow,packet_square budget p b packet,mul_assoc]

private theorem packet_root (budget : ℕ) (p : MultiFieldFoldCm.Packet N) (a : ZMod N)
    (reached : p.answer budget=.row a) : aeval p.root (modulus p.modulus)=0 := by
  change (answerRun budget p.modulus p.product p.denominator p.root).1=.row a at reached
  rw [answer_value _ (Nat.pos_of_ne_zero (NeZero.ne N))] at reached
  have test : evaluate p.root (p.modulus++[1])=0 := by
    by_contra off
    simp only [answer,ite_eq_right off] at reached
    cases reached
  rwa [evaluate_eq,value_append,C_1,mul_one,←modulus] at test

/-- A row result of the full fold validates every encoded packet root.
The resulting square is expressed directly in terms of the serialized
factor atoms and the evaluated denominators. -/
theorem outcome_atoms_square (budget : ℕ) (ps : List (MultiFieldFoldCm.Packet N)) (a z : ZMod N)
    (reached : MultiFieldFoldCm.outcome budget ps a=.row z) :
    z^2=a^2*(ps.map (fun p=>(p.factors.map (evaluate p.root)).prod*
      (evaluate p.root p.denominator)⁻¹^2)).prod := by
  have roots : ∀ p∈ps, aeval p.root (modulus p.modulus)=0 := by
    induction ps generalizing a with
    | nil => simp
    | cons h tail ih =>
      rw [MultiFieldFoldCm.outcome] at reached
      cases result : h.answer budget with
      | failed => rw [result] at reached; cases reached
      | factor d safe => rw [result] at reached; cases reached
      | row b =>
        rw [result] at reached
        intro p hp
        rcases List.mem_cons.mp hp with eq|mem
        · subst p
          exact packet_root budget h b result
        · exact ih (a*b) reached p mem
  rw [outcome_square budget ps a z reached]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro p mem
  rw [packet_evaluated_product p (roots p mem)]

end Wave3GCRTRecoveredSquare

#print axioms Wave3GCRTRecoveredSquare.packet_square
#print axioms Wave3GCRTRecoveredSquare.outcome_square
#print axioms Wave3GCRTRecoveredSquare.packet_evaluated_product
#print axioms Wave3GCRTRecoveredSquare.rational_square
#print axioms Wave3GCRTRecoveredSquare.outcome_atoms_square
