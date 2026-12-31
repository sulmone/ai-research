/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTRecoveredSquare

@[expose] public section

noncomputable section

namespace Wave3GCRTRecordProduct

open BitTape LiteralPublicFieldRoot
open MainInternalChildLoop (Outcome)
open scoped Classical BigOperators

private theorem list_prod_mul {X M : Type} [CommMonoid M] (xs : List X) (a b : X→M) :
    (xs.map (fun x=>a x*b x)).prod=(xs.map a).prod*(xs.map b).prod := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl

/-- Use the same selected row inventory for the rational stream and
each algebraic field packet. Multiplying the column products gives
the product of the row values. -/
theorem selected_column_product {R F M : Type} [CommMonoid M]
    (rows : List R) (fields : List F) (rational : R→M) (algebraic : R→F→M) :
    (rows.map rational).prod*(fields.map (fun j=>(rows.map (fun r=>algebraic r j)).prod)).prod =
      (rows.map (fun r=>rational r*(fields.map (algebraic r)).prod)).prod := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [list_prod_mul,←ih]
    ac_rfl

/-- The denominator is the product of the negative atoms in the same
serialized factor sequence. Dividing its square produces the signed
product of the atom units. -/
theorem signed_atom_product {G : Type} [CommGroup G] (atoms : List (Bool×G)) :
    (atoms.map Prod.snd).prod*((atoms.filterMap
      (fun atom=>if atom.1 then none else some atom.2)).prod)⁻¹^2 =
        (atoms.map (fun atom=>if atom.1 then atom.2 else atom.2⁻¹)).prod := by
  induction atoms with
  | nil => simp
  | cons atom tail ih =>
    cases e : atom.1
    · simp only [List.map_cons,List.prod_cons,List.filterMap_cons,e,Bool.false_eq_true,ite_false,
        mul_inv_rev,mul_pow]
      rw [←ih]
      have cancel : atom.2 * atom.2⁻¹^2=atom.2⁻¹ := by group
      conv_rhs => rw [←cancel]
      ac_rfl
    · simp only [List.map_cons,List.prod_cons,List.filterMap_cons,e,ite_true]
      rw [←ih,mul_assoc]

variable {N : ℕ} [NeZero N] {R F : Type}

/-- The actual recovered root has the selected row-norm square once
the parsed rational and field views certify their per-row values. -/
theorem reached_endpoint_norm_square (budget : ℕ) (ps : List (MultiFieldFoldCm.Packet N))
    (rows : List R) (fields : List F)
    (rational : R→ZMod N) (algebraic : R→F→ZMod N)
    (a z : ZMod N) (norm : R→ZMod N)
    (reached : MultiFieldFoldCm.outcome budget ps a=.row z)
    (ratValue : a^2=(rows.map rational).prod)
    (fieldValue : (ps.map (fun p=>(p.factors.map (evaluate p.root)).prod*
      (evaluate p.root p.denominator)⁻¹^2)).prod =
      (fields.map (fun j=>(rows.map (fun r=>algebraic r j)).prod)).prod)
    (localIdentity : ∀ r∈rows, rational r*(fields.map (algebraic r)).prod=norm r) :
    z^2=(rows.map norm).prod := by
  rw [Wave3GCRTRecoveredSquare.outcome_atoms_square budget ps a z reached,ratValue,fieldValue,
    selected_column_product]
  apply congrArg List.prod
  exact List.map_congr_left localIdentity

end Wave3GCRTRecordProduct

#print axioms Wave3GCRTRecordProduct.selected_column_product
#print axioms Wave3GCRTRecordProduct.signed_atom_product
#print axioms Wave3GCRTRecordProduct.reached_endpoint_norm_square
