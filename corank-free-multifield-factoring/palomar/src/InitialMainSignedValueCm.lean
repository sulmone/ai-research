module

public import InitialMainSignedRowCm
public import PrintedPublicMatrixLayout
public import CappedPrivateDescendantSlotCm
import all PrintedPublicMatrixLayout

@[expose] public section

/-! The initial signed tape evaluates to the norm of the same
accepted class row. -/
noncomputable section
namespace InitialMainSignedValueCm

open FifthSignedSourceWord (RationalKey correction)
open FifthRationalLedger (evalAtom evalCorrection fieldValue rationalValue)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open SignedPeelingSubstitutionCm (Key value scale_value)
open PhysicalSignedPeelingCm (StampedAtom)
open InitialMainSignedRowCm (terms words entries)
open PrivateWordProduct (Records)
open PrintedPublicMatrixLayout (entriesValue correctionValue)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

private theorem append {Atom G : Type} [CommGroup G] (read : Key Atom → G)
    (a b : List (SignedPeelingSubstitutionCm.Entry Atom)) :
    value read (a++b) = value read a * value read b := by
  simp [value, List.prod_append]

variable {N Q r field i : ℕ} {read : Key StampedAtom → (ZMod N)ˣ}

def WordRead (N Q r field i : ℕ) (read : Key StampedAtom → (ZMod N)ˣ) (w : Word) : Prop :=
  ∀ a ∈ w,
    (read (.inr ⟨field,i,a⟩) : ZMod N) = evalAtom N Q r a ∧
      ∀ e ∈ a.rational, (read (.inl (.prime e.1)) : ZMod N) = e.1

private theorem atom_value (a : Atom) (e : ℕ)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denominator : (read (.inl (.denominator field)) : ZMod N) = Q)
    (atom : (read (.inr ⟨field,i,a⟩) : ZMod N) = evalAtom N Q r a)
    (primes : ∀ f ∈ a.rational, (read (.inl (.prime f.1)) : ZMod N) = f.1) :
    (value (G:=(ZMod N)ˣ) read (terms field i e a) : ZMod N) =
      (evalCorrection N Q a * evalAtom N Q r a)^e := by
  rw [InitialMainSignedRowCm.terms_scale, scale_value, zpow_natCast, Units.val_pow_eq_pow_val,
    append, Units.val_mul]
  have signed : value read ((correction field a).map fun x => (Sum.inl x.1, x.2)) =
      entriesValue (fun k => read (.inl k)) (correction field a) := by
    simp [value, entriesValue, List.map_map, Function.comp_def]
  rw [signed, correctionValue (fun k => read (.inl k)) field Q a sign denominator primes]
  simp [value, evalCorrection, atom]

theorem word_value (w : Word) (e : ℕ)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denominator : (read (.inl (.denominator field)) : ZMod N) = Q)
    (atoms : WordRead N Q r field i read w) :
    (value (G:=(ZMod N)ˣ) read (words field i e w) : ZMod N) =
      (rationalValue N Q w * fieldValue N Q r w)^e := by
  induction w with
  | nil => simp [words, rationalValue, fieldValue, value]
  | cons a w ih =>
    have rest : WordRead N Q r field i read w := fun x h => atoms x (List.mem_cons_of_mem _ h)
    obtain ⟨atom, primes⟩ := atoms a List.mem_cons_self
    simp only [words, List.flatMap_cons, append, Units.val_mul] at ih ⊢
    rw [atom_value a e sign denominator atom primes, ih rest]
    simp only [rationalValue, fieldValue, List.map_cons, List.prod_cons, ←mul_pow]
    ring

theorem records_value (records : Records)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denominator : (read (.inl (.denominator field)) : ZMod N) = Q)
    (atoms : ∀ row ∈ records, WordRead N Q r field i read row.2) :
    (value (G:=(ZMod N)ˣ) read (entries field i records) : ZMod N) = PrivateWordProduct.value N Q r records := by
  induction records with
  | nil => rfl
  | cons row rs ih =>
    have rest : ∀ b ∈ rs, WordRead N Q r field i read b.2 :=
      fun b h => atoms b (List.mem_cons_of_mem _ h)
    simp only [entries, List.flatMap_cons, append, Units.val_mul] at ih ⊢
    rw [word_value row.2 row.1.2 sign denominator (atoms row List.mem_cons_self), ih rest]
    rfl

theorem accepted {row : CappedPrivateDescendantSlotCm.Row N} {o : Outcome N Records} {rs : Records}
    (returned : CappedPrivateDescendantSlotCm.result Q r row o = .row rs)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denominator : (read (.inl (.denominator field)) : ZMod N) = Q)
    (atoms : ∀ line ∈ rs, WordRead N Q r field i read line.2) :
    (value (G:=(ZMod N)ˣ) read (entries field i rs) : ZMod N) = (row.original.endpoint.a : ZMod N) := by
  rw [records_value rs sign denominator atoms]
  cases o with
  | failed => cases returned
  | factor d proper => cases returned
  | row verified =>
    change (if CappedPrivateDescendantSlotCm.accepted Q r row verified then
      Outcome.row verified else Outcome.failed)=Outcome.row rs at returned
    by_cases yes : CappedPrivateDescendantSlotCm.accepted Q r row verified = true
    · rw [ite_eq_left yes] at returned
      rw [←Outcome.row.inj returned]
      exact (BitPrivateRowVerify.passes_iff _ _ _ _ _ _).mp yes |>.2.2
    · rw [ite_eq_right yes] at returned
      cases returned

end InitialMainSignedValueCm

#print axioms InitialMainSignedValueCm.accepted
