module

public import WideRelaxedAuxSourceCm
public import WideAuxReplacementLawCm
public import Batteries.Tactic.OpenPrivate
import all WideAuxReplacementLawCm
import all AuxiliaryReturnedProduct

@[expose] public section

/-! Evaluate the physically emitted wide replacement using the exact
accepted word of the separate-cutoff reader. -/
noncomputable section
namespace WideRelaxedAuxValueCm

open MainInternalRequestLoop (Atom Word)
open RelaxedDispatchCm (Mount)
open PhysicalSignedPeelingCm (StampedAtom)
open SignedPeelingSubstitutionCm (Key value)
open InitialMainSignedValueCm (WordRead word_value)
open InitialMainSignedRowCm (words)
open FifthRationalLedger (rationalValue fieldValue evalAtom evalCorrection)
open WideAuxSignedCm (rule terms)
open private atomProduct from AuxiliaryReturnedProduct
open private removed from WideAuxReplacementLawCm

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {N : ℕ} [NeZero N]

theorem product (c : Mount N) (p : ℕ) (qUnit : IsUnit (c.field.Q : ZMod N))
    (rough : ∀ q : ℕ, q.Prime → q ≤ max c.rational (max p 1) → ¬ q ∣ N)
    {bits tail : List Bool} {w : Word} (hit : c.top p bits=some (.row w,tail)) :
    (∀ a ∈ w, IsUnit (evalAtom N c.field.Q c.field.r a)) ∧
      rationalValue N c.field.Q w * fieldValue N c.field.Q c.field.r w = 1 := by
  have each (a : Atom) (ha : a ∈ w) :=
    atomProduct a (RelaxedReturnedColumnsCm.root_verified hit a ha).2 qUnit rough
  refine ⟨fun a mem => (each a mem).1,?_⟩
  calc
    _ = (w.map fun a => evalCorrection N c.field.Q a * evalAtom N c.field.Q c.field.r a).prod := by
      rw [List.prod_map_mul]
      rfl
    _ = 1 := by
      suffices ∀ ws : Word, (∀ a ∈ ws, evalCorrection N c.field.Q a * evalAtom N c.field.Q c.field.r a = 1) →
          (ws.map fun a => evalCorrection N c.field.Q a * evalAtom N c.field.Q c.field.r a).prod=1 from
        this w (fun a ha => (each a ha).2)
      intro ws verified
      induction ws with
      | nil => rfl
      | cons a rest ih =>
        rw [List.map_cons,List.prod_cons,verified a List.mem_cons_self,one_mul]
        exact ih (fun b hb => verified b (List.mem_cons_of_mem _ hb))

theorem exact_value (c : Mount N) (p occurrence i : ℕ) (read : Key StampedAtom → (ZMod N)ˣ)
    (qUnit : IsUnit (c.field.Q : ZMod N)) (rough : ∀ q : ℕ, q.Prime → q ≤ max c.rational (max p 1) → ¬ q ∣ N)
    (sign : (read (.inl .sign) : ZMod N) = -1)
    (denom : (read (.inl (.denominator occurrence)) : ZMod N) = c.field.Q)
    {bits tail : List Bool} {w : Word} (hit : c.top p bits=some (.row w,tail))
    (atoms : WordRead N c.field.Q c.field.r occurrence i read w) :
    value read (rule occurrence i p w).2 = read (.inl (.prime p)) := by
  obtain ⟨a,rest,rat,shape,head,_,_⟩ := WideRelaxedAuxShapeCm.top c p hit
  have unit := (product c p qUnit rough hit).2
  have number := word_value w 1 sign denom atoms
  rw [pow_one,unit] at number
  have full : value read (words occurrence i 1 w) = 1 := Units.val_injective number
  subst w
  rw [removed read occurrence i p a rest rat head] at full
  change value read (terms occurrence i (a::rest)) = _
  calc
    _ = read (.inl (.prime p)) * ((read (.inl (.prime p)))⁻¹ * value read (terms occurrence i (a::rest))) := by simp
    _ = _ := by rw [full,mul_one]

end WideRelaxedAuxValueCm

#print axioms WideRelaxedAuxValueCm.exact_value
