/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTArchiveRulesCm
public import WideRelaxedAuxValueCm
public import WideRetimedMainQueueCm
public import WideRuleProjectionCm

@[expose] public section

/-! Interpret the actual accepted wide word at the same resident
field address used by the selected CRT field packets. -/
noncomputable section
namespace ReachedNarrowCRTWideRulesCm

open BitTape BitXCode
open NativeMixedLedger (Family FieldSlot slotID)
open GuardedPublicDependency (unitOrOne_spec)
open InitialMainSignedValueCm (WordRead)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open RelaxedDispatchCm (Mount)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open OrderedPhysicalPeelCm (Rule ruleTree)
open SignedPeelingSubstitutionCm (value)
open ReachedNarrowCRTLiveSquareCm (read)
open ReachedNarrowCRTFieldProductsCm (atomUnit slot_exact)
open ReachedNarrowCRTArchiveRulesCm (prime_unit)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 8100000
set_option synthInstance.maxSize 130000

variable {N k : ℕ} [NeZero N]

def Rough (c : Mount N) (p : ℕ) : Prop :=
  ∀ q : ℕ,q.Prime → q ≤ max c.rational (max p 1) → ¬q∣N

theorem paid (F : Family N k) (j : FieldSlot k) (c : Mount N)
    (Q : (F.proposal j).Q=c.field.Q) (r : (F.proposal j).r=c.field.r)
    (unit : IsUnit (c.field.Q : ZMod N)) (p i : ℕ) (rough : Rough c p)
    {coins unread : List Bool} {word : Word} (hit : c.top p coins=some (.row word,unread)) :
    value (read F) (WideAuxSignedCm.rule (slotID j) i p word).2 =
      F.keyValue (WideAuxSignedCm.rule (slotID j) i p word).1 := by
  have fieldUnit : IsUnit ((F.proposal j).Q : ZMod N) := Q.symm ▸ unit
  have denom : (read F (.inl (.denominator (slotID j))) : ZMod N)=c.field.Q :=
    (F.denominator_value j fieldUnit).trans (congrArg (fun q : ℕ=>(q:ZMod N)) Q)
  have atomUnits := (WideRelaxedAuxValueCm.product c p unit rough hit).1
  have words : WordRead N c.field.Q c.field.r (slotID j) i (read F) word := by
    intro a ha
    have evaluate :
        ReachedNarrowCRTFieldProductsCm.residue F ⟨slotID j,i,a⟩ =
          FifthRationalLedger.evalAtom N c.field.Q c.field.r a := by
      unfold ReachedNarrowCRTFieldProductsCm.residue
      change Wave3GCRTFieldPacketLink.atAtom (F.proposal (ReachedNarrowCRTFieldProductsCm.slot (slotID j))).m a=_
      rw [slot_exact]
      unfold Wave3GCRTFieldPacketLink.atAtom FifthRationalLedger.evalAtom
      change _-_*PublicAnchorGuards.point N (F.proposal j).r (F.proposal j).Q=_
      rw [Q,r]
    refine ⟨?_,?_⟩
    · change (atomUnit F ⟨slotID j,i,a⟩ : ZMod N)=_
      rw [atomUnit,unitOrOne_spec (evaluate.symm ▸ atomUnits a ha),evaluate]
    · intro factor present
      obtain ⟨prime,cap,_⟩ := (RelaxedReturnedColumnsCm.root_verified hit a ha).2.2.1 factor present
      change (F.keyValue (.prime factor.1) : ZMod N)=factor.1
      exact unitOrOne_spec (prime_unit prime (rough factor.1 prime cap))
  exact WideRelaxedAuxValueCm.exact_value c p (slotID j) i (read F) unit rough F.sign_value denom hit words

omit [NeZero N] in
private def projection (j : FieldSlot k) (i p : ℕ) (o : Outcome N Word) : WideRuleProjectionCm.Record N where
  receipt := ⟨slotID j,i,p,o,(WideAuxSignedCm.output (slotID j) i p o).right⟩
  replacement := match o with | .row w=>some (WideAuxSignedCm.rule (slotID j) i p w) | _=>none
  exact := by cases o <;> rfl

omit [NeZero N] in
private theorem archive (j : FieldSlot k) (i p : ℕ) (o : Outcome N Word) :
    (projection j i p o).archive=WideAuxSignedCm.output (slotID j) i p o := by cases o <;> rfl

/-- Match the complete ordered wide export, including failures, and
value every rule kept by its actual native replacement projection. -/
theorem exported (F : Family N k) (j : FieldSlot k) (c : Mount N)
    (Q : (F.proposal j).Q=c.field.Q) (r : (F.proposal j).r=c.field.r)
    (unit : IsUnit (c.field.Q : ZMod N)) {addrW W algCost i : ℕ}
    {targets : List ℕ} {replies : List T} {fair : Stream} {coins : List Bool} {work : ℕ}
    (ran : WideRetimedMainQueueCm.Trace c addrW W algCost (slotID j) i targets replies fair coins work)
    (rough : ∀ p∈targets,Rough c p) :
    ∃ items : List (WideRuleProjectionCm.Record N),
      items.map WideRuleProjectionCm.Record.archive=replies ∧
      ∀ t∈items.filterMap WideRuleProjectionCm.Record.replacement,
        value (read F) t.2=F.keyValue t.1 := by
  induction ran with
  | done i fair => exact ⟨[],rfl,by intro x h; cases h⟩
  | @next i p pending replies fair used tail unread total o fits hit covered rest ih =>
    obtain ⟨earlier,shape,quality⟩ := ih (fun p h=>rough p (List.mem_cons_of_mem _ h))
    let head := projection j i p o
    refine ⟨head::earlier,?_,?_⟩
    · simp only [List.map_cons,head,archive,shape]
    · intro t used
      obtain ⟨e,mem,same⟩ := List.mem_filterMap.mp used
      rcases List.mem_cons.mp mem with here|later
      · subst e
        cases o with
        | failed => cases same
        | factor d safe => cases same
        | row w =>
          have equal : WideAuxSignedCm.rule (slotID j) i p w=t := Option.some.inj same
          subst t
          exact paid F j c Q r unit p i (rough _ List.mem_cons_self) hit
      · exact quality _ (List.mem_filterMap.mpr ⟨e,later,same⟩)

end ReachedNarrowCRTWideRulesCm

#print axioms ReachedNarrowCRTWideRulesCm.paid
#print axioms ReachedNarrowCRTWideRulesCm.exported
