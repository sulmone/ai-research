/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTFieldProductsCm
public import ReachedNarrowCRTNormCm
public import InitialMainSignedValueCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Recover the exact reference norm square from the signed words
selected by the native sparse reply and the actual resident field packets. -/
noncomputable section
namespace ReachedNarrowCRTLiveSquareCm

open BitTape BitXCode
open NativeMixedLedger (Family FieldSlot slotID)
open GuardedPublicDependency (unitOrOne_spec)
open PrivateMixedDriverTailCm (Ledger)
open ReachedMixedLedgerCm (Ready)
open InitialMainSignedLedgerCm (ReachedRow)
open SelectedRationalRootsCm (chosen)
open SparseSequentialProducts (coordinates)
open PrivateWordProduct (Records)
open FifthSignedSourceWord (RationalKey)
open SignedPeelingSubstitutionCm (Entry value)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedSplitCm (atomPart)
open WideCompletionGateCm (eligible)
open ReachedNarrowCRTFieldProductsCm (atomUnit algebraic residue slot_exact)
open MainInternalChildLoop (Outcome)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 125000

variable {N k : ℕ} [NeZero N] {f : T}

abbrev Read := RationalKey ⊕ StampedAtom → (ZMod N)ˣ

def read (F : Family N k) : Read (N:=N) := Sum.elim F.keyValue (atomUnit F)

/-- Supply the actual pre-verification and post-verification Main
outcomes, and the ordinary modular units of the reached word. -/
structure MainReceipt (F : Family N k) (j : FieldSlot k) (r : ReachedRow N) where
  records : Records
  candidate : Outcome N Records
  saved : r.answer=.row records
  verified : CappedPrivateDescendantSlotCm.result (F.proposal j).Q (F.proposal j).r r.row candidate=.row records
  units : ∀ line∈records,∀ a∈line.2,
    IsUnit (residue F ⟨slotID j,r.index,a⟩) ∧
      ∀ e∈a.rational,IsUnit (e.1 : ZMod N)

theorem initial (F : Family N k) (j : FieldSlot k) (r : ReachedRow N) (receipt : MainReceipt F j r)
    (den : IsUnit ((F.proposal j).Q : ZMod N)) :
    (value (G:=(ZMod N)ˣ) (read F) (InitialMainSignedRowCm.entries (slotID j) r.index receipt.records) : ZMod N) =
      (r.row.original.endpoint.a : ZMod N) := by
  apply InitialMainSignedValueCm.accepted receipt.verified
  · exact F.sign_value
  · exact F.denominator_value j den
  · intro line h a ha
    have u := receipt.units line h a ha
    refine ⟨?_,?_⟩
    · change (atomUnit F ⟨slotID j,r.index,a⟩ : ZMod N)=_
      rw [atomUnit,unitOrOne_spec u.1,ReachedNarrowCRTFieldProductsCm.residue,slot_exact]
      rfl
    · intro e he
      change (F.keyValue (.prime e.1) : ZMod N)=e.1
      rw [NativeMixedLedger.Family.keyValue,NativeMixedLedger.Family.keyResidue]
      exact unitOrOne_spec (u.2 e he)

def rules (l : Ledger N) := eligible l.report l.resident.wide++l.resident.narrow

theorem signed_norm (F : Family N k) (j : FieldSlot k) (l : Ledger N)
    (x : Ready (N:=N) l.resident l.windows.field l.report l.peelLimit)
    (field : l.windows.field=slotID j) (den : IsUnit ((F.proposal j).Q : ZMod N))
    (receipt : MainReceipt F j x.source) (correct : ∀ t∈rules l,value (read F) t.2=F.keyValue t.1) :
    (value (G:=(ZMod N)ˣ) (read F) (PrivateMixedLedgersCm.result x).entries : ZMod N)=
      (x.source.row.original.endpoint.a : ZMod N) := by
  have input : x.source.sparse l.windows.field =
      some (InitialMainSignedRowCm.signedRow (slotID j) x.source.index receipt.records) := by
    simp only [InitialMainSignedLedgerCm.ReachedRow.sparse,field,receipt.saved]
  have exactSigned := Option.some.inj (x.valid.symm.trans input)
  change (value (G:=(ZMod N)ˣ) (read F) (OrderedPhysicalPeelCm.peeled x.signed (rules l)).entries : ZMod N)=_
  rw [OrderedPhysicalPeelCm.value_preserved (read F) x.signed (rules l) correct,exactSigned]
  exact initial F j x.source receipt den

theorem square (F : Family N k) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (main : FieldSlot k) (mainField : l.windows.field=slotID main)
    (mainDen : IsUnit ((F.proposal main).Q : ZMod N))
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) (budget : ℕ)
    (archive : ∀ r∈l.resident.probes.archive,SelectedPeeledParityCm.ArchiveOnly r)
    (dep : Fin (ExpandedLedgerSurveyCm.rows l.records).length→ZMod 2)
    (kernel : (PrivateLedgerColumnCm.matrix (ExpandedLedgerSurveyCm.rows l.records)).transpose.mulVec dep=0)
    (a z : ZMod N)
    (unique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup)
    (cover : ∀ r∈chosen l.retained (some (coordinates dep)),
      ∀ e∈atomPart (PrivateMixedLedgersCm.result r).entries,e.1.field∈slots.map (fun s=>slotID s.id))
    (leading : ∀ s∈slots,IsUnit ((F.proposal s.id).A : ZMod N))
    (units : ∀ s∈slots,∀ o∈ExpandedSignedFieldPacketCm.occurrences
      (SelectedExpandedFieldCm.selected l.signed (slotID s.id) (some (coordinates dep))),
      IsUnit (residue F o.1))
    (rationalUnits : ∀ e∈ReachedSignedEvaluatorCm.signed
      (PrivateMixedRationalTailCm.picked l.signed (some (coordinates dep))),IsUnit (F.keyResidue e.1))
    (rational : (PrivateMixedRationalTailCm.eval p F l.signed (some (coordinates dep))).1=.row a)
    (folded : MultiFieldFoldCm.outcome budget
      (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed
        (some (coordinates dep))) a=.row z)
    (original : ∀ r∈chosen l.retained (some (coordinates dep)),MainReceipt F main r.source)
    (validRules : ∀ t∈rules l,value (read F) t.2=F.keyValue t.1) :
    z^2=((chosen l.retained (some (coordinates dep))).map (fun r=>(r.source.row.original.endpoint.a : ZMod N))).prod := by
  let reply : Pick.Answer := some (coordinates dep)
  let fields := slots.reverse.map (fun s=>slotID s.id)
  let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
  have ordered : fields.Nodup := by
    have base := unique.map (NativeMixedLedger.slotID_injective (k:=k))
    simpa only [fields,List.map_map,List.map_reverse,List.nodup_reverse,Function.comp_def] using base
  have packets := ReachedNarrowCRTFieldProductsCm.packets F l slots reply budget a z folded leading units
  apply ReachedNarrowCRTNormCm.square l p F F.keyValue budget archive dep kernel a z ps slots.reverse
    (algebraic F l)
  · intro e found
    exact (unitOrOne_spec (rationalUnits e found)).symm
  · exact rational
  · exact folded
  · exact packets
  · intro r found
    have included (e) (he : e∈atomPart (PrivateMixedLedgersCm.result r).entries) : e.1.field∈fields := by
      simpa only [fields,List.map_reverse,List.mem_reverse] using cover r found e he
    have combine := SelectedPeeledSquareCm.row_value fields ordered F.keyValue (atomUnit F)
      (PrivateMixedLedgersCm.result r) included
    have eq := congrArg (Units.val : (ZMod N)ˣ → ZMod N) combine
    have fieldList :
        (↑((fields.map (SelectedPeeledSquareCm.fieldValue (atomUnit F) (PrivateMixedLedgersCm.result r))).prod) :
          ZMod N)=(slots.reverse.map (algebraic F l r)).prod := by
      change Units.coeHom (ZMod N) ((fields.map
        (SelectedPeeledSquareCm.fieldValue (atomUnit F) (PrivateMixedLedgersCm.result r))).prod)=_
      rw [map_list_prod,List.map_map]
      simp only [fields,List.map_map,Function.comp_def]
      rfl
    rw [Units.val_mul,fieldList] at eq
    change ReachedNarrowCRTNormCm.rationalValue F.keyValue r * (slots.reverse.map (algebraic F l r)).prod =
      (value (G:=(ZMod N)ˣ) (read F) (PrivateMixedLedgersCm.result r).entries : ZMod N) at eq
    exact eq.trans (signed_norm F main l r mainField mainDen (original r found) validRules)

end ReachedNarrowCRTLiveSquareCm

#print axioms ReachedNarrowCRTLiveSquareCm.initial
#print axioms ReachedNarrowCRTLiveSquareCm.signed_norm
#print axioms ReachedNarrowCRTLiveSquareCm.square
