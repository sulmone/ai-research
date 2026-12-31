/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTLiveReceiptCm
public import ReachedNarrowCRTRuleBookCm

@[expose] public section

/-! Use the exact accepted sparse reply to pick the signed rows whose
field fold and original Main norms certify the public CRT root. -/
noncomputable section
namespace ReachedNarrowCRTSelectedDepositCm

open BitTape BitTape.PreHit.Main
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateMixedDriverTailCm (Ledger)
open SelectedRationalRootsCm (chosen)
open DescendantExpandedSparseCm (sparseAnswer)
open ReachedNarrowCRTPublicCm (publicResult)
open ReachedNarrowCRTLiveSquareCm (MainReceipt rules)
open ReachedNarrowCRTRuleBookCm (Paid)
open ReachedNarrowCRTLiveReceiptCm (Member)
open ReachedNarrowCRTPhysicalCm (Receipt)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTFibreCm (wins)
open ReachedBandPrivateDriverCm (Tape)
open ReachedNarrowCRTFieldProductsCm (residue)
open ExpandedSignedSplitCm (atomPart)
open KalaiCompositeRow (Classes canonical)
open KalaiCompositeHalving RamifiedTranslation
open Wave3GCRTEndpointCertificate (Fibre)
open ReachedCRTCompactCm (Captured)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 130000

structure Root {N k : ℕ} [NeZero N] (F : Family N k) {f : BitXCode.T} (l : Ledger N)
    (p : PrivateMixedRationalTailCm.Caps) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (budget : ℕ) (reply : Pick.Answer) (a pub : ZMod N) where
  main : FieldSlot k
  mainField : l.windows.field = slotID main
  denominator : IsUnit ((F.proposal main).Q : ZMod N)
  archive : ∀ r ∈ l.resident.probes.archive, SelectedPeeledParityCm.ArchiveOnly r
  unique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup
  cover : ∀ r ∈ chosen l.retained reply,
    ∀ e ∈ atomPart (PrivateMixedLedgersCm.result r).entries, e.1.field ∈ slots.map (fun s => slotID s.id)
  leading : ∀ s ∈ slots, IsUnit ((F.proposal s.id).A : ZMod N)
  units : ∀ s ∈ slots, ∀ o ∈ ExpandedSignedFieldPacketCm.occurrences
    (SelectedExpandedFieldCm.selected l.signed (slotID s.id) reply), IsUnit (residue F o.1)
  rationalUnits : ∀ e ∈ ReachedSignedEvaluatorCm.signed (PrivateMixedRationalTailCm.picked l.signed reply),
    IsUnit (F.keyResidue e.1)
  rational : (PrivateMixedRationalTailCm.eval p F l.signed reply).1 = .row a
  folded : MultiFieldFoldCm.outcome budget
    (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply) a = .row pub
  original : ∀ r ∈ chosen l.retained reply, MainReceipt F main r.source
  ruleValues : ∀ rule ∈ rules l, Paid F rule

variable {N k : ℕ} [NeZero N] {F : Family N k} {f : BitXCode.T} {l : Ledger N}
variable {p : PrivateMixedRationalTailCm.Caps} {slots : List (ResidentRecipeQueueCm.Source N k F f)}
variable {budget : ℕ} {a pub : ZMod N}

theorem Root.output {reply : Pick.Answer} (raw : Root F l p slots budget reply a pub) :
    publicResult l p F budget (ResidentRecipeRecoveryMountCm.ready slots) reply = .row pub := by
  unfold publicResult
  rw [raw.rational]
  exact raw.folded

theorem square (q : ℕ) (positive : 0<q) (quota : q ≤ l.count) (fair : Stream) (cursor : ℕ)
    (accepted : (sparseAnswer l.records (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (raw : Root F l p slots budget
      (sparseAnswer l.records (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor) a pub) :
    pub^2 = ((chosen l.retained
      (sparseAnswer l.records (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).map
        (fun r => (r.source.row.original.endpoint.a : ZMod N))).prod := by
  obtain ⟨dep, _, _, kernel, exactReply⟩ := ReachedNarrowCRTDependencyCm.live l q positive quota fair cursor accepted
  rw [exactReply] at raw ⊢
  exact ReachedNarrowCRTLiveSquareCm.square F l p raw.main raw.mainField raw.denominator slots budget
    raw.archive dep kernel a pub raw.unique raw.cover raw.leading raw.units raw.rationalUnits
    raw.rational raw.folded raw.original raw.ruleValues

omit [NeZero N] in
theorem receipt {u v rawCount modes : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    {ends : Fin rawCount → Classes u v} (startClass : Classes u v) (reference : Ledger (u*v))
    (anchor : Fibre startClass ends) (address : ℕ → ℕ) (aligned : Aligned startClass anchor address reference)
    (unit : IsUnit ((canonical startClass).norm : A u v)) (visited : Finset (Fin rawCount))
    (presents : ∀ r ∈ reference.origins, ∃ i ∈ visited, i.val = address r.index)
    (G : Family (u*v) modes) (body : BitXCode.T) (large : 1<u*v) (caps : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0<q) (quota : q ≤ reference.count)
    (recipes : List (ResidentRecipeQueueCm.Source (u*v) modes G body))
    (fair : Stream) (cursor : ℕ)
    (accepted : (sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor).isSome = true)
    (rational pub : A u v)
    (root : Root G reference caps recipes budget
      (sparseAnswer reference.records (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)
      rational pub)
    (early : Fibre startClass ends → Prop) (out : Fibre startClass ends → Store Tape Cell)
    (earlyReturn : ∀ t, early t → wins (out t))
    (visitedEndpoint : ∀ t, ¬early t → ∀ i ∈ visited, ∃ r : Captured startClass t, r.slot = i)
    (members : ∀ t, ¬early t → Nonempty (Member startClass t address reference G body large caps
      budget q positive recipes fair cursor (out t))) :
    Nonempty (Receipt startClass ends budget out) :=
  ReachedNarrowCRTLiveReceiptCm.receipt startClass address reference anchor aligned unit visited presents
    G body large caps budget q positive quota recipes fair cursor accepted pub root.output
    (square q positive quota fair cursor accepted root) early out earlyReturn visitedEndpoint members

end ReachedNarrowCRTSelectedDepositCm

#print axioms ReachedNarrowCRTSelectedDepositCm.square
#print axioms ReachedNarrowCRTSelectedDepositCm.receipt
