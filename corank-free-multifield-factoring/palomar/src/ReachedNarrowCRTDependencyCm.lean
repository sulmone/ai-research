/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTReplyCm
public import PrivateLedgerReplyCm
import all ExpandedSignedParityCm
import all LedgerWiedemannCm
import all ExpandedPublicFrameCm

@[expose] public section

/-! Read the literal marked kernel vector from the same canonical
reply that enters the reached narrow CRT comparison. -/
noncomputable section
namespace ReachedNarrowCRTDependencyCm

open BitTape BitTape.PreHit.Main
open BitSparseCost (canonical)
open SparseSequentialProducts (coordinates coordinates_length coordinates_get)
open ExpandedLedgerSurveyCm (Record rows sortedRows)
open DescendantExpandedSparseCm (sparseAnswer sparsePacket)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 6500000

theorem sound (rs : List Record) {n : ℕ} (positive : 0<n) (fit : n ≤ (rows rs).length)
    (fair : Stream) (cursor : ℕ) (reply : List (ℕ × ZMod 2))
    (hit : sparseAnswer rs positive fit fair cursor = some reply) :
    ∃ (dep : Fin (rows rs).length → ZMod 2) (mark : Fin (rows rs).length),
      dep mark=1 ∧ (PrivateLedgerColumnCm.matrix (rows rs)).transpose.mulVec dep=0 ∧
        coordinates dep=reply := by
  let P := LedgerWiedemannCm.rowPattern (rows rs) (sortedRows rs)
  let packet := sparsePacket rs n fair cursor
  let index := PrivatePrefixSparseCm.mark P positive fit packet.1
  change (canonical (AutoField.seed index) P index (Law.seeds (AutoField.seed index) P ((),packet.2))).reply =
    some reply at hit
  obtain ⟨dep,marked,kernel,written⟩ := LedgerWiedemannCm.reply_sound P index ((),packet.2) hit
  have literal : coordinates (dep ∘ P.rowOrder.symm)=coordinates dep := by
    apply List.ext_getElem
    · simp only [coordinates_length,Fintype.card_fin]
    · intro i h₁ h₂
      change (coordinates (dep ∘ P.rowOrder.symm)).get ⟨i,h₁⟩ = (coordinates dep).get ⟨i,h₂⟩
      rw [coordinates_get,coordinates_get]
      rfl
  refine ⟨dep,index,marked,?_,literal.symm.trans written⟩
  rw [← PrivateLedgerReplyCm.matrix_eq]
  exact kernel

theorem live (l : PrivateMixedDriverTailCm.Ledger N) (quota : ℕ) (positive : 0<quota)
    (fits : quota ≤ l.count) (fair : Stream) (cursor : ℕ)
    (success : (sparseAnswer l.records (Nat.lt_of_lt_of_le positive fits) l.countFits fair cursor).isSome=true) :
    ∃ (dep : Fin (rows l.records).length → ZMod 2) (mark : Fin (rows l.records).length),
      dep mark=1 ∧ (PrivateLedgerColumnCm.matrix (rows l.records)).transpose.mulVec dep=0 ∧
      sparseAnswer l.records (Nat.lt_of_lt_of_le positive fits) l.countFits fair cursor =
        some (coordinates dep) := by
  obtain ⟨reply,hit⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨dep,mark,marked,kernel,encoded⟩ := sound l.records
    (Nat.lt_of_lt_of_le positive fits) l.countFits fair cursor reply hit
  exact ⟨dep,mark,marked,kernel,hit.trans (congrArg some encoded.symm)⟩

/-- The sparse row depends on the reached descendant answer, rule list
and field flags. The private scalar is stored separately in the
original payload. -/
theorem row_invariant {N field leftLimit rightLimit : ℕ}
    {left right : MixedMainFrameCallbackCm.Resident} {reportLeft reportRight : List Bool}
    (a : ReachedMixedLedgerCm.Ready (N:=N) left field reportLeft leftLimit)
    (b : ReachedMixedLedgerCm.Ready (N:=N) right field reportRight rightLimit)
    (ordinal : a.source.index=b.source.index) (descendant : a.source.answer=b.source.answer)
    (rules : WideCompletionGateCm.eligible reportLeft left.wide ++ left.narrow =
      WideCompletionGateCm.eligible reportRight right.wide ++ right.narrow)
    (flags : a.terms=b.terms) :
    ExpandedLedgerSurveyCm.row a.expanded=ExpandedLedgerSurveyCm.row b.expanded := by
  have source : a.source.sparse field=b.source.sparse field := by
    unfold InitialMainSignedLedgerCm.ReachedRow.sparse
    rw [ordinal,descendant]
  have signed : a.signed=b.signed := Option.some.inj (a.valid.symm.trans (source.trans b.valid))
  simp only [ExpandedLedgerSurveyCm.row,ReachedMixedLedgerCm.Ready.expanded,
    ExpandedRelationParityCm.codes,ExpandedRelationParityCm.keys, ExpandedSignedParityCm.expanded,
    ite_true,signed,rules,flags]

end ReachedNarrowCRTDependencyCm

#print axioms ReachedNarrowCRTDependencyCm.sound
#print axioms ReachedNarrowCRTDependencyCm.live

#print axioms ReachedNarrowCRTDependencyCm.row_invariant
