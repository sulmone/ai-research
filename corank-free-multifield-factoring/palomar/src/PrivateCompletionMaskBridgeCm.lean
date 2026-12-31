module

public import PrivateCompletionMaskCm
public import FullPrivateAcquisitionCm
public import Batteries.Tactic.OpenPrivate
import all CompletedPrivateProvenanceCm

@[expose] public section

/-! Identify the physically emitted completion bits with the retained
raw indices used by the capped private-prefix solver. -/
noncomputable section
namespace PrivateCompletionMaskBridgeCm

open BitTape
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit kept)
open PrivateCompletionMaskCm (Certificate complete covered mask)
open private exposed_iff from CompletedPrivateProvenanceCm

set_option maxRecDepth 28000
set_option maxHeartbeats 500000

variable {N : ℕ} {I : Reduced N}

def decisions (vs : List (Visit I)) (certs : List Certificate) :=
  CompletedPrivateProvenanceCm.fromTags vs (covered certs)

theorem decisions_exact (vs : List (Visit I)) (certs : List Certificate) :
    (ScheduledFullPrivateTraceCm.entries vs (decisions vs certs)).map Prod.snd =
      (kept vs).map (complete certs) := by
  rw [← ScheduledPrivateFibreCm.exposed_rows vs]
  simp only [ScheduledFullPrivateTraceCm.entries, CompletedPrivateProvenanceCm.entries, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p present
  have stayed : (vs.get p.1).kept = some p.2 :=
    (exposed_iff vs p.1 p.2).mp (by simpa only [Prod.eta] using present)
  simp only [decisions, CompletedPrivateProvenanceCm.fromTags, stayed, Option.map_some, Option.getD_some, complete]

theorem mask_exact (vs : List (Visit I)) (certs : List Certificate) (limit : ℕ) :
    mask certs ((kept vs).take limit) =
      CompletedPrivatePrefixCm.decisionBits ((ScheduledFullPrivateTraceCm.entries vs (decisions vs certs)).take limit) := by
  simp only [mask, CompletedPrivatePrefixCm.decisionBits, List.map_take, decisions_exact]

theorem capped_exec (m : Store PrivateArchiveCapMountCm.Tape Cell)
    (certs : List Certificate) (q : PrivateArrayQuotaMountCm.Query)
    {I : Reduced q.N} (vs : List (Visit I))
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream ((ScheduledFullPrivateTraceCm.rows vs).take (PrivateArrayQuotaMountCm.target q))).reverse) :
    let limit := PrivateArrayQuotaMountCm.target q
    let original := (kept vs).take limit
    let final := PrivateCompletionMaskCm.output m certs original
    PrivateCompletionMaskCm.block.Exec (PrivateCompletionMaskCm.input m certs) final
      (PrivateCompletionMaskCm.price original certs) ∧
      final PrivateCompletionMaskCm.maskSlot =
        CompletedPrivatePrefixCm.decisionBits ((ScheduledFullPrivateTraceCm.entries vs (decisions vs certs)).take limit) := by
  intro limit original final
  have actual : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (original.map FullPrivateParityCm.augmented)).reverse := by
    simpa only [original, limit, List.map_take, ScheduledFullPrivateTraceCm.rows] using archive
  exact ⟨PrivateCompletionMaskCm.exec m certs original actual, mask_exact vs certs limit⟩

end PrivateCompletionMaskBridgeCm

#print axioms PrivateCompletionMaskBridgeCm.decisions_exact
#print axioms PrivateCompletionMaskBridgeCm.capped_exec
