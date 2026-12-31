/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTMainTranscriptCm

@[expose] public section

/-! Recover the common retained transcript from the actual mask tape
and the preserved numbered original Main receipts. -/
noncomputable section
namespace ReachedNarrowCRTCommonMountCm

open BitTape
open PrivateMixedDriverTailCm (Ledger)
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedMixedLedgerCm (Ready)
open ReachedNarrowCRTPublicCm (Common)
open ReachedNarrowCRTMainTranscriptCm (observed)
open DescendantExpandedSparseCm (selected)
open WideCompletionGateCm (eligible)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4900000

private theorem selected_map {X Y : Type} (f : X → Y) (xs : List X) (mask : List Bool) :
    selected (xs.map f) mask = (selected xs mask).map f := by
  induction xs generalizing mask with
  | nil => rfl
  | cons x xs ih =>
    cases mask with
    | nil => rfl
    | cons b bs =>
      cases b
      · exact ih bs
      · exact congrArg (List.cons (f x)) (ih bs)

private theorem forall₂_map {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    {xs : List X} {ys : List Y} (same : xs.map f = ys.map g) :
    List.Forall₂ (fun a b => f a = g b) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => cases same
  | cons x rest ih =>
    cases ys with
    | nil => cases same
    | cons y more =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      exact .cons head (ih tail)

theorem same_mask {N : ℕ} {l r : Ledger N}
    (theTape : l.resident.erasure WideQualifiedMaskCm.maskPort =
      r.resident.erasure WideQualifiedMaskCm.maskPort) : l.mask = r.mask := by
  have wire : bits l.mask = bits r.mask := l.actualMask.symm.trans (theTape.trans r.actualMask)
  exact List.map_injective_iff.mpr (show Function.Injective Cell.bit from fun _ _ h => Cell.bit.inj h) wire

theorem retained {N : ℕ} {l r : Ledger N} (same : observed l.original = observed r.original)
    (mask : l.mask = r.mask) :
    List.Forall₂ (fun a b => a.source.index = b.source.index ∧ a.source.answer = b.source.answer)
      l.retained r.retained := by
  let see (x : ReachedRow N) := (x.index, x.answer)
  have projected (s : Ledger N) :
      s.retained.map (fun a => see a.source) = selected (observed s.original) s.mask := by
    calc
      _ = (s.retained.map Ready.source).map see := by
        simp only [List.map_map, Function.comp_def]
      _ = _ := by
        rw [s.selected]
        exact (selected_map see s.original s.mask).symm
  have paired : l.retained.map (fun a => see a.source) = r.retained.map (fun a => see a.source) := by
    rw [projected l, projected r, same, mask]
  have both := forall₂_map paired
  exact List.Forall₂.imp (fun _ _ eq => Prod.mk.inj eq) both

theorem reached {N : ℕ} {l r : Ledger N}
    (mainField : l.windows.field = r.windows.field)
    (native : observed l.original = observed r.original)
    (mask : l.resident.erasure WideQualifiedMaskCm.maskPort =
      r.resident.erasure WideQualifiedMaskCm.maskPort)
    (rules : eligible l.report l.resident.wide ++ l.resident.narrow =
      eligible r.report r.resident.wide ++ r.resident.narrow)
    (probes : l.resident.probes.tree = r.resident.probes.tree) :
    Common l r :=
  ⟨mainField, retained native (same_mask mask), rules, probes⟩

end ReachedNarrowCRTCommonMountCm

#print axioms ReachedNarrowCRTCommonMountCm.retained
#print axioms ReachedNarrowCRTCommonMountCm.reached
