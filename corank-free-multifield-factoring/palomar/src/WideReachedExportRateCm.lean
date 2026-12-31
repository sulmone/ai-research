/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedMainExportCm
public import WideReachedArchiveRoomsCm
public import Batteries.Tactic.OpenPrivate
public import WideReachedQueueArchiveCm

public section

/-! The archive exporter has one fixed unit charge per attained
queue item. Bound both serialized archive passes from the measured
per-item room. -/
noncomputable section
namespace WideReachedExportRateCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width)
open WideReachedQueueArchiveCm (Item Form certificates emitter)
open PrivateCompletionDictionaryCm (frames)

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

private theorem flat_width {α β : Type} (f : α→List β) (xs : List α) (B : ℕ)
    (small : ∀ x∈xs,(f x).length≤B) : (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := small x List.mem_cons_self
    have rest := ih (fun y hy=>small y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem raw_length {N : ℕ} (xs : List (Item N)) (B : ℕ) (fits : ∀x∈xs,x.room .cert≤B) :
    (batch Item.raw xs).length≤xs.length*(B+1) := by
  apply flat_width
  intro x hx
  have localRoom := fits x hx
  unfold Item.room at localRoom
  simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
  omega

theorem cert_length {N : ℕ} (xs : List (Item N)) (B : ℕ) (fits : ∀x∈xs,x.room .cert≤B) :
    (frames (certificates xs)).length≤xs.length*B := by
  rw [←WideReachedQueueArchiveCm.emit_certificates]
  apply flat_width
  intro x hx
  have localRoom := fits x hx
  unfold Item.room at localRoom
  unfold Item.emit
  split
  · simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
    omega
  · simp

@[expose] def exportCap (N B n : ℕ) :=
  let raw := n*(B+1)
  let cert := n*B
  3*raw+4+1+((3*raw+4)+1+(raw+1+1+
    Walk.price (WideReachedQueueArchiveCm.program N .rule) ((emitter (N:=N) .rule).fee B) n)+1+
      ((raw+1+1+Walk.price (WideReachedQueueArchiveCm.program N .cert) ((emitter (N:=N) .cert).fee B) n)+1+(cert+1)))

theorem export_le {N : ℕ} (xs : List (Item N)) (B : ℕ) (fits : ∀x∈xs,x.room .cert≤B) :
    WideReachedMainExportCm.exportFee xs B≤exportCap N B xs.length := by
  have raw := raw_length xs B fits
  have cert := cert_length xs B fits
  dsimp only [WideReachedMainExportCm.exportFee,WideReachedQueueExportCm.fee,exportCap]
  omega

end WideReachedExportRateCm

#print axioms WideReachedExportRateCm.export_le
