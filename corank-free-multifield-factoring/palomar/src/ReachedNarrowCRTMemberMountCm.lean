/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTLiveReceiptCm
public import ReachedCRTAdaptiveCompactCm
public import ReachedNarrowCRTCommonMountCm
public import Batteries.Tactic.OpenPrivate
public import PrivateMixedErasureDriverCm

public section

/-! Deposit a member from the already reached solver and recovery tail.
The live private scalar remains in its native recovery seed port. -/
noncomputable section
namespace ReachedNarrowCRTMemberMountCm

open BitTape BitXCode
open NativeMixedLedger (Family)
open PrivateMixedDriverTailCm (Ledger chosen)
open ReachedBandPrivateDriverCm (Tape Bands compactAt bandFailure erasureBand)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (frames)
open ReachedNarrowCRTLiveReceiptCm (Published Member)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTPublicCm (Common)
open DescendantExpandedSparseCm (sparseCoins sparsePacket)
open KalaiCompositeRow (Classes)
open KalaiCompositeHalving RamifiedTranslation
open Wave3GCRTEndpointCertificate (Fibre)
open PrivateChronological (canonPair)
open PrivateMixedErasureDriverCm (start)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 130000

structure Wire {N k : ℕ} [NeZero N] (F : Family N k) (f : T) (big : 1<N)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) where
  scratch : ReachedRecoverStageCm.Scratch
  band : Store Bands Cell
  mask : Store WideQualifiedMaskCm.Mask Cell
  requests : Store WideQualifiedMaskCm.Demand Cell
  wide : List Cell
  firstMiss : List Cell
  first : List Certificate
  later : List Certificate
  eraseCost : ℕ
  clear : band bandFailure = []
  readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort) = (frames first).reverse
  readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort) = (frames later).reverse
  sameBand : ∀ i, mask (.inl (.inl i)) = band (.inl i)
  keptBand : ∀ i, l.resident.erasure (erasureBand i) = band (.inl i)
  erased : WideErasureUseCm.block.Exec (WideQualifiedMaskCm.bank mask requests
    (WideCompletionGateCm.bank wide (frames (first ++ later)).reverse firstMiss [] []) [])
    l.resident.erasure eraseCost
  columns : ℕ
  solverLimit : ℕ
  recoveryLimit : ℕ
  ready : BitYFlag.Ready F f columns
  solveFits : PrivateMixedDriverTailCm.SolveFit l solverLimit
  recoverFits : PrivateMixedDriverTailCm.RecoverFit l p slots big recoveryLimit

variable {N k : ℕ} [NeZero N] {F : Family N k} {f : T} {big : 1<N}
variable {l : Ledger N} {p : PrivateMixedRationalTailCm.Caps}
variable {slots : List (ResidentRecipeQueueCm.Source N k F f)}

@[expose] def Wire.input (w : Wire F f big l p slots) (seed : ZMod N) (q : ℕ) : Store Tape Cell :=
  let s := PrivateMixedLiveEchoCm.waiting p w.scratch seed slots
  let driver := start l s q (fun _ => []) (fun _ => [])
  ReachedNarrowCertificatesCm.place w.band w.mask w.requests w.wide w.firstMiss [] [] driver

/-- Identify the Compact output of the reached driver on its own paid
public bits, using the literal solver and recovery transition. -/
theorem published (w : Wire F f big l p slots) (budget q : ℕ) (positive : 0<q)
    (seed : ZMod N) (fair : Stream) (cursor : ℕ) {out : Store Tape Cell}
    {coins : List Bool} {work : ℕ}
    (run : ReachedNarrowDriverCm.fixedBlock.Exec (w.input seed q) out coins work)
    (paid : Draw.Covers fair cursor coins) :
    Nonempty (Published F f big l p budget q positive seed slots fair cursor out) := by
  obtain ⟨model, modelWork, exactRun, cover, _, written, _, _⟩ :=
    ReachedNarrowDriverCm.continued big F f l p seed w.scratch slots budget q w.solverLimit w.recoveryLimit
      positive fair cursor w.band w.mask w.requests w.wide w.firstMiss w.first w.later
      w.clear w.readFirst w.readLater w.sameBand w.keptBand w.erased w.ready w.solveFits w.recoverFits
  have real : (ReachedNarrowDriverCm.block (F := F) (f := f) big).Exec
      (w.input seed q) out coins work := by
    simpa only [ReachedNarrowDriverCm.block_fixed] using run
  change (ReachedNarrowDriverCm.block (F := F) (f := f) big).Exec (w.input seed q) model _ modelWork at exactRun
  have compact := (ReachedCRTAdaptiveCompactCm.at_cursors (ReachedNarrowDriverCm.block (F := F) (f := f) big)
    real exactRun paid cover rfl (fun m i => m (compactAt i))).1
  exact ⟨⟨w.input seed q, coins, work, real, paid, fun i => (congrFun compact i).trans (written i)⟩⟩

omit [NeZero N] in
theorem same_packet (reference : Ledger N) (fair common : Stream) (cursor commonCursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor common) :
    Draw.Covers fair cursor (sparseCoins reference.records reference.count common commonCursor) := by
  let packet := sparsePacket reference.records reference.count common commonCursor
  have read : Draw.Covers common commonCursor (LiteralSparsePacket.write packet) :=
    (Packet.covers_write common commonCursor packet).mpr rfl
  have rest := (Fair.covers_drop commonCursor 0 common (LiteralSparsePacket.write packet)).mpr
    (by simpa only [Nat.add_zero] using read)
  rw [← suffix] at rest
  change Draw.Covers fair cursor (LiteralSparsePacket.write packet)
  simpa only [Nat.add_zero] using
    (Fair.covers_drop cursor 0 fair (LiteralSparsePacket.write packet)).mp rest

omit [NeZero N] in
theorem member {u v raw slotsCount : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    {ends : Fin raw → Classes u v} {startClass : Classes u v} {t : Fibre startClass ends}
    (address : ℕ → ℕ) (reference ledger : Ledger (u*v))
    {G : Family (u*v) slotsCount} {body : T} {large : 1<u*v}
    {caps : PrivateMixedRationalTailCm.Caps}
    {recipes : List (ResidentRecipeQueueCm.Source (u*v) slotsCount G body)}
    (wire : Wire G body large ledger caps recipes)
    (budget q : ℕ) (positive : 0<q)
    (commonFair fair : Stream) (commonCursor cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    (same : Common reference ledger) (original : Aligned startClass t address ledger)
    {out : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (run : ReachedNarrowDriverCm.fixedBlock.Exec
      (wire.input ((canonPair startClass).a : A u v) q) out coins work)
    (paid : Draw.Covers fair cursor coins) :
    Nonempty (Member startClass t address reference G body large caps budget q positive
      recipes commonFair commonCursor out) := by
  obtain ⟨live⟩ := published wire budget q positive _ fair cursor run paid
  exact ⟨⟨ledger, original, same, fair, cursor, same_packet reference fair commonFair cursor commonCursor suffix,
    live⟩⟩

end ReachedNarrowCRTMemberMountCm

#print axioms ReachedNarrowCRTMemberMountCm.published
#print axioms ReachedNarrowCRTMemberMountCm.member
